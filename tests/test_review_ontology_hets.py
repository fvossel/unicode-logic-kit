"""The HETS adapter at its edges: a connection that fails half-way, a file name a shell
would take apart, output in UTF-8, and entities that share a name.

Nothing here needs HETS or Docker. A failing server is a socket of this process, a
program that writes bytes is this Python, and the ``docker`` calls are recorded.
"""

import contextlib
import shlex
import socket
import struct
import subprocess
import sys
import threading

import pytest

from unicode_logic_kit.hets import docker, owl_cli, owl_to_tptp
from unicode_logic_kit.hets.client import HetsClient
from unicode_logic_kit.hets.owl_cli import _node_from_filename
from unicode_logic_kit.hets.symbols import (
    HetsSymbolCollisionError, hets_symbol_table, untranslated_axioms,
)


# --------------------------------------------------------------------------- #
# Whatever goes wrong on the wire, the client raises RuntimeError.
# --------------------------------------------------------------------------- #

@contextlib.contextmanager
def server(answer):
    """A server that reads one request per connection and leaves the rest to ``answer``."""
    listener = socket.create_server(("127.0.0.1", 0))
    stop = threading.Event()

    def serve():
        while True:
            try:
                connection, _ = listener.accept()
            except OSError:
                return
            with connection, contextlib.suppress(OSError):
                connection.recv(65536)
                answer(connection, stop)

    thread = threading.Thread(target=serve, daemon=True)
    thread.start()
    try:
        yield f"http://127.0.0.1:{listener.getsockname()[1]}"
    finally:
        stop.set()
        listener.close()
        thread.join(5)


def reset(connection, _stop):
    connection.setsockopt(socket.SOL_SOCKET, socket.SO_LINGER, struct.pack("ii", 1, 0))


def reset_in_the_body(connection, _stop):
    connection.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\nhalf")
    reset(connection, _stop)


def reset_in_the_error_body(connection, _stop):
    connection.sendall(b"HTTP/1.1 500 Oops\r\nContent-Length: 100\r\n\r\nhalf")
    reset(connection, _stop)


def end_in_the_body(connection, _stop):
    connection.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\nhalf")


def stall(_connection, stop):
    stop.wait(5)


def stall_in_the_body(connection, stop):
    connection.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\nhalf")
    stop.wait(5)


def no_http(connection, _stop):
    connection.sendall(b"220 mail.example.org ready\r\n")


FAILURES = [reset, reset_in_the_body, reset_in_the_error_body, end_in_the_body, stall,
            stall_in_the_body, no_http]


@pytest.mark.parametrize("failure", FAILURES, ids=lambda f: f.__name__)
@pytest.mark.parametrize("ask", [
    lambda c: c.version(), lambda c: c.dg("/tmp/x.dol"), lambda c: c.upload("logic OWL", "x.dol"),
], ids=["get", "dg", "upload"])
def test_a_failed_exchange_is_a_runtime_error(failure, ask):
    with server(failure) as url:
        with pytest.raises(RuntimeError, match="hets: (GET|POST) /"):
            ask(HetsClient(url, timeout=0.3))


def test_a_silent_server_is_reported_with_the_limit():
    with server(stall) as url:
        with pytest.raises(RuntimeError, match="no answer within 0.3 s"):
            HetsClient(url, timeout=0.3).version()


@pytest.mark.parametrize("failure", [reset, reset_in_the_body, end_in_the_body, no_http], ids=lambda f: f.__name__)
def test_the_backend_answers_with_an_error_and_does_not_crash(failure):
    from unicode_logic_kit.atp.hets_backend import HetsBackend
    from unicode_logic_kit.fol.nodes import Atom
    with server(failure) as url:
        verdict = HetsBackend().decide(Atom("P", ()), url=url, timeout=1000)
    assert (verdict.status, verdict.reason) == ("error", "infra")


@pytest.mark.parametrize("failure", [reset, stall, no_http], ids=lambda f: f.__name__)
def test_a_server_that_does_not_answer_in_http_is_not_healthy(failure):
    with server(failure) as url:
        assert docker._probe_health(url, timeout=0.3) is False


# --------------------------------------------------------------------------- #
# The name of the ontology file is the caller's: one word for the shell.
# --------------------------------------------------------------------------- #

TRANSLATED = "Translated using comorphism OWL22CASL;CASL2TPTP_FOF : OWL -> TPTP\n"
NODE = "https://example.org/onto"
ENCODED = "https%3A%2F%2Fexample.org%2Fonto"


def _is_command(command, program):
    return command.split()[0] == program


class Docker:
    """``subprocess.run`` with a container that has HETS in it. ``{stem}`` in the name of a file
    is the stem of the ontology file, which HETS repeats in what it writes."""

    def __init__(self, files):
        self.written, self.lines, self.copied_to = files, [], None

    @property
    def files(self):
        stem = (self.copied_to or "").rpartition("/")[2].rpartition(".")[0]
        return {name.replace("{stem}", stem): text for name, text in self.written.items()}

    def __call__(self, argv, **_options):
        out = ""
        if argv[1] == "cp":
            self.copied_to = argv[3].partition(":")[2]
        else:
            line = argv[-1]
            self.lines.append(line)
            if "hets-server" in line:
                out = TRANSLATED
            elif _is_command(line, "ls"):
                out = "".join(name + "\n" for name in self.files)
            elif _is_command(line, "cat"):
                (path,) = shlex.split(line)[1:]            # one argument, whatever the name
                out = self.files[path.rpartition("/")[2]]
        return subprocess.CompletedProcess(argv, 0, out, "")


NAMES = ["onto.owl", "my_ontology.owl", "chebi_lite_v2.owl", "my onto.owl", "onto (v2).owl",
         "a;echo INJECTED.owl", "it's.owl", "$HOME.owl", "a&b.owl", "`id`.owl", "Straße.owl", "v1.2_x.owl",
         "noext", "onto.OWL", "onto.xml", "onto.ofn"]

# Measured on HETS 0.108.0: it reads "a&b.owl" as "a", and a file without one of its OWL extensions
# with the reader of another language. Such a file is given a name it can read.
HETS_READS = {**{name: "ontology.owl" for name in NAMES if set(name) & set(" ();'$&`ß")},
              "noext": "noext.owl", "onto.OWL": "onto.owl", "onto.xml": "onto.owl"}


@pytest.mark.parametrize("name", NAMES)
def test_an_ontology_file_of_any_name_is_one_argument(name, monkeypatch, tmp_path):
    fake = Docker({f"{{stem}}_{ENCODED}.tptp": "fof(a, axiom, p).\n"})
    monkeypatch.setattr(owl_cli.subprocess, "run", fake)
    monkeypatch.setattr(owl_cli.shutil, "which", lambda _: "docker")
    result = owl_to_tptp(str(tmp_path / name), container="hets")
    # Read as a shell reads it (operators are tokens of their own when unquoted), the line
    # ends with hets-server and its arguments, and the last one is the file that was copied.
    lexer = shlex.shlex(next(line for line in fake.lines if "hets-server" in line),
                        posix=True, punctuation_chars=True)
    lexer.whitespace_split = True
    words = list(lexer)
    assert words[-1] == fake.copied_to and fake.copied_to.endswith("/" + HETS_READS.get(name, name))
    assert [w for w in words if w in ("&&", ";", "&", "(", ")", "|")] == ["&&", "&&"]
    assert words[words.index("hets-server"):][:4] == ["hets-server", "-v2", "-a", "none"]
    # and the node is what follows the file's own name, underscores and all
    assert result.node == NODE and result.tptp == "fof(a, axiom, p).\n"


@pytest.mark.parametrize("source, written, node", [
    ("oeo-hets.owl", f"oeo-hets_{ENCODED}.tptp", NODE),
    ("my_ontology.owl", f"my_ontology_{ENCODED}.tptp", NODE),
    ("a_b_c.d.ofn", f"a_b_c.d_{ENCODED}_x.tptp", NODE + "_x"),
    ("onto.owl", "onto.tptp", "onto"),
])
def test_the_node_is_what_follows_the_stem_of_the_file(source, written, node):
    assert _node_from_filename(written, ".tptp", source) == node


def test_a_file_named_after_another_stem_is_refused():
    with pytest.raises(RuntimeError, match="does not begin with 'my_ontology_'"):
        _node_from_filename(f"other_{ENCODED}.tptp", ".tptp", "my_ontology.owl")


# --------------------------------------------------------------------------- #
# HETS writes UTF-8, whatever the machine's own encoding is.
# --------------------------------------------------------------------------- #

def _program(stdout, stderr=b""):
    return [sys.executable, "-c",
            f"import sys; sys.stdout.buffer.write({stdout!r}); sys.stderr.buffer.write({stderr!r})"]


@pytest.mark.parametrize("text", ["Osnabrück", "\u201cquoted\u201d", "∀x 汉字 🙂\n"])
def test_the_output_of_a_program_is_read_as_utf_8(text):
    # U+201D is E2 80 9D, and 9D is no character of the usual Windows code page.
    assert owl_cli._run_utf8(_program(text.encode("utf-8"), text.encode("utf-8")), 60) == (0, text, text)


def test_a_file_that_is_no_utf_8_is_refused_and_a_console_is_shown(monkeypatch, tmp_path):
    _, out, _ = owl_cli._run_utf8(_program(b"ab\xffcd"), 60)
    assert owl_cli._readable(out) == "ab\ufffdcd"
    with pytest.raises(RuntimeError, match="the file is not UTF-8 text .byte 0xff after 2 "):
        owl_cli._verbatim(out, "the file")
    # so a translated theory never comes back empty, or with other characters in it
    monkeypatch.setattr(owl_cli.subprocess, "run", Docker({f"onto_{ENCODED}.tptp": out}))
    monkeypatch.setattr(owl_cli.shutil, "which", lambda _: "docker")
    with pytest.raises(RuntimeError, match="not UTF-8"):
        owl_to_tptp(str(tmp_path / "onto.owl"), container="hets")


# --------------------------------------------------------------------------- #
# An entity is a kind and an IRI.
# --------------------------------------------------------------------------- #

PART = "http://e.org/Part"
MANGLED = "pred_http_u_u_ue_uorg_uPart"        # every character outside [A-Za-z0-9_] is _u


def graph(*entities, axioms=()):
    return {"DGraph": {"DGNode": {
        "name": "n", "Declarations": [{"kind": kind, "name": iri, "iri": iri} for kind, iri in entities],
        "Axioms": [{"name": name, "Axiom": text} for name, text in axioms]}}}


@pytest.mark.parametrize("kinds", [("Class", "ObjectProperty"), ("DataProperty", "Class"),
                                   ("ObjectProperty", "AnnotationProperty", "Class")])
def test_a_class_and_a_property_of_one_iri_collide(kinds):
    # Both become pred_<mangled IRI>, so no formula over that symbol says which one it is about.
    with pytest.raises(HetsSymbolCollisionError) as refusal:
        hets_symbol_table(graph(*((kind, PART) for kind in kinds)), "")
    assert MANGLED in str(refusal.value) and f"the Class {PART}" in str(refusal.value)


def test_a_class_and_an_individual_of_one_iri_are_two_entities():
    # pred_... and op_...: two symbols, so every formula is unambiguous; only the IRI is shared.
    table = hets_symbol_table(graph(("Class", PART), ("Individual", PART)), "")
    assert table.by_iri(PART, kind="Class").kind == "Class"
    assert table.by_printed(PART, kind="Individual").kind == "Individual"
    assert table.by_iri(PART, kind="Datatype") is None and table.by_iri("http://e.org/x") is None
    assert table.by_tptp_name(MANGLED).kind == "Class"
    assert table.by_tptp_name("op" + MANGLED[4:]).kind == "Individual"
    for look_up in (table.by_iri, table.by_printed):
        with pytest.raises(ValueError, match="the Class .*, the Individual .*kind="):
            look_up(PART)


@pytest.mark.parametrize("order", [("Class", "AnnotationProperty"), ("AnnotationProperty", "Class")])
def test_an_annotation_property_contends_for_no_symbol(order):
    # OWL 2 gives annotations no semantics, so a formula over the symbol is about the class.
    table = hets_symbol_table(graph(*((kind, PART) for kind in order)), f"fof(a, axiom, {MANGLED}(c)).")
    assert table.by_tptp_name(MANGLED).kind == "Class"
    assert table.by_kit_name("P" + MANGLED[1:]).kind == "Class"


def test_an_entity_declared_twice_is_one_entity():
    table = hets_symbol_table(graph(("Class", PART), ("Class", PART)), "")
    assert table.by_iri(PART) is table.by_tptp_name(MANGLED) is table.symbols[0]


# --------------------------------------------------------------------------- #
# A label is the text a literal denotes.
# --------------------------------------------------------------------------- #

@pytest.mark.parametrize("spelled, label", [
    (r'the \"big\" one', 'the "big" one'), (r"a \\ b", r"a \ b"), (r"C:\\new", r"C:\new"),
    (r'\\\"', '\\"'), ("plain", "plain"),
])
def test_the_escapes_of_a_label_are_undone(spelled, label):
    # quotedString of OWL 2: \" stands for a quotation mark and \\ for a backslash.
    table = hets_symbol_table(graph(("Class", PART), axioms=[
        ("Ax1", f'AnnotationAssertion( rdfs:label {PART} "{spelled}"@en )')]), "")
    assert table.symbols[0].labels == ((label, "en"),)
    assert table.by_label(label) == table.symbols


# --------------------------------------------------------------------------- #
# The report of what was not translated accounts for every axiom.
# --------------------------------------------------------------------------- #

def test_an_axiom_no_formula_can_be_matched_to_is_reported():
    axioms = [("Ax1", "SubClassOf( ex:A ex:B )"), ("Ax2", "DataPropertyRange( ex:d rdfs:Literal )"),
              ("range_of_d", "DataPropertyRange( ex:e rdfs:Literal )"), ("", "SubClassOf( ex:C ex:B )"),
              ("note", "AnnotationAssertion( rdfs:label ex:A \"a\" )")]
    # Ax1 has its formula, Ax2 has none; for the two others there is no number to look for,
    # and an annotation has no consequence that could be lost.
    omitted = untranslated_axioms(graph(axioms=axioms), "fof(ax_ax1, axiom, p).")
    assert [(a.name, a.kind, a.unmatched) for a in omitted] == [
        ("Ax2", "DataPropertyRange", False), ("range_of_d", "DataPropertyRange", True),
        ("", "SubClassOf", True)]
    everything = untranslated_axioms(graph(axioms=axioms), "fof(ax_ax1, axiom, p).", include_annotations=True)
    assert len(everything) == 4
    assert untranslated_axioms(graph(axioms=axioms[:1]), "fof(ax_ax1, axiom, p).") == ()
