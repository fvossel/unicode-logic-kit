"""The words of Isabelle's syntax that no name in a theory the kit writes may be.

:data:`ISABELLE_WORDS` holds the keywords of Isabelle's outer syntax (the commands, and minor
keywords such as ``open``, ``where`` and ``fixes``) and the delimiters of HOL's inner syntax
(``o``, ``O``, ``if``, ``of``, ``THE``, ...) of a theory that imports ``Main``, each of the shape
of an identifier. A name that is one of them breaks the theory: an outer keyword ends the
declaration it stands in (``consts ML_file :: …`` reads as the command ``ML_file``, which then
looks for a file), and an inner delimiter is not an identifier inside a term (``∀o. …`` does not
parse). Every Isabelle writer of the kit keeps its names off this set, and
``tests/test_isabelle_words.py`` builds a theory of each writer whose symbols are these words.

The list is read off Isabelle, not written by hand: ``tools/isabelle_words.py`` asks a local
installation for it. Generated from Isabelle2025-2 (311 outer keywords, 62 inner delimiters);
regenerate it with a new Isabelle release.
"""

__all__ = ["ISABELLE_WORDS"]

ISABELLE_WORDS = frozenset("""
    ALL ARG_MAX ARG_MIN ASCII CHAR CHR CONST CSUM EX GCD GREATEST INF INFM INT Int LCM LEAST LIM
    MAX MIN ML ML_command ML_export ML_file ML_file_debug ML_file_no_debug ML_prf ML_val MOST O
    OFCLASS OO PROD PROP ROOTS_file SIGMA SML_export SML_file SML_file_debug SML_file_no_debug
    SML_import SOME SORT_CONSTRAINT STR SUM SUP TERM THE TYPE TYPEREP UN Un XCONST abbreviation
    abbrevs adhoc_overloading alias also and apply apply_end assume assumes attribute_setup
    axiomatization back begin bibtex_file binder bnf bundle by case chapter checking choose
    class class_deps class_instance class_relation codatatype code_datatype code_deps
    code_identifier code_module code_monad code_pred code_printing code_reflect code_reserved
    code_thms coinductive coinductive_set compile_generated_files congproc consider constant
    constrains consts context copy_bnf corollary datatype datatype_compat datatypes declaration
    declare default_sort defer define defines definition div done dvd else end epsilon
    experiment export_classpath export_code export_files export_generated_files export_prefix
    external_file external_files extract extract_type file file_prefix finally find_consts
    find_theorems find_unused_assms fix fixes for free_constructors from full_prf fun fun_cases
    function functions functor gchoose generate_file global_interpretation have help hence
    hide_class hide_const hide_fact hide_type identifier if iff imports in include includes
    including inductive inductive_cases inductive_set inductive_simps infix infixl infixr
    initial_segment_of input instance instantiation interpret interpretation is judgment
    keywords latex latex_prod latex_sum lemma lemmas let lift_bnf lift_definition lifting_forget
    lifting_update local_setup locale locale_deps method_setup mod module_name monos moreover
    morphisms named_theorems next nitpick nitpick_params no_adhoc_overloading no_notation
    no_syntax no_translations no_type_notation nonterminal notation note notepad notes nunchaku
    nunchaku_params o obtain obtains of old_rep_datatype oops open open_bundle opening oracle
    output overloaded overloading paragraph parametric parse_ast_translation parse_translation
    partial_function passive pervasive powi prefer premises presume prf primcorec
    primcorecursive primrec print_ML_antiquotations print_abbrevs print_antiquotations
    print_ast_translation print_attributes print_bnfs print_bundles print_case_translations
    print_cases print_claset print_classes print_codeproc print_codesetup print_coercions
    print_commands print_context print_context_tracing print_definitions print_defn_rules
    print_facts print_induct_rules print_inductives print_interps print_locale print_locales
    print_methods print_options print_orders print_quot_maps print_quotconsts print_quotients
    print_quotientsQ3 print_quotmapsQ3 print_record print_rules print_simpset print_state
    print_statement print_syntax print_term_bindings print_theorems print_theory
    print_trans_rules print_translation private proof prop proposition qed qualified quickcheck
    quickcheck_generator quickcheck_params quotient_definition quotient_type realizability
    realizers record respects respects2 rewrites scala_build_generated_files schematic_goal
    section setup setup_lifting show shows simproc_setup sledgehammer sledgehammer_params
    smt_status solve_direct sorry specification structure subclass subgoal sublocale
    subparagraph subsection subsubsection supply syntax syntax_consts syntax_declaration
    syntax_types term termination text text_raw then theorem theory thm thm_deps thm_oracles
    thus thy_deps translations try try0 txt typ type_alias type_class type_constructor
    type_notation type_synonym typed_print_translation typedecl typedef ultimately unbundle
    unchecked unfolding unused_thms using value values weak_congproc welcome when where with
    write
""".split())
