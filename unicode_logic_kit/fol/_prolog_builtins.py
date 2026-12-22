"""The predicates Prolog itself defines: names a program cannot use for its own.

A user predicate whose name AND arity are those of a built-in is no user predicate: a
clause for it is refused by the engine (``No permission to modify static procedure
`atom/1```), and a goal calls the built-in. So the exporter must not write the kit's
``Atom(x)`` as ``atom(X)``, which asks whether ``X`` is an atomic term, and the reader must
not read ``atom(X)`` as the kit's ``Atom(x)``.

The table is what SWI-Prolog 8.4.2 lists as built in (``predicate_property(system:P,
built_in)``, names with a leading ``$`` left out). It contains the built-ins of the ISO
standard; ``call/N`` is one for every ``N`` from 1. A library predicate (``member/2``,
``append/3``) is not in it: a program may define its own.
"""

from typing import FrozenSet, Set, Tuple

__all__ = ["is_prolog_builtin"]

_BUILTINS_TEXT = """
    abolish/1,2 abolish_all_tables/0 abolish_module_tables/1 abolish_monotonic_tables/0
    abolish_nonincremental_tables/0,1 abolish_private_tables/0 abolish_shared_tables/0
    abolish_table_subgoals/1 abort/0 absolute_file_name/2,3 access_file/2 acyclic_term/1
    add_import_module/3 answer_count_restraint/0 append/1 apply/2 arg/3 assert/1,2 asserta/1,2
    assertz/1,2 at_end_of_stream/0,1 at_halt/1 atom/1 atom_chars/2 atom_codes/2 atom_concat/3
    atom_length/2 atom_number/2 atom_prefix/2 atom_string/2 atom_to_term/3 atomic/1
    atomic_concat/3 atomic_list_concat/2,3 atomics_to_string/2,3 attach_packs/0,1,2 attvar/1
    autoload/1,2 autoload_path/1 b_getval/2 b_set_dict/3 b_setval/2 bagof/3 between/3 blob/2
    bounded_number/3 break/0 byte_count/2 call_cleanup/2,3 call_continuation/1 call_dcg/3
    call_residue_vars/2 call_shared_object_function/2 call_with_depth_limit/3
    call_with_inference_limit/3 callable/1 cancel_halt/1 catch/3 catch_with_backtrace/3
    char_code/2 char_conversion/2 char_type/2 character_count/2 clause/2,3 clause_property/2
    close/1,2 close_shared_object/1 code_type/2 collation_key/2 compare/3
    compile_aux_clauses/1 compile_predicates/1 compiling/0 compound/1
    compound_name_arguments/3 compound_name_arity/3 consult/1 context_module/1
    copy_predicate_clauses/2 copy_stream_data/2,3 copy_term/2,3,4 copy_term_nat/2,4
    create_prolog_flag/3 current_arithmetic_function/1 current_atom/1 current_blob/2
    current_char_conversion/2 current_engine/1 current_flag/1 current_format_predicate/2
    current_functor/2 current_input/1 current_key/1 current_locale/1 current_module/1
    current_op/3 current_output/1 current_predicate/1,2 current_prolog_flag/2
    current_resource/2 current_signal/3 current_table/2 current_transaction/1 current_trie/1
    cyclic_term/1 date_time_stamp/2 dcg_translate_rule/2,4 default_module/2 del_attr/2
    del_attrs/1 del_dict/4 delete_directory/1 delete_file/1 delete_import_module/2 det/1
    deterministic/1 dict_create/3 dict_pairs/3 directory_files/2 discontiguous/1 divmod/4
    downcase_atom/2 duplicate_term/2 dwim_match/2,3 dwim_predicate/2 dynamic/1,2
    engine_create/3,4 engine_destroy/1 engine_fetch/1 engine_next/2 engine_next_reified/2
    engine_post/2,3 engine_self/1 engine_yield/1 ensure_loaded/1 erase/1 exists_directory/1
    exists_file/1 exists_source/1,2 expand_file_name/2 expand_file_search_path/2
    expand_goal/2,4 expand_term/2,4 export/1 fail/0 false/0 fast_read/2 fast_term_serialized/2
    fast_write/2 file_base_name/2 file_directory_name/2 file_name_extension/3 fill_buffer/1
    findall/3,4 findnsols/4,5 flag/3 float/1 float_class/2 float_parts/4 flush_output/0,1
    forall/2 format/1,2,3 format_predicate/2 format_time/3,4 freeze/2 frozen/2 functor/3,4
    garbage_collect/0 garbage_collect_atoms/0 garbage_collect_clauses/0 gc_file_search_cache/1
    get/1,2 get0/1,2 get_attr/3 get_attrs/2 get_byte/1,2 get_char/1,2 get_code/1,2
    get_dict/3,5 get_flag/2 get_single_char/1 get_string_code/3 get_time/1 getenv/2 ground/1
    halt/0,1 ignore/1 import/1 import_module/2 initialization/1,2 initialize/0 instance/2
    integer/1 is/2 is_absolute_file_name/1 is_dict/1,2 is_engine/1 is_list/1
    is_most_general_term/1 is_stream/1 is_thread/1 is_trie/1 keysort/2 known_licenses/0
    leash/1 length/2 license/0,1,2 line_count/2 line_position/2 load_files/1,2 locale_create/3
    locale_destroy/1 locale_property/2 make_directory/1 make_library_index/1,2 memberchk/2
    message_queue_create/1,2 message_queue_destroy/1 message_queue_property/2
    message_queue_set/2 message_to_string/2 meta_predicate/1 module/1 module_property/2
    module_transparent/1 msort/2 multifile/1 mutex_create/1,2 mutex_destroy/1 mutex_lock/1
    mutex_property/2 mutex_statistics/0 mutex_trylock/1 mutex_unlock/1 mutex_unlock_all/0
    name/2 nb_current/2 nb_delete/1 nb_getval/2 nb_link_dict/3 nb_linkarg/3 nb_linkval/2
    nb_set_dict/3 nb_setarg/3 nb_setval/2 nl/0,1 non_terminal/1 nonground/2 nonvar/1
    noprofile/1 noprotocol/0 normalize_space/2 not/1 not_exists/1 notrace/0,1 nth_clause/3
    nth_integer_root_and_remainder/4 number/1 number_chars/2 number_codes/2 number_string/2
    numbervars/3,4 on_signal/3 once/1 op/3 open/3,4 open_null_stream/1 open_resource/2,3
    open_shared_object/2,3 open_string/2 open_xterm/5 peek_byte/1,2 peek_char/1,2
    peek_code/1,2 peek_string/3 phrase/2,3 plus/3 predicate_property/2 print/1,2
    print_message/2 print_message_lines/3 print_toplevel_variables/0 profiler/2 prolog/0
    prolog_alert_signal/2 prolog_choice_attribute/3 prolog_current_choice/1
    prolog_current_frame/1 prolog_cut_to/1 prolog_debug/1 prolog_frame_attribute/3
    prolog_listen/2,3 prolog_load_context/2 prolog_nodebug/1 prolog_skip_frame/1
    prolog_skip_level/2 prolog_stack_property/2 prolog_to_os_filename/2 prolog_unlisten/2
    prompt/2 prompt1/1 protocol/1 protocola/1 protocolling/1 public/1 put/1,2 put_attr/3
    put_attrs/2 put_byte/1,2 put_char/1,2 put_code/1,2 put_dict/3,4 qcompile/1,2
    radial_restraint/0 random_property/1 rational/1,3 read/1,2 read_clause/3 read_link/3
    read_pending_chars/3 read_pending_codes/3 read_string/3,5 read_term/2,3
    read_term_from_atom/3 read_term_with_history/2 recorda/2,3 recorded/2,3 recordz/2,3
    redefine_system_predicate/1 reexport/1,2 register_iri_scheme/3 reload_library_index/0
    rename_file/2 repeat/0 require/1 reset/3 reset_profiler/0 residual_goals/1 retract/1
    retractall/1 rule/2,3 same_file/2 same_term/2 see/1 seeing/1 seek/4 seen/0 select_dict/3
    set_end_of_stream/1 set_flag/2 set_input/1 set_locale/1 set_module/1 set_output/1
    set_prolog_IO/3 set_prolog_flag/2 set_prolog_gc_thread/1 set_prolog_stack/2 set_random/1
    set_stream/2 set_stream_position/2 set_system_IO/3 setarg/3 setenv/2 setlocale/3 setof/3
    setup_call_catcher_cleanup/4 setup_call_cleanup/3 shell/1,2 shift/1 shift_for_copy/1
    sig_atomic/1 size_abstract_term/3 size_file/2 skip/1,2 sleep/1 snapshot/1 sort/2,4
    source_file/1,2 source_file_property/2 source_location/2 split_string/4 stamp_date_time/3
    start_abstract_tabling/3 start_moded_tabling/5 start_subsumptive_tabling/3 start_tabling/3
    statistics/2 stream_pair/3 stream_position_data/3 stream_property/2 string/1
    string_chars/2 string_code/3 string_codes/2 string_concat/3 string_length/2 string_lower/2
    string_upper/2 strip_module/3 style_check/1 sub_atom/5 sub_atom_icasechk/3 sub_string/5
    subsumes_term/2 succ/2 tab/1,2 table/1 tabled_call/1 tell/1 telling/1 term_attvars/2
    term_expansion/2 term_hash/2,4 term_singletons/2 term_string/2,3 term_to_atom/2
    term_variables/2,3 text_to_string/2 thread_affinity/3 thread_alias/1 thread_create/2,3
    thread_detach/1 thread_exit/1 thread_get_message/1,2,3 thread_idle/2
    thread_initialization/1 thread_join/1,2 thread_local/1 thread_peek_message/1,2
    thread_property/2 thread_self/1 thread_send_message/2,3 thread_setconcurrency/2
    thread_signal/2 thread_statistics/3 thread_update/2 thread_wait/2 throw/1 time_file/2
    tmp_file/2 tmp_file_stream/3 tnot/1 told/0 trace/0 tracing/0 transaction/1,2,3
    transaction_updates/1 trie_delete/3 trie_destroy/1 trie_gen/2,3 trie_insert/2,3,4
    trie_lookup/3 trie_new/1 trie_property/2 trie_term/2 trie_update/3 trim_heap/0
    trim_stacks/0 true/0 tty_get_capability/3 tty_goto/2 tty_put/2 tty_size/2 ttyflush/0
    undefined/0 undo/1 unifiable/3 unify_with_occurs_check/2 unload_file/1 unsetenv/1
    untable/1 unwrap_predicate/2 upcase_atom/2 use_foreign_library/1,2 use_module/1,2 var/1
    var_number/2 var_property/2 variant_hash/2 variant_sha1/2 verbose_expansion/1 version/0,1
    visible/1 volatile/1 wait_for_input/3 wildcard_match/2,3 with_mutex/2 with_output_to/2
    with_tty_raw/1 working_directory/2 write/1,2 write_canonical/1,2 write_length/3
    write_term/2,3 writeln/1,2 writeq/1,2 zip_clone/2 zip_close_/2 zip_file_info_/3 zip_lock/1
    zip_open_stream/3 zip_unlock/1 zipper_goto/2 zipper_open_current/3
    zipper_open_new_file_in_zip/4
"""

#: The built-ins whose name is no word. Only the quoted form of a name can be one of them in
#: predicate position (``'='(X, Y)``).
_SYMBOLIC_BUILTINS_TEXT = r"""
    !/0 *->/2 ,/2 ->/2 ./3 :</2 ;/2 </2 =/2 =../2 =:=/2 =</2 ==/2 =@=/2 =\=/2 >/2 >:</2 >=/2 ?=/2
    @/2 @</2 @=</2 @>/2 @>=/2 [|]/2 \+/1 \=/2 \==/2 \=@=/2
"""


def _table(*texts: str) -> FrozenSet[Tuple[str, int]]:
    found: Set[Tuple[str, int]] = set()
    for text in texts:
        for entry in text.split():
            name, _, arities = entry.rpartition("/")
            found.update((name, int(arity)) for arity in arities.split(","))
    return frozenset(found)


_BUILTINS = _table(_BUILTINS_TEXT, _SYMBOLIC_BUILTINS_TEXT)


def is_prolog_builtin(name: str, arity: int) -> bool:
    """Whether Prolog defines the predicate ``name/arity`` itself (``name`` without quotes)."""
    return (name, arity) in _BUILTINS or (name == "call" and arity >= 1)
