"""The words of Lean 4's syntax that no name in a file the kit writes may be.

:data:`LEAN_WORDS` holds the reserved tokens of a Lean file that imports nothing (the parsers that
are built into Lean, and those the ``Init`` library declares), each of the shape of an identifier.
A token is no name: ``axiom example : Ind → Prop`` does not parse, because ``example`` starts a
command. The names of the DECLARATIONS of ``Init`` (``id``, ``flip``, ``measure``) are not in it:
the writer declares its symbols inside a namespace of its own, where they hide those.

The list is read off the sources of Lean, not written by hand: ``tools/lean_words.py`` collects it
from installed toolchains. Generated from Lean 4.34.0, 4.34.1, 4.35.0, 4.36.0 and 4.37.1 (197 words,
the union); regenerate it with a new Lean release.
"""

__all__ = ["LEAN_WORDS"]

LEAN_WORDS = frozenset("""
    Prop Sort StateRefT Type abbrev add_decl_doc all assert_not_exists assert_not_imported at
    attribute axiom bif binder_predicate break builtin_cbv_simproc builtin_cbv_simproc_decl
    builtin_dsimproc builtin_dsimproc_decl builtin_grind_propagator builtin_initialize
    builtin_simproc builtin_simproc_decl by by_elab calc case case' catch cbv_eval cbv_simproc
    cbv_simproc_decl class coinductive coinductive_fixpoint continue dbg_trace
    declare_bitwise_int_theorems declare_bitwise_uint_theorems
    declare_decidable_int_quantifiers declare_decidable_uint_quantifiers declare_int_theorems
    declare_simp_like_tactic declare_syntax_cat declare_uint_theorems decreasing decreasing_by
    def deprecated_module deprecated_syntax deriving do docs_to_verso dsimproc dsimproc_decl
    elab elab_rules else end ensures eval_prec eval_prio example exists export extends finally
    for forall from fun generalizing given grind_annotated grind_propagator have haveI hiding
    idbg if import in include include_str inductive inductive_fixpoint inferInstanceAs infix
    infixl infixr init_quot initialize instance invariant irrelevant leading_parser let letI
    let_delayed let_expr let_fun let_tmp local logNamedError logNamedErrorAt logNamedWarning
    logNamedWarningAt macro macro_rules match match_expr matches max_prec mdata meta mod_cast
    module monotonicity_by mut mutual namespace nat_lit next no_index nofun nomatch
    noncomputable nonrec norm_cast_add_elim notation omit opaque open partial partial_fixpoint
    postfix prefix prelude private protected public rec recall recommended_spelling
    register_error_explanation register_sym_dsimp register_sym_simp register_tactic_tag
    renaming repeat requires return run_cmd run_elab run_meta scoped seal section
    set_library_suggestions set_option show show_term show_term_elab simproc simproc_decl
    sorry standard structure suffices syntax tactic_alt tactic_extension tactic_name
    tactic_tag termination_by then theorem throwNamedError throwNamedErrorAt throws
    trailing_parser try unif_hint universe unless unlock_limits unsafe unseal until using
    variable where while with with_annotate_term with_weak_namespace without_expected_type
""".split())
