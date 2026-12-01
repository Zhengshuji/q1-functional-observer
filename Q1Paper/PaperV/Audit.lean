import Q1Paper.PaperV.MainTheorems

/-!
Q1Paper/PaperV/Audit.lean

The axiom footprint of every declaration of Paper V's Lean development.

Hand-written (the Paper V tree is small; `scripts/generate/lean/generate_audit.py` generates the
Paper II counterpart).  Every audited declaration must depend only on `propext`,
`Classical.choice` and `Quot.sound`; `scripts/checks/lean/check_axiom_audit.py` enforces this on
the output of `lake env lean Q1Paper/PaperV/Audit.lean`.  The 93 lines here are
exactly the 93 `#check`s of `ClaimsCheck.lean`.
-/

-- Fibre.lean
#print axioms Q1Paper.PaperV.fibre
#print axioms Q1Paper.PaperV.mem_fibre
#print axioms Q1Paper.PaperV.fibre_nonempty_iff
#print axioms Q1Paper.PaperV.fibre_eq_coset
#print axioms Q1Paper.PaperV.fibre_prod_nonempty_iff

-- Specialize.lean
#print axioms Q1Paper.PaperV.natDegree_map_eval_of_leadingCoeff_const
#print axioms Q1Paper.PaperV.map_dvd_of_dvd
#print axioms Q1Paper.PaperV.specialized_common_factor

-- LeadingCoeff.lean
#print axioms Q1Paper.PaperV.coeff_det_smul_sub_X
#print axioms Q1Paper.PaperV.coeff_det_smul_sub_X_ne_zero

-- ColumnDrop.lean
#print axioms Q1Paper.PaperV.rank_le_card_compl_of_cols_zero

-- GcdRoot.lean
#print axioms Q1Paper.PaperV.gcd_ne_zero
#print axioms Q1Paper.PaperV.exists_root_of_not_isUnit
#print axioms Q1Paper.PaperV.isCoprime_iff_no_common_root
#print axioms Q1Paper.PaperV.gcd_eq_one_iff_no_common_root

-- ColumnDrop.lean (conclusion step)
#print axioms Q1Paper.PaperV.rank_lt_of_cols_zero
#print axioms Q1Paper.PaperV.column_zero_of_mem

-- Invariant.lean
#print axioms Q1Paper.PaperV.map_mem_of_le_sup
#print axioms Q1Paper.PaperV.invariant_iff_compat_of_le

-- CoeffTest.lean
#print axioms Q1Paper.PaperV.evalRingHom_apply
#print axioms Q1Paper.PaperV.eval_zero_iff_coeff_eval_zero
#print axioms Q1Paper.PaperV.forall_eval_zero_iff_forall_coeff
#print axioms Q1Paper.PaperV.exists_forall_eval_zero_iff_exists_forall_coeff

-- KerRank.lean (Proposition 17, rank kernel)
#print axioms Q1Paper.PaperV.rank_lt_of_le_ker
#print axioms Q1Paper.PaperV.matrix_rank_lt_of_le_ker

-- FibreDim.lean (Theorem 2, product dimension)
#print axioms Q1Paper.PaperV.mem_pi_const
#print axioms Q1Paper.PaperV.finrank_pi_const
#print axioms Q1Paper.PaperV.finrank_iInf_comap_proj
#print axioms Q1Paper.PaperV.le_of_finrank_eq_one

-- UnitIdeal.lean (Bezout step)
#print axioms Q1Paper.PaperV.exists_combination_eq_one_of_gcd_eq_one
#print axioms Q1Paper.PaperV.ideal_span_eq_top_of_gcd_eq_one
#print axioms Q1Paper.PaperV.exists_combination_eq_one
#print axioms Q1Paper.PaperV.exists_common_root_of_not_isUnit
#print axioms Q1Paper.PaperV.isUnit_gcd_iff_no_common_root
#print axioms Q1Paper.PaperV.eval_det_submatrix
#print axioms Q1Paper.PaperV.exists_eval_ne_zero_of_isUnit_gcd
#print axioms Q1Paper.PaperV.exists_submatrix_det_ne_zero_of_le_rank
#print axioms Q1Paper.PaperV.le_rank_of_det_submatrix_ne_zero
#print axioms Q1Paper.PaperV.le_rank_map_of_isUnit_gcd_minor
#print axioms Q1Paper.PaperV.not_isUnit_gcd_of_forall_eval_eq_zero

-- UnionZeros.lean (Theorem 13 covering step)
#print axioms Q1Paper.PaperV.eq_zero_of_forall_eval_eq_zero
#print axioms Q1Paper.PaperV.exists_forall_eval_ne_zero
#print axioms Q1Paper.PaperV.exists_eq_zero_of_forall_exists_eval_eq_zero

-- Fibre.lean / FibreDim.lean (Theorem 2, assembled)
#print axioms Q1Paper.PaperV.fibre_prod_coset
#print axioms Q1Paper.PaperV.fibre_dir_finrank
#print axioms Q1Paper.PaperV.exists_minor_ne_zero_of_det_ne_zero

-- RootBound.lean (Theorem 8 counting step)
#print axioms Q1Paper.PaperV.card_roots_le_natDegree
#print axioms Q1Paper.PaperV.exists_ne_root_of_card
#print axioms Q1Paper.PaperV.rank_mul_of_det_ne_zero
#print axioms Q1Paper.PaperV.rank_smul_sub_mul_of_det_ne_zero

-- CriticalSet.lean (Theorem 13, finiteness of the critical set)
#print axioms Q1Paper.PaperV.natDegree_det_smul_sub_X_le
#print axioms Q1Paper.PaperV.card_roots_le_of_coeff_ne_zero

-- UniformBadness.lean (uniform ⇒ pointwise)
#print axioms Q1Paper.PaperV.exists_common_root_of_uniform_factor
#print axioms Q1Paper.PaperV.map_evalRingHom_map_C

-- Necessity.lean (Corollary 10, root step)
#print axioms Q1Paper.PaperV.exists_root_of_natDegree_pos
#print axioms Q1Paper.PaperV.exists_common_root_of_divisor

-- Gauss.lean (Corollary 10, Gauss step)
#print axioms Q1Paper.PaperV.exists_primitive_divisor_of_monic_dvd
#print axioms Q1Paper.PaperV.exists_common_root_of_gcd
#print axioms Q1Paper.PaperV.exists_common_root_of_gcd_family

-- CriterionNecessity.lean (Theorem 4, necessity in matrix form)
#print axioms Q1Paper.PaperV.rank_lt_of_gcd_pos

-- Probability.lean (Theorem 8 / Theorem 19 counting core)
#print axioms Q1Paper.PaperV.badPairs
#print axioms Q1Paper.PaperV.goodPairs
#print axioms Q1Paper.PaperV.schwartz_zippel_zero_count
#print axioms Q1Paper.PaperV.card_badPairs_le
#print axioms Q1Paper.PaperV.two_grid_bad_bound
#print axioms Q1Paper.PaperV.two_grid_bad_bound_univ
#print axioms Q1Paper.PaperV.one_sub_le_div_of_add_eq
#print axioms Q1Paper.PaperV.two_grid_good_bound
#print axioms Q1Paper.PaperV.two_grid_failure_bound_of_schwartz_zippel

-- ResultantBound.lean (Theorem 8/19 resultant-degree kernel)
#print axioms Q1Paper.PaperV.natDegree_det_le
#print axioms Q1Paper.PaperV.sylvester_entry_natDegree_le
#print axioms Q1Paper.PaperV.resultant_natDegree_le
#print axioms Q1Paper.PaperV.resultant_natDegree_le_sq
#print axioms Q1Paper.PaperV.resultant_ne_zero_of_isCoprime
#print axioms Q1Paper.PaperV.not_isCoprime_of_resultant_eq_zero
#print axioms Q1Paper.PaperV.exists_bezout_C_resultant

-- ResultantSoundness.lean (Theorem 8/19 soundness kernel)
#print axioms Q1Paper.PaperV.resultant_eq_zero_of_forall_common_root

-- Enumeration.lean (Theorem 22, enumerative skeleton)
#print axioms Q1Paper.PaperV.exists_iff_exists_mem_finset
#print axioms Q1Paper.PaperV.decidable_exists_of_complete_finset

-- FixedRowFibre.lean (Theorem 28, fixed-row fibre)
#print axioms Q1Paper.PaperV.fixedRowFibre
#print axioms Q1Paper.PaperV.mem_fixedRowFibre
#print axioms Q1Paper.PaperV.fixedRowFibre_nonempty_iff
#print axioms Q1Paper.PaperV.fixedRowFibre_nonempty_iff_sup
#print axioms Q1Paper.PaperV.fixedRowFibre_eq_coset

-- FixedRowFibreDim.lean (Theorem 28, dimension r * dim (T inf U))
#print axioms Q1Paper.PaperV.fixedRowDir
#print axioms Q1Paper.PaperV.mem_fixedRowDir
#print axioms Q1Paper.PaperV.fixedRowDirEquiv
#print axioms Q1Paper.PaperV.finrank_fixedRowDir

-- FixedRowA0ker.lean (Theorem 29 L1, A0ker = non-injective locus)
#print axioms Q1Paper.PaperV.A0kerLM
#print axioms Q1Paper.PaperV.A0kerLM_apply
#print axioms Q1Paper.PaperV.mem_A0ker_iff_ne_bot
#print axioms Q1Paper.PaperV.mem_A0ker_iff_not_injective
#print axioms Q1Paper.PaperV.mem_A0ker_iff_finrank_lt
