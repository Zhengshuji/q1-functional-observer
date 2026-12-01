import Q1Paper.PaperV.MainTheorems

/-!
Q1Paper/PaperV/ClaimsCheck.lean

Machine-checked index: one `#check` per formalised item of `Claims.lean`.  A rename
breaks this build instead of silently invalidating the claims table.  The 93
declarations here are exactly the 93 `#print axioms` lines of `Audit.lean`.
-/

-- §II  The fibre (Theorem 2)
#check @Q1Paper.PaperV.fibre
#check @Q1Paper.PaperV.mem_fibre
#check @Q1Paper.PaperV.fibre_nonempty_iff
#check @Q1Paper.PaperV.fibre_eq_coset
#check @Q1Paper.PaperV.fibre_prod_nonempty_iff

-- §III  Lemma 5 and its corollary (Corollary 10)
#check @Q1Paper.PaperV.natDegree_map_eval_of_leadingCoeff_const
#check @Q1Paper.PaperV.map_dvd_of_dvd
#check @Q1Paper.PaperV.specialized_common_factor

-- §III  The λ-leading coefficient of a d'-minor (Theorem 4's hypothesis)
#check @Q1Paper.PaperV.coeff_det_smul_sub_X
#check @Q1Paper.PaperV.coeff_det_smul_sub_X_ne_zero

-- §IV  Proposition 16 (column drop), rank step
#check @Q1Paper.PaperV.rank_le_card_compl_of_cols_zero

-- §III  gcd is a unit ⟺ no common root (Theorem 4's algebraic core)
#check @Q1Paper.PaperV.gcd_ne_zero
#check @Q1Paper.PaperV.exists_root_of_not_isUnit
#check @Q1Paper.PaperV.isCoprime_iff_no_common_root
#check @Q1Paper.PaperV.gcd_eq_one_iff_no_common_root

-- §IV  Proposition 16 (column drop), conclusion step
#check @Q1Paper.PaperV.rank_lt_of_cols_zero
#check @Q1Paper.PaperV.column_zero_of_mem

-- §V  Theorem 22, structure step
#check @Q1Paper.PaperV.map_mem_of_le_sup
#check @Q1Paper.PaperV.invariant_iff_compat_of_le

-- §IV  Proposition 11 (coefficient test)
#check @Q1Paper.PaperV.evalRingHom_apply
#check @Q1Paper.PaperV.eval_zero_iff_coeff_eval_zero
#check @Q1Paper.PaperV.forall_eval_zero_iff_forall_coeff
#check @Q1Paper.PaperV.exists_forall_eval_zero_iff_exists_forall_coeff

-- §IV  Proposition 17 (column dependence, rank kernel)
#check @Q1Paper.PaperV.rank_lt_of_le_ker
#check @Q1Paper.PaperV.matrix_rank_lt_of_le_ker

-- §II  Theorem 2, product dimension
#check @Q1Paper.PaperV.mem_pi_const
#check @Q1Paper.PaperV.finrank_pi_const
#check @Q1Paper.PaperV.finrank_iInf_comap_proj
#check @Q1Paper.PaperV.le_of_finrank_eq_one

-- UnitIdeal.lean (Bezout step)
#check @Q1Paper.PaperV.exists_combination_eq_one_of_gcd_eq_one
#check @Q1Paper.PaperV.ideal_span_eq_top_of_gcd_eq_one
#check @Q1Paper.PaperV.exists_combination_eq_one
#check @Q1Paper.PaperV.exists_common_root_of_not_isUnit
#check @Q1Paper.PaperV.isUnit_gcd_iff_no_common_root
#check @Q1Paper.PaperV.eval_det_submatrix
#check @Q1Paper.PaperV.exists_eval_ne_zero_of_isUnit_gcd
#check @Q1Paper.PaperV.exists_submatrix_det_ne_zero_of_le_rank
#check @Q1Paper.PaperV.le_rank_of_det_submatrix_ne_zero
#check @Q1Paper.PaperV.le_rank_map_of_isUnit_gcd_minor
#check @Q1Paper.PaperV.not_isUnit_gcd_of_forall_eval_eq_zero

-- UnionZeros.lean (Theorem 13 covering step)
#check @Q1Paper.PaperV.eq_zero_of_forall_eval_eq_zero
#check @Q1Paper.PaperV.exists_forall_eval_ne_zero
#check @Q1Paper.PaperV.exists_eq_zero_of_forall_exists_eval_eq_zero

-- Fibre.lean / FibreDim.lean (Theorem 2, assembled)
#check @Q1Paper.PaperV.fibre_prod_coset
#check @Q1Paper.PaperV.fibre_dir_finrank
#check @Q1Paper.PaperV.exists_minor_ne_zero_of_det_ne_zero

-- RootBound.lean (Theorem 8 counting step)
#check @Q1Paper.PaperV.card_roots_le_natDegree
#check @Q1Paper.PaperV.exists_ne_root_of_card
#check @Q1Paper.PaperV.rank_mul_of_det_ne_zero
#check @Q1Paper.PaperV.rank_smul_sub_mul_of_det_ne_zero

-- CriticalSet.lean (Theorem 13, finiteness of the critical set)
#check @Q1Paper.PaperV.natDegree_det_smul_sub_X_le
#check @Q1Paper.PaperV.card_roots_le_of_coeff_ne_zero

-- UniformBadness.lean (uniform ⇒ pointwise)
#check @Q1Paper.PaperV.exists_common_root_of_uniform_factor
#check @Q1Paper.PaperV.map_evalRingHom_map_C

-- Necessity.lean (Corollary 10, root step)
#check @Q1Paper.PaperV.exists_root_of_natDegree_pos
#check @Q1Paper.PaperV.exists_common_root_of_divisor

-- Gauss.lean (Corollary 10, Gauss step)
#check @Q1Paper.PaperV.exists_primitive_divisor_of_monic_dvd
#check @Q1Paper.PaperV.exists_common_root_of_gcd
#check @Q1Paper.PaperV.exists_common_root_of_gcd_family

-- CriterionNecessity.lean (Theorem 4, necessity in matrix form)
#check @Q1Paper.PaperV.rank_lt_of_gcd_pos

-- Probability.lean (Theorem 8 / Theorem 19 counting core)
#check @Q1Paper.PaperV.badPairs
#check @Q1Paper.PaperV.goodPairs
#check @Q1Paper.PaperV.schwartz_zippel_zero_count
#check @Q1Paper.PaperV.card_badPairs_le
#check @Q1Paper.PaperV.two_grid_bad_bound
#check @Q1Paper.PaperV.two_grid_bad_bound_univ
#check @Q1Paper.PaperV.one_sub_le_div_of_add_eq
#check @Q1Paper.PaperV.two_grid_good_bound
#check @Q1Paper.PaperV.two_grid_failure_bound_of_schwartz_zippel

-- ResultantBound.lean (Theorem 8/19 resultant-degree kernel)
#check @Q1Paper.PaperV.natDegree_det_le
#check @Q1Paper.PaperV.sylvester_entry_natDegree_le
#check @Q1Paper.PaperV.resultant_natDegree_le
#check @Q1Paper.PaperV.resultant_natDegree_le_sq
#check @Q1Paper.PaperV.resultant_ne_zero_of_isCoprime
#check @Q1Paper.PaperV.not_isCoprime_of_resultant_eq_zero
#check @Q1Paper.PaperV.exists_bezout_C_resultant

-- ResultantSoundness.lean (Theorem 8/19 soundness kernel)
#check @Q1Paper.PaperV.resultant_eq_zero_of_forall_common_root

-- Enumeration.lean (Theorem 22, enumerative skeleton)
#check @Q1Paper.PaperV.exists_iff_exists_mem_finset
#check @Q1Paper.PaperV.decidable_exists_of_complete_finset

-- FixedRowFibre.lean (Theorem 28, fixed-row fibre)
#check @Q1Paper.PaperV.fixedRowFibre
#check @Q1Paper.PaperV.mem_fixedRowFibre
#check @Q1Paper.PaperV.fixedRowFibre_nonempty_iff
#check @Q1Paper.PaperV.fixedRowFibre_nonempty_iff_sup
#check @Q1Paper.PaperV.fixedRowFibre_eq_coset

-- FixedRowFibreDim.lean (Theorem 28, dimension r * dim (T inf U))
#check @Q1Paper.PaperV.fixedRowDir
#check @Q1Paper.PaperV.mem_fixedRowDir
#check @Q1Paper.PaperV.fixedRowDirEquiv
#check @Q1Paper.PaperV.finrank_fixedRowDir

-- FixedRowA0ker.lean (Theorem 29 L1, A0ker = non-injective locus)
#check @Q1Paper.PaperV.A0kerLM
#check @Q1Paper.PaperV.A0kerLM_apply
#check @Q1Paper.PaperV.mem_A0ker_iff_ne_bot
#check @Q1Paper.PaperV.mem_A0ker_iff_not_injective
#check @Q1Paper.PaperV.mem_A0ker_iff_finrank_lt
