import Mathlib

/-!
# `Q1Paper/PaperV/Research/Theorem13/ExpandedModel/Incidence/QuotientRank.lean` — the quotient-space maximal-rank theorem (806 certificate)

This file is a **Lean certificate for the linear-algebra core of 806**, not the full
THIN-FEAS theorem: no algebraic geometry and no Theorem 13 appear here.  Everything below is
finite-dimensional linear algebra over `ℂ`.

## Setting

* `V` is a finite-dimensional `ℂ`-vector space, `S : Submodule ℂ V` is a subspace,
  `a = finrank ℂ S`, and `π = Submodule.mkQ S : V →ₗ[ℂ] V ⧸ S`.
* `q : ℕ`, `p : Fin q → V`, and `r = finrank ℂ (span ℂ (range (fun i => π (p i))))`.
* For `σ : Fin q → S` put `row σ i = p i - (σ i : V)` and
  `rank σ = finrank ℂ (span ℂ (range (row σ)))`.

## What is proved (no `sorry`, no custom axioms)

1. `rank_row_le` — **upper bound**: `rank σ ≤ a + r` for every `σ`.
2. `exists_rank_row_eq` — **attainment**: if `q ≥ a + r` then some `σ` has `rank σ = a + r`.
3. `forall_rank_row_lt_iff` — **corollary** (the discrete form used by 806).

## Role of the hypothesis `q ≥ a + r`

The sharp hypothesis is `q ≥ a + r` (the task's `q > a + r` is stronger, hence also covered).
Write `K = ker M` for the kernel of the coefficient map
`M : (Fin q → ℂ) →ₗ[ℂ] V ╸ S`, `M c = ∑ i, c i • π (p i)`.  Then `finrank K = q - r`
(`finrank_ker_coeffMap`), so `q ≥ a + r` is exactly what makes `finrank K ≥ a`, i.e. it buys a
surjection `K ↠ S` (`exists_surjective_ker`); that surjection is what lets us prescribe the
`S`-components of the rows.  The hypothesis is sharp and cannot be dropped: `rank σ` is the
dimension of the span of `q` vectors, hence `rank σ ≤ q`, so for `q < a + r` attainment fails
for trivial reasons.

The general linear-algebra input is `exists_sigma_of_linearMap`: every linear map
`g : K →ₗ[ℂ] S` out of a submodule `K ≤ (ι → ℂ)` is of the form `c ↦ ∑ i, c i • σ i`.  It is
proved by induction on `finrank K`, peeling off one coordinate functional at a time — this is
where the "`C` is row-full-rank, so `S^q → S^a` is onto" step of 806 is formalised.
-/

namespace Q1Paper.PaperV

open Module

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-! ### The dimension identity behind the upper bound -/

/-- **Rank–nullity for the quotient map restricted to a span.**

For any family `r : Fin q → V` and any subspace `S`,
`dim span (range r) = dim span (range (π ∘ r)) + dim (span (range r) ⊓ S)`. -/
theorem finrank_span_eq_finrank_map_mkQ_add (S : Submodule ℂ V) {q : ℕ} (r : Fin q → V) :
    Module.finrank ℂ ↥(Submodule.span ℂ (Set.range r)) =
      Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i => Submodule.mkQ S (r i))) +
        Module.finrank ℂ ↥(Submodule.span ℂ (Set.range r) ⊓ S) := by
  classical
  set T : Submodule ℂ V := Submodule.span ℂ (Set.range r)
  let ψ : ↥T →ₗ[ℂ] V ⧸ S := (Submodule.mkQ S).comp T.subtype
  have hran : ψ.range = Submodule.span ℂ (Set.range fun i => Submodule.mkQ S (r i)) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
    rfl
  have hker : Module.finrank ℂ ↥ψ.ker = Module.finrank ℂ ↥(T ⊓ S) := by
    have e : ↥ψ.ker ≃ₗ[ℂ] ↥(T ⊓ S) :=
      { toFun := fun x =>
          ⟨(x.1 : V), by
            refine Submodule.mem_inf.mpr ⟨x.1.2, ?_⟩
            have hx : (Submodule.mkQ S) ((x.1 : ↥T) : V) = 0 := x.2
            rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx⟩
        invFun := fun y =>
          ⟨⟨(y.1 : V), (Submodule.mem_inf.mp y.2).1⟩, by
            show (Submodule.mkQ S) (y.1 : V) = 0
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact (Submodule.mem_inf.mp y.2).2⟩
        left_inv := fun x => Subtype.ext (Subtype.ext rfl)
        right_inv := fun y => Subtype.ext rfl
        map_add' := fun x y => Subtype.ext rfl
        map_smul' := fun a x => Subtype.ext rfl }
    exact e.finrank_eq
  have h := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hran, hker] at h
  omega

omit [FiniteDimensional ℂ V] in
/-- The `π`-images of the rows `p i - σ i` span the same subspace as those of the `p i`. -/
theorem span_mkQ_row (S : Submodule ℂ V) {q : ℕ} (p : Fin q → V) (σ : Fin q → S) :
    Submodule.span ℂ (Set.range fun i => Submodule.mkQ S (p i - (σ i : V))) =
      Submodule.span ℂ (Set.range fun i => Submodule.mkQ S (p i)) := by
  have h : (fun i => Submodule.mkQ S (p i - (σ i : V))) = (fun i => Submodule.mkQ S (p i)) := by
    funext i
    have h0 : (Submodule.mkQ S) ((σ i : V)) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact (σ i).2
    rw [map_sub, h0, sub_zero]
  rw [h]

/-! ### 1. Upper bound -/

/-- **Upper bound.** Every `σ : Fin q → S` satisfies `rank σ ≤ a + r`. -/
theorem rank_row_le (S : Submodule ℂ V) {q : ℕ} (p : Fin q → V) (σ : Fin q → S) :
    Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i => p i - (σ i : V))) ≤
      Module.finrank ℂ S +
        Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i => Submodule.mkQ S (p i))) := by
  rw [finrank_span_eq_finrank_map_mkQ_add S (fun i => p i - (σ i : V)), span_mkQ_row S p σ]
  have hle : Module.finrank ℂ
        ↥(Submodule.span ℂ (Set.range fun i => p i - (σ i : V)) ⊓ S) ≤ Module.finrank ℂ S :=
    Submodule.finrank_mono inf_le_right
  omega

/-! ### 2. An abstract realisation lemma for linear maps out of a function-space submodule -/

/-- **Every linear map out of `K ≤ (ι → ℂ)` is a coefficient combination.**

For a submodule `K` of the function space `ι → ℂ` and any linear map `g : K →ₗ[ℂ] S`, there is a
family `σ : ι → S` with `g c = ∑ i, c i • σ i` for all `c ∈ K`. -/
theorem exists_sigma_of_linearMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Type*} [AddCommGroup S] [Module ℂ S] :
    ∀ (n : ℕ) (K : Submodule ℂ (ι → ℂ)), Module.finrank ℂ ↥K ≤ n → ∀ (g : ↥K →ₗ[ℂ] S),
      ∃ σ : ι → S, ∀ c : ↥K, g c = ∑ i, (c : ι → ℂ) i • σ i
  | 0, K, hK, g => by
    refine ⟨fun _ => 0, fun c => ?_⟩
    have hbot : K = ⊥ :=
      (Submodule.finrank_eq_zero (R := ℂ) (S := K)).mp (Nat.le_zero.mp hK)
    have hc0 : c = 0 := by
      apply Subtype.ext
      have hmem : (c : ι → ℂ) ∈ (⊥ : Submodule ℂ (ι → ℂ)) := hbot ▸ c.2
      simpa using (Submodule.mem_bot ℂ).mp hmem
    simp [hc0]
  | n + 1, K, hK, g => by
    by_cases hsmall : Module.finrank ℂ ↥K ≤ n
    · exact exists_sigma_of_linearMap n K hsmall g
    · push Not at hsmall
      have hKne : K ≠ ⊥ := by
        intro h
        rw [h] at hsmall
        simp at hsmall
      obtain ⟨c₀, hc₀K, hc₀ne⟩ : ∃ c₀ ∈ K, c₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hKne ((Submodule.eq_bot_iff K).mpr h)
      have hex : ∃ i, c₀ i ≠ 0 := by
        by_contra h
        push Not at h
        exact hc₀ne (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      let proj₀ : (ι → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj (φ := fun _ : ι => ℂ) i₀
      let K' : Submodule ℂ (ι → ℂ) := K ⊓ LinearMap.ker proj₀
      have hK'le : K' ≤ K := inf_le_left
      have hK'lt : K' < K := by
        refine lt_of_le_of_ne hK'le ?_
        intro heq
        have hmem : c₀ ∈ K' := heq ▸ hc₀K
        have h2 : c₀ ∈ LinearMap.ker proj₀ := (Submodule.mem_inf.mp hmem).2
        exact hi₀ (by simpa [proj₀] using h2)
      have hfin' : Module.finrank ℂ ↥K' < Module.finrank ℂ ↥K :=
        Submodule.finrank_lt_finrank_of_lt hK'lt
      have hle' : Module.finrank ℂ ↥K' ≤ n := by omega
      obtain ⟨τ, hτ⟩ :=
        exists_sigma_of_linearMap n K' hle' (g.comp (Submodule.inclusion hK'le))
      set c₀K : ↥K := ⟨c₀, hc₀K⟩ with hc₀Kdef
      have hc₀val : c₀ i₀ ≠ 0 := hi₀
      let δ : S := (c₀ i₀)⁻¹ • (g c₀K - ∑ i, c₀ i • τ i)
      refine ⟨fun i => τ i + (Pi.single i₀ δ : ι → S) i, fun c => ?_⟩
      show g c = ∑ i, (c : ι → ℂ) i • (τ i + (Pi.single i₀ δ : ι → S) i)
      have hsum : ∑ i, (c : ι → ℂ) i • (τ i + (Pi.single i₀ δ : ι → S) i)
          = (∑ i, (c : ι → ℂ) i • τ i) + (c : ι → ℂ) i₀ • δ := by
        have hpt : ∀ i, (c : ι → ℂ) i • (τ i + (Pi.single i₀ δ : ι → S) i)
            = (c : ι → ℂ) i • τ i + (c : ι → ℂ) i • (Pi.single i₀ δ : ι → S) i :=
          fun i => smul_add _ _ _
        rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single i₀ (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
        simp
      rw [hsum]
      set lam : ℂ := (c : ι → ℂ) i₀ * (c₀ i₀)⁻¹ with hlamdef
      have harith : ((c : ι → ℂ) i₀ * (c₀ i₀)⁻¹) * c₀ i₀ = (c : ι → ℂ) i₀ := by
        rw [mul_assoc, inv_mul_cancel₀ hc₀val, mul_one]
      have hc'K : ((c : ι → ℂ) - lam • c₀) ∈ K :=
        Submodule.sub_mem K c.2 (Submodule.smul_mem K lam hc₀K)
      have hc'ker : ((c : ι → ℂ) - lam • c₀) ∈ LinearMap.ker proj₀ := by
        rw [LinearMap.mem_ker]
        show ((c : ι → ℂ) - lam • c₀) i₀ = 0
        simp only [Pi.sub_apply, Pi.smul_apply, hlamdef, smul_eq_mul, harith, sub_self]
      let c' : ↥K' := ⟨(c : ι → ℂ) - lam • c₀, Submodule.mem_inf.mpr ⟨hc'K, hc'ker⟩⟩
      have hτc' : g (Submodule.inclusion hK'le c') = ∑ i, ((c' : ↥K') : ι → ℂ) i • τ i := hτ c'
      have hincl : (Submodule.inclusion hK'le) c' = c - lam • c₀K := by
        apply Subtype.ext
        simp [c', hc₀Kdef]
      have hgc : g (Submodule.inclusion hK'le c') = g c - lam • g c₀K := by
        rw [hincl, map_sub, map_smul]
      have hsumc' : ∑ i, ((c' : ↥K') : ι → ℂ) i • τ i
          = (∑ i, (c : ι → ℂ) i • τ i) - lam • (∑ i, c₀ i • τ i) := by
        have hval : ∀ i, ((c' : ↥K') : ι → ℂ) i = (c : ι → ℂ) i - lam * c₀ i := fun i => rfl
        have hpt : ∀ i, ((c' : ↥K') : ι → ℂ) i • τ i
            = (c : ι → ℂ) i • τ i - lam • (c₀ i • τ i) := by
          intro i
          rw [hval i, sub_smul, mul_smul]
        rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib, Finset.smul_sum]
      have h1 : g c - lam • g c₀K
          = (∑ i, (c : ι → ℂ) i • τ i) - lam • (∑ i, c₀ i • τ i) := by
        rw [← hgc, hτc', hsumc']
      have hδ : (c₀ i₀) • δ = g c₀K - ∑ i, c₀ i • τ i := by
        simp only [δ, smul_smul, mul_inv_cancel₀ hc₀val, one_smul]
      have h2 : lam • (g c₀K - ∑ i, c₀ i • τ i) = (c : ι → ℂ) i₀ • δ := by
        rw [← hδ, smul_smul, hlamdef, harith]
      calc g c = (g c - lam • g c₀K) + lam • g c₀K := by abel
        _ = ((∑ i, (c : ι → ℂ) i • τ i) - lam • (∑ i, c₀ i • τ i)) + lam • g c₀K := by
              rw [h1]
        _ = (∑ i, (c : ι → ℂ) i • τ i) + lam • (g c₀K - ∑ i, c₀ i • τ i) := by
              rw [smul_sub]; abel
        _ = (∑ i, (c : ι → ℂ) i • τ i) + (c : ι → ℂ) i₀ • δ := by rw [h2]

/-! ### 3. The coefficient map `M`, its kernel, and the attainment theorem -/

variable (S : Submodule ℂ V) (q : ℕ) (p : Fin q → V)

/-- The coefficient map `M c = ∑ i, c i • π (p i) : V ⧸ S`, i.e. `c` acts on the `p i` and is then
projected to the quotient. -/
def coeffMap : (Fin q → ℂ) →ₗ[ℂ] V ⧸ S :=
  { toFun := fun c => ∑ i, c i • (Submodule.mkQ S) (p i)
    map_add' := by
      intro a b
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro r a
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul, RingHom.id_apply] }

omit [FiniteDimensional ℂ V] in
/-- `M c` is the projection of `∑ i, c i • p i`. -/
theorem coeffMap_apply_eq (c : Fin q → ℂ) :
    coeffMap S q p c = (Submodule.mkQ S) (∑ i, c i • p i) := by
  show (∑ i, c i • (Submodule.mkQ S) (p i)) = (Submodule.mkQ S) (∑ i, c i • p i)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul])

omit [FiniteDimensional ℂ V] in
/-- The range of `M` is the span of the `π (p i)`. -/
theorem range_coeffMap :
    (coeffMap S q p).range = Submodule.span ℂ (Set.range fun i => Submodule.mkQ S (p i)) := by
  apply le_antisymm
  · rintro y ⟨c, rfl⟩
    have hc : (coeffMap S q p) c = ∑ i, c i • (Submodule.mkQ S) (p i) := rfl
    rw [hc]
    exact Submodule.sum_mem (t := Finset.univ)
      (Submodule.span ℂ (Set.range fun i => Submodule.mkQ S (p i)))
      (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · refine Submodule.span_le.mpr ?_
    rintro y ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    show ∑ j, (Pi.single i (1 : ℂ) : Fin q → ℂ) j • (Submodule.mkQ S) (p j) = Submodule.mkQ S (p i)
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp

omit [FiniteDimensional ℂ V] in
/-- **Dimension of the kernel of `M`**: `finrank (ker M) = q - r`. -/
theorem finrank_ker_coeffMap :
    Module.finrank ℂ ↥(LinearMap.ker (coeffMap S q p)) =
      q - Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i => Submodule.mkQ S (p i))) := by
  have h := LinearMap.finrank_range_add_finrank_ker (coeffMap S q p)
  rw [range_coeffMap] at h
  have hq : Module.finrank ℂ (Fin q → ℂ) = q := by
    simpa using finrank_fintype_fun_eq_card ℂ (η := Fin q)
  rw [hq] at h
  omega

/-- `c ↦ ∑ i, c i • p i` as a linear map `ker M → S` (the sum lies in `S` because `M c = 0`). -/
def combineLinear : ↥(LinearMap.ker (coeffMap S q p)) →ₗ[ℂ] S :=
  { toFun := fun c =>
      ⟨∑ i, (c : Fin q → ℂ) i • p i, by
        have hc : (coeffMap S q p) (c : Fin q → ℂ) = 0 := c.2
        rw [coeffMap_apply_eq] at hc
        exact (Submodule.Quotient.mk_eq_zero S).mp (by rw [← Submodule.mkQ_apply]; exact hc)⟩
    map_add' := by
      intro a b
      apply Subtype.ext
      simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro r a
      apply Subtype.ext
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [smul_smul]) }

/-- **A surjection `ker M ↠ S` exists as soon as `finrank (ker M) ≥ finrank S`.** -/
theorem exists_surjective_ker
    (h : Module.finrank ℂ S ≤ Module.finrank ℂ ↥(LinearMap.ker (coeffMap S q p))) :
    ∃ f : ↥(LinearMap.ker (coeffMap S q p)) →ₗ[ℂ] S, Function.Surjective f := by
  classical
  let K := LinearMap.ker (coeffMap S q p)
  let bK : Basis (Fin (Module.finrank ℂ ↥K)) ℂ ↥K := Module.finBasis ℂ ↥K
  let bS : Basis (Fin (Module.finrank ℂ S)) ℂ S := Module.finBasis ℂ S
  let emb : Fin (Module.finrank ℂ S) → Fin (Module.finrank ℂ ↥K) := fun j => Fin.castLE h j
  let v : Fin (Module.finrank ℂ ↥K) → S :=
    fun i => if hi : (i : ℕ) < Module.finrank ℂ S then bS ⟨i, hi⟩ else 0
  let f : ↥K →ₗ[ℂ] S := (bK.constr ℂ) v
  refine ⟨f, ?_⟩
  have hmem : ∀ j : Fin (Module.finrank ℂ S), bS j ∈ f.range := by
    intro j
    refine ⟨bK (emb j), ?_⟩
    show f (bK (emb j)) = bS j
    rw [Basis.constr_basis]
    simp [v, emb]
  have htop : f.range = ⊤ := by
    have hle : Submodule.span ℂ (Set.range bS) ≤ f.range :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hmem j)
    rw [Basis.span_eq] at hle
    exact top_le_iff.mp hle
  exact LinearMap.range_eq_top.mp htop

/-- **Attainment.** If `q ≥ a + r` then some `σ : Fin q → S` attains `rank σ = a + r`. -/
theorem exists_rank_row_eq
    (hq : Module.finrank ℂ S +
        Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i => Submodule.mkQ S (p i))) ≤ q) :
    ∃ σ : Fin q → S,
      Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i => p i - (σ i : V))) =
        Module.finrank ℂ S +
          Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i => Submodule.mkQ S (p i))) := by
  classical
  let K := LinearMap.ker (coeffMap S q p)
  have hK : Module.finrank ℂ S ≤ Module.finrank ℂ ↥K := by
    rw [finrank_ker_coeffMap S q p]
    omega
  obtain ⟨f, hf⟩ := exists_surjective_ker S q p hK
  let g : ↥K →ₗ[ℂ] S := combineLinear S q p - f
  obtain ⟨σ, hσ⟩ := exists_sigma_of_linearMap (S := S) (Module.finrank ℂ ↥K) K le_rfl g
  have hmem : ∀ c : ↥K,
      ((f c : S) : V) = ∑ i, (c : Fin q → ℂ) i • (p i - (σ i : V)) := by
    intro c
    have h1 : ((g c : S) : V) = ∑ i, (c : Fin q → ℂ) i • (σ i : V) := by
      rw [hσ c]
      simp
    have h2 : ((combineLinear S q p c : S) : V) = ∑ i, (c : Fin q → ℂ) i • p i := rfl
    have hgf : ((g c : S) : V) = ((combineLinear S q p c : S) : V) - ((f c : S) : V) := by
      simp [g]
    have h3 : ((g c : S) : V) + ((f c : S) : V) = ∑ i, (c : Fin q → ℂ) i • p i := by
      rw [hgf, h2]
      abel
    calc ((f c : S) : V)
        = (∑ i, (c : Fin q → ℂ) i • p i) - ((g c : S) : V) := by rw [← h3]; abel
      _ = (∑ i, (c : Fin q → ℂ) i • p i) - (∑ i, (c : Fin q → ℂ) i • (σ i : V)) := by rw [h1]
      _ = ∑ i, (c : Fin q → ℂ) i • (p i - (σ i : V)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun i _ => by rw [smul_sub])
  have hspan : S ≤ Submodule.span ℂ (Set.range fun i => p i - (σ i : V)) := by
    intro x hx
    obtain ⟨c, hc⟩ := hf ⟨x, hx⟩
    have hx' : x = ((f c : S) : V) := by rw [hc]
    rw [hx', hmem c]
    exact Submodule.sum_mem (t := Finset.univ) _
      (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hinf : Submodule.span ℂ (Set.range fun i => p i - (σ i : V)) ⊓ S = S :=
    inf_eq_right.mpr hspan
  refine ⟨σ, ?_⟩
  rw [finrank_span_eq_finrank_map_mkQ_add S (fun i => p i - (σ i : V)), span_mkQ_row S p σ, hinf]
  omega

/-- **Corollary (the discrete form used by 806).**  Assume `a + r ≤ d'` and `q ≥ a + r`.  Then
`(∀ σ, rank σ < d') ↔ r < d' - a`. -/
theorem forall_rank_row_lt_iff (d' : ℕ)
    (hd : Module.finrank ℂ S +
        Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i => Submodule.mkQ S (p i))) ≤ d')
    (hq : Module.finrank ℂ S +
        Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i => Submodule.mkQ S (p i))) ≤ q) :
    (∀ σ : Fin q → S,
        Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i => p i - (σ i : V))) < d') ↔
      Module.finrank ℂ ↥(Submodule.span ℂ (Set.range fun i => Submodule.mkQ S (p i))) <
        d' - Module.finrank ℂ S := by
  constructor
  · intro hall
    obtain ⟨σ, hσ⟩ := exists_rank_row_eq S q p hq
    have := hall σ
    omega
  · intro hr σ
    have h1 := rank_row_le S p σ
    omega

end

end Q1Paper.PaperV

/-! ### Axiom audit -/

#print axioms Q1Paper.PaperV.finrank_span_eq_finrank_map_mkQ_add
#print axioms Q1Paper.PaperV.rank_row_le
#print axioms Q1Paper.PaperV.exists_sigma_of_linearMap
#print axioms Q1Paper.PaperV.finrank_ker_coeffMap
#print axioms Q1Paper.PaperV.exists_surjective_ker
#print axioms Q1Paper.PaperV.exists_rank_row_eq
#print axioms Q1Paper.PaperV.forall_rank_row_lt_iff
