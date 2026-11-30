import Q1Paper.PaperV.Models.ExpandedAllRowsFree.Fibre.Fibre

/-!
Q1Paper/PaperV/Models/PrescribedRows/FixedRowFibre.lean

§V-E, Theorem 28 (**the fixed-row fibre**).

Paper statement (verbatim):

  *Assume `G₀ ∈ T^{r₀}` and `H₀ Z'' + G₀ ∈ U^{r₀}`. Then the admissible `H_A` for the fixed
  `L₀` are `H Z'' + G` with `G` having first `r₀` rows equal to `G₀` and remaining rows
  `G_i ∈ T ∩ (U - H_i Z'')`. The fibre is a product of `r` cosets of `T ∩ U`, of dimension
  `r a = (q - r₀) a`; otherwise it is empty. Under the two hypotheses it is nonempty if and
  only if `U Z'' ⊆ U + T`.*

Rows are split into a prescribed prefix `Fin r0` and `r` free rows, and a point of the fixed-row
fibre is a **pair** `(G₀, G)` — the prescribed block and the free block — rather than a function on
`Fin (r0 + r)`, so that no index arithmetic enters the statements.  The prescribed block is forced
to equal the given `g₀`; the two hypotheses of the paper (attainability and `(5a)` on the prescribed
rows) are carried in the definition, because the paper's fibre is only nonempty when they hold.

Contents.
* `fixedRowFibre` — the set of admissible pairs.
* `mem_fixedRowFibre` — its membership rule.
* `fixedRowFibre_nonempty_iff` — nonemptiness is the two prescribed-row conditions plus the free
  rows' nonemptiness.
* `fixedRowFibre_nonempty_iff_sup` — with the prescribed rows admissible, nonemptiness is exactly
  `∀ i, b i ∈ U ⊔ T`, the paper's `U Z'' ⊆ U + T` read row by row.
* `fixedRowFibre_eq_coset` — the free block is a product of `r` cosets of `T ⊓ U`.

The dimension step `r · dim(T ⊓ U)` is `FixedRowFibreDim.lean`.
-/

namespace Q1Paper.PaperV

open Submodule

variable {K : Type*} [Field K]
variable {E : Type*} [AddCommGroup E] [Module K E]

/-- **The fixed-row fibre.**  A pair `(G₀, G)` is admissible when the prescribed block is the given
`g₀`, the prescribed rows satisfy the paper's two hypotheses, and each free row lies in the per-row
fibre `{x ∈ T | x + b i ∈ U}`. -/
def fixedRowFibre {r0 r : ℕ} (T U : Submodule K E) (b0 : Fin r0 → E) (b : Fin r → E)
    (g0 : Fin r0 → E) : Set ((Fin r0 → E) × (Fin r → E)) :=
  {G | G.1 = g0 ∧ (∀ i, G.1 i ∈ T ∧ b0 i + G.1 i ∈ U) ∧ ∀ i, G.2 i ∈ fibre T U (b i)}

@[simp]
theorem mem_fixedRowFibre {r0 r : ℕ} {T U : Submodule K E} {b0 : Fin r0 → E} {b : Fin r → E}
    {g0 : Fin r0 → E} {G : (Fin r0 → E) × (Fin r → E)} :
    G ∈ fixedRowFibre T U b0 b g0 ↔
      G.1 = g0 ∧ (∀ i, G.1 i ∈ T ∧ b0 i + G.1 i ∈ U) ∧ ∀ i, G.2 i ∈ fibre T U (b i) :=
  Iff.rfl

/-- **Theorem 28 (nonemptiness).**  The fixed-row fibre is nonempty exactly when the prescribed rows
are attainable and satisfy `(5a)`, and every free row's translate lies in `U + T`. -/
theorem fixedRowFibre_nonempty_iff {r0 r : ℕ} (T U : Submodule K E) (b0 : Fin r0 → E)
    (b : Fin r → E) (g0 : Fin r0 → E) :
    (fixedRowFibre T U b0 b g0).Nonempty ↔
      ((∀ i, g0 i ∈ T) ∧ (∀ i, b0 i + g0 i ∈ U)) ∧ ∀ i, b i ∈ U ⊔ T := by
  constructor
  · rintro ⟨G, h1, h2, h3⟩
    refine ⟨⟨?_, ?_⟩, fun i => (fibre_nonempty_iff T U (b i)).mp ⟨G.2 i, h3 i⟩⟩
    · intro i
      rw [← h1]
      exact (h2 i).1
    · intro i
      rw [← h1]
      exact (h2 i).2
  · rintro ⟨⟨hT0, hU0⟩, hfree⟩
    choose gf hgf using fun i => (fibre_nonempty_iff T U (b i)).mpr (hfree i)
    exact ⟨(g0, gf), rfl, fun i => ⟨hT0 i, hU0 i⟩, hgf⟩

/-- **Theorem 28 (the paper's `U Z'' ⊆ U + T`).**  Once the prescribed rows are admissible, the
fixed-row fibre is nonempty exactly when every free row's translate lies in `U + T`. -/
theorem fixedRowFibre_nonempty_iff_sup {r0 r : ℕ} (T U : Submodule K E) (b0 : Fin r0 → E)
    (b : Fin r → E) (g0 : Fin r0 → E) (hT0 : ∀ i, g0 i ∈ T)
    (hU0 : ∀ i, b0 i + g0 i ∈ U) :
    (fixedRowFibre T U b0 b g0).Nonempty ↔ ∀ i, b i ∈ U ⊔ T := by
  rw [fixedRowFibre_nonempty_iff]
  exact ⟨fun h => h.2, fun h => ⟨⟨hT0, hU0⟩, h⟩⟩

/-- **Theorem 28 (product of `r` cosets).**  If the fibre is nonempty, then there is a point `gf` of
the free block such that a pair lies in the fibre exactly when its prescribed block is `g₀` and its
free block differs from `gf` by a tuple from `(T ⊓ U)^r`. -/
theorem fixedRowFibre_eq_coset {r0 r : ℕ} (T U : Submodule K E) (b0 : Fin r0 → E)
    (b : Fin r → E) (g0 : Fin r0 → E) (hT0 : ∀ i, g0 i ∈ T)
    (hU0 : ∀ i, b0 i + g0 i ∈ U) (hfree : ∀ i, b i ∈ U ⊔ T) :
    ∃ gf : Fin r → E, (∀ i, gf i ∈ fibre T U (b i)) ∧
      ∀ G : (Fin r0 → E) × (Fin r → E),
        G ∈ fixedRowFibre T U b0 b g0 ↔
          G.1 = g0 ∧ (∀ i, G.1 i ∈ T ∧ b0 i + G.1 i ∈ U) ∧
            ∀ i, G.2 i - gf i ∈ T ⊓ U := by
  choose gf hgf using fun i => (fibre_nonempty_iff T U (b i)).mpr (hfree i)
  refine ⟨gf, hgf, fun G => ?_⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    have h := fibre_eq_coset T U (b i) (hgf i)
    have hi : G.2 i ∈ {x : E | ∃ z ∈ T ⊓ U, x = gf i + z} := by
      rw [← h]
      exact h3 i
    obtain ⟨z, hz, hxz⟩ := hi
    have hsub : gf i + z - gf i = z := by abel
    rw [hxz, hsub]
    exact hz
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun i => ?_⟩
    have h := fibre_eq_coset T U (b i) (hgf i)
    rw [h]
    exact ⟨G.2 i - gf i, h3 i, by abel⟩

end Q1Paper.PaperV
