module

public import SigmaModel.Proofs.Step.Contraction.Gather
public import SigmaModel.Statements.Step.Assembly

/-! Weighted budgets for finite source-key fibres, L1879–L1883. -/

@[expose] public section

namespace SigmaModel.Contraction

open Classical

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G'] {n : ℕ}
  {X : StepOn 𝕜 n G G'} {r : ℕ} {δ C : ℝ} {m : ℕ}

/-- The data of the singleton estimates at one step. -/
structure InputBudget (X : StepOn 𝕜 n G G') (r : ℕ) (δ C : ℝ) (m : ℕ) where
  lawful : X.g.IsLawful
  coarse : X.T.IsCoarse X.g X.T'
  hu : 0 < X.u
  hu' : 0 < X.u'
  regular : X.F.IsRegular X.T r X.M X.u 32 δ
  N : G → Finset G → Finset (EdgeOf G) → ℝ
  nonneg : ∀ x Q E, 0 ≤ N x Q E
  jet : ∀ x Q E, X.T.JetLe r X.u x E (X.F x Q E) (N x Q E)
  budget : ∀ x (S : Finset (Key G)),
    ∑ k ∈ S, Real.exp (32 * X.T.load X.M k.1) * N x k.1 k.2 ≤ δ
  singles : SinglesEq X
  long : ∀ (x : G) (k : Key G), ValidKey X.T x k →
    X.T'.SmoothLe r X.u' (X.T.blockOf X.g X.T' x) (X.T'.bondsIn (X.regionOf x k.1))
        (moveKey X x k) (C * (1 + X.T.load X.M k.1 : ℝ) ^ m * N x k.1 k.2)

namespace InputBudget

variable (I : InputBudget X r δ C m)

noncomputable def mass (x : G) (k : Key G) : ℝ :=
  Real.exp (32 * X.T.load X.M k.1) * I.N x k.1 k.2

theorem sum_mass (x : G) (S : Finset (Key G)) : ∑ k ∈ S, I.mass x k ≤ δ :=
  I.budget x S

theorem sum_N (x : G) (S : Finset (Key G)) : ∑ k ∈ S, I.N x k.1 k.2 ≤ δ :=
  (Finset.sum_le_sum fun k _ => le_mul_of_one_le_left (I.nonneg ..)
    (Real.one_le_exp (by positivity))).trans (I.sum_mass x S)

theorem term (x : G) (k : Key G) (hk : ValidKey X.T x k) :
    X.T.IsTermAt r X.u x k.1 k.2 (X.F x k.1 k.2) (I.N x k.1 k.2) :=
  key_term X I.regular I.jet hk

include I in
theorem parent_eq {Y : G'} {x : G} (hx : x ∈ X.sites {Y}) :
    X.T.blockOf X.g X.T' x = Y :=
  Finset.mem_singleton.mp ((Tools.step_mem_sites_iff X I.lawful I.coarse _ _).mp hx)

/-- The long-load estimate restricted to a larger test graph. -/
theorem long_key {Y : G'} {x : G} (hx : x ∈ X.sites {Y}) {k : Key G}
    (hk : ValidKey X.T x k) {P : Finset G'} (hP : X.regionOf x k.1 ⊆ P) :
    X.T'.SmoothLe r X.u' Y (X.T'.bondsIn P) (moveKey X x k)
      (C * (1 + X.T.load X.M k.1 : ℝ) ^ m * I.N x k.1 k.2) := by
  rw [← I.parent_eq hx]
  exact Tools.smoothLe_mono_set (I.long x k hk) (bonds_mono X.T' hP)

/-- Distinct output supports use disjoint source-key fibres. -/
theorem sum_fibre_mass (x : G) (S : Finset (Finset G')) :
    ∑ P ∈ S, ∑ k ∈ regionKeys X x P, I.mass x k ≤ δ := by
  rw [← Finset.sum_biUnion]
  · exact I.sum_mass x _
  · intro P hP Q hQ hne
    change Disjoint (regionKeys X x P) (regionKeys X x Q)
    rw [Finset.disjoint_left]
    intro k hk hl
    have h₁ := (regionKeys_mem X).mp hk
    have h₂ := (regionKeys_mem X).mp hl
    exact hne (h₁.2.2.2.symm.trans h₂.2.2.2)

include I in
theorem single_support (Y : G') (P : Finset G') (E : Finset (EdgeOf G'))
    (V : Config G' n) (h : ¬ (Y ∈ P ∧ X.T'.sites E ⊆ P)) :
    X.smoothSingles Y P E V = 0 := by
  by_cases hV : ∀ e ∈ E, ‖X.T'.diff V e‖ < 4 * X.u'
  · rw [singles_fibre X I.regular Y P E V hV (I.singles Y P E V hV)]
    split
    · rename_i he
      subst E
      have hs : X.T'.sites (X.T'.bondsIn P) ⊆ P := by
        intro y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
          exact (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
          exact (Finset.mem_filter.mp he).2
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.sum_eq_zero
      intro k hk
      exact (h ⟨I.parent_eq hx ▸ ((regionKeys_mem X).mp hk).2.2.2 ▸
        region_anchor X x k.1, hs⟩).elim
    · rfl
  · unfold StepOn.smoothSingles Selections.smoothPart
    rw [ite_eq_right hV]

end InputBudget

end SigmaModel.Contraction
