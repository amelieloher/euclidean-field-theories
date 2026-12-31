module

public import SigmaModel.Proofs.Exp.LogTuples.Proof
public import SigmaModel.Proofs.Exp.LogSmooth.Structural
public import SigmaModel.Proofs.Exp.LogJoin.Proof
public import SigmaModel.Statements.Exp.AssemblyWeights

/-! Absolute finite subsums, uniformly on the input disk (L1729–L1739, L7030). -/

public section

namespace SigmaModel.HolomorphicOutputAux

open Bg.Polymer LogSmooth
open scoped Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G]

/-- A common numerical bound for the finite log and cover subsums at any key. -/
structure LogDomain (S : Selections 𝕜 n G Λ) (T : Periods G) (u : ℝ) : Prop where
  smooth : ∀ sel o P E V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) →
    ∀ Y : Finset (Tuple (Finset Λ)), ∑ c ∈ Y, ‖S.smoothSummand T sel o P E c V‖ ≤ 1
  cover : ∀ P J V, ∀ Y : Finset (Finset (Selections.CorrKey G ⊕ Finset Λ)),
    ∑ c ∈ Y, ‖S.coverSummand T u P J c V‖ ≤ 1

/-- The tuple jet envelope bounds every finite absolute value subsum. -/
theorem tuple_subsum {S : Selections 𝕜 n G Λ} {T : Periods G} {u B : ℝ}
    {r M : ℕ} (hu : 0 < u) (W : G → Tuple (Finset Λ) → ℝ)
    (hn : ∀ o c, 0 ≤ W o c)
    (hj : ∀ sel o P E c, T.JetLe r u o E (S.smoothSummand T sel o P E c) (W o c))
    (hW : ∀ o (Y : Finset (Tuple (Finset Λ))),
      ∑ c ∈ Y, Real.exp (0 * T.load M (S.tupleSupp c)) * 2 ^ (c.1 + 1) * W o c ≤ B)
    (hB : B ≤ 1) :
    ∀ sel o P E V, (∀ e ∈ E, ‖T.diff V e‖ < 4 * u) →
      ∀ Y : Finset (Tuple (Finset Λ)), ∑ c ∈ Y, ‖S.smoothSummand T sel o P E c V‖ ≤ 1 := by
  intro sel o P E V hV Y
  refine le_trans (Finset.sum_le_sum fun c _ => ?_) ((hW o Y).trans hB)
  refine (jet_value (hj sel o P E c) hu V hV).trans (le_mul_of_one_le_left (hn o c) ?_)
  simp only [zero_mul, Real.exp_zero, one_mul]
  exact one_le_pow₀ (by norm_num)

private theorem cover_zero_empty {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ}
    (hS : S.IsLocal T u) {P : Finset G} (hP : ¬ P.Nonempty) (J : Finset (EdgeOf G))
    (V : Config G n) (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) :
    S.coverSummand T u P J D V = 0 := by
  unfold Selections.coverSummand
  apply ite_eq_right
  rintro ⟨hD, he, _⟩
  obtain ⟨⟨x, hx⟩⟩ := hD.1.nonempty
  have hnon : (S.joinSupp x).Nonempty := by
    cases x with
    | inl k =>
      obtain ⟨C, _, hdis⟩ := hD.2.2.2 k (Finset.mem_toLeft.mpr hx)
      obtain ⟨y, hy, _⟩ := Finset.not_disjoint_iff.mp hdis
      exact ⟨y, hy⟩
    | inr C =>
      obtain ⟨⟨l, hl⟩⟩ := (hD.2.2.1 C (Finset.mem_toRight.mpr hx)).1.nonempty
      obtain ⟨y, hy⟩ := hS.supp_nonempty l
      exact ⟨y, Finset.mem_biUnion.mpr ⟨l, hl, hy⟩⟩
  obtain ⟨y, hy⟩ := hnon
  exact hP ⟨y, he ▸ Finset.mem_biUnion.mpr ⟨x, hx, hy⟩⟩

/-- The cover site envelope bounds every finite absolute value subsum at a fixed key. -/
theorem cover_subsum {S : Selections 𝕜 n G Λ} {T : Periods G} {u B : ℝ} {M : ℕ}
    (hS : S.IsLocal T u) (W : Finset (Selections.CorrKey G ⊕ Finset Λ) → ℝ)
    (hn : ∀ D, 0 ≤ W D) (hv : ∀ P J D V, ‖S.coverSummand T u P J D V‖ ≤ W D)
    (hsite : SiteLe T M 0 (supportUnion S.joinSupp) (fun D => 2 ^ D.card * W D) B)
    (hB : B ≤ 1) :
    ∀ P J V, ∀ Y : Finset (Finset (Selections.CorrKey G ⊕ Finset Λ)),
      ∑ c ∈ Y, ‖S.coverSummand T u P J c V‖ ≤ 1 := by
  intro P J V Y
  by_cases hP : P.Nonempty
  · obtain ⟨y, hy⟩ := hP
    let Z := Y.filter fun D => supportUnion S.joinSupp D = P
    have hz : ∀ D ∈ Y, D ∉ Z → S.coverSummand T u P J D V = 0 := by
      intro D hD hn
      have hh : supportUnion S.joinSupp D ≠ P := fun he =>
        hn (Finset.mem_filter.mpr ⟨hD, he⟩)
      simp [Selections.coverSummand, hh]
    have hZ : Z ⊆ Y := Finset.filter_subset _ _
    have heq : (∑ D ∈ Z, ‖S.coverSummand T u P J D V‖) =
        ∑ D ∈ Y, ‖S.coverSummand T u P J D V‖ :=
      Finset.sum_subset hZ (fun D hD hnot => by simp [hz D hD hnot])
    rw [← heq]
    have hsum := hsite y Z fun D hD => (Finset.mem_filter.mp hD).2.symm ▸ hy
    refine le_trans (Finset.sum_le_sum fun D _ => ?_) (hsum.trans hB)
    simp only [zero_mul, Real.exp_zero, one_mul]
    exact (hv P J D V).trans (le_mul_of_one_le_left (hn D) (one_le_pow₀ (by norm_num)))
  · simp [cover_zero_empty hS hP J V]

end SigmaModel.HolomorphicOutputAux

