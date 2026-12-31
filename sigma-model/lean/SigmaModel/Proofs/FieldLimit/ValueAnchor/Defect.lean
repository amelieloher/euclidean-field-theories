module

public import SigmaModel.Proofs.FieldLimit.ValueAnchor.Transfer
public import SigmaModel.Proofs.Model.Literal.MeanSpinNonzero

/-! Individual direction length defects in L7954. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldValueAnchor

/-- The defect of a vector in the unit ball is at most twice its distance to a unit vector. -/
theorem length_defect {E : Type} [NormedAddCommGroup E] (v e : E)
    (hv : ‖v‖ ≤ 1) (he : ‖e‖ = 1) : ‖1 - ‖v‖ ^ 2‖ ≤ 2 * ‖v - e‖ := by
  rw [Real.norm_of_nonneg (by nlinarith [norm_nonneg v] : 0 ≤ 1 - ‖v‖ ^ 2)]
  have h := norm_sub_norm_le e v
  rw [he, norm_sub_rev] at h
  nlinarith [sq_nonneg (1 - ‖v‖)]

/-- A uniform mean-direction estimate on the comparison period bounds the
individual length defect on the target period. -/
theorem transfer_defect {n L R P k : ℕ} [NeZero L] [NeZero R] [NeZero P]
    {ρ : ℝ → ℝ} {c : ℝ} {S : ℕ → ℝ} {β p K D : ℝ}
    (hn : 3 ≤ n) (hP : L ^ k ≤ P) (hK : 0 ≤ K)
    (hs : Continuous (mobDirection (n := n) (L := L) ρ c S k))
    (hunit : ∀ q : Config (MobOffset (L ^ k)) n,
      ‖mobDirection (L := L) ρ c S k (ambient q)‖ ≤ 1)
    (hside : ∀ (a : Site 0 0) (F : Config (square a (L ^ k)) n → ℝ), Measurable F →
      eLpNorm (massRead (t := R) (w := R) Subtype.val F) (ENNReal.ofReal p)
        (torusLaw β R R n) ≤ ENNReal.ofReal K *
      eLpNorm (massRead (t := P) (w := P) Subtype.val F) (ENNReal.ofReal (4*p))
        (torusLaw β P P n))
    (hc : ∀ a : Site P P, eLpNorm (fun q =>
      mobDirection (L := L) ρ c S k (ambient (mobCellSpins a q)) -
        meanDir q (square a (L ^ k))) (ENNReal.ofReal (4*p)) (torusLaw β P P n) ≤
      ENNReal.ofReal D) (a : Site R R) :
    eLpNorm (fun q => 1 - ‖mobDirection (L := L) ρ c S k (ambient (mobCellSpins a q))‖ ^ 2)
      (ENNReal.ofReal p) (torusLaw β R R n) ≤ ENNReal.ofReal (K * (2*D)) := by
  let F (q : Config (MobOffset (L ^ k)) n) : ℝ :=
    1 - ‖mobDirection (L := L) ρ c S k (ambient q)‖ ^ 2
  have hF : Measurable F := by
    apply Continuous.measurable
    unfold F
    exact continuous_const.sub ((hs.comp (continuous_pi fun x =>
      continuous_subtype_val.comp (continuous_apply x))).norm.pow 2)
  have hbound (o : Site P P) :
      eLpNorm (fun q => F (mobCellSpins o q)) (ENNReal.ofReal (4*p))
        (torusLaw β P P n) ≤ ENNReal.ofReal (2*D) := by
    let y (q : Config (Site P P) n) :=
      mobDirection (L := L) ρ c S k (ambient (mobCellSpins o q))
    let e (q : Config (Site P P) n) := meanDir q (square o (L ^ k))
    have hne : (square o (L ^ k)).Nonempty := by
      rw [← Finset.card_pos, CostTuples.square_card _ hP]
      exact pow_pos (pow_pos (NeZero.pos L) _) _
    have hunit' : ∀ᵐ q ∂torusLaw β P P n, ‖e q‖ = 1 := by
      filter_upwards [MeanSpinNonzero.proof n (by omega) β P (square o (L ^ k)) hne] with q hq
      exact hq.2
    have hm : AEStronglyMeasurable (fun q => F (mobCellSpins o q)) (torusLaw β P P n) :=
      (hF.comp (MassLocalDirection.continuous_cell o).measurable).aestronglyMeasurable
    refine (eLpNorm_mono_ae (g := (2 : ℝ) • (y - e)) hm ?_).trans ?_
    · filter_upwards [hunit'] with q hq
      change ‖1 - ‖y q‖ ^ 2‖ ≤ ‖(2 : ℝ) • (y q - e q)‖
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      exact length_defect _ _ (hunit _) hq
    · rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      gcongr
      exact hc o
  have h := MassLocalDirection.cell_transfer hside F hF a
  rw [ENNReal.ofReal_mul hK]
  exact h.trans (mul_le_mul_right (hbound _) _)

end SigmaModel.FieldValueAnchor
