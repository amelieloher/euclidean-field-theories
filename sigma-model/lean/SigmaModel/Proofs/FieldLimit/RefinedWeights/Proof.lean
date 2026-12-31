module

public import SigmaModel.Statements.FieldLimit.Increments
public import SigmaModel.Proofs.Bg.Lattice.Cell.Poincare
public import SigmaModel.Proofs.FieldLimit.RefinedWeights.CellMass
public import SigmaModel.Proofs.FieldLimit.RefinedWeights.WeightedMoment

/-! Proof of `FieldRefinedWeights.Stmt`, the parent-average subtraction of L8120–L8125
and the resulting refinement estimate of L8127–L8129. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel

open Bg (Lattice cellMass gridCell)

namespace RefinedWeights

private theorem child_weights_vanish {f : E2 → ℝ} {A ℓ : ℝ} {L : ℕ}
    (hℓ : 0 < ℓ) (hL : 0 < L) (hf : ∀ x, A < ‖x‖ → f x = 0)
    (z : Lattice) (hz : ¬ ∃ x ∈ gridCell 0 ℓ z, ‖x‖ ≤ A) (i : Fin 2 → Fin L) :
    fieldWeight (ℓ / L) f (Bg.Cell.childIndex z i) = 0 := by
  unfold fieldWeight cellMass
  rw [setIntegral_congr_fun (Bg.Cell.measurableSet_gridCell _ _ _) (g := fun _ => 0)]
  · simp
  · intro x hx
    exact hf x (lt_of_not_ge fun hxA =>
      hz ⟨x, Bg.Cell.child_subset 0 hℓ hL z i hx, hxA⟩)

end RefinedWeights

open RefinedWeights

theorem FieldRefinedWeights.proof : FieldRefinedWeights.Stmt := by
  obtain ⟨C, hC, hP⟩ := Bg.CellPoincare.proof
  refine ⟨C, hC, ?_⟩
  classical
  intro n Ω _ μ p ℓ L hp hℓ hL f A V hf H D E hD hE hH hbar
  obtain ⟨_, hfi, _, hV, hfs, _, hvar⟩ := hf
  let hfin := gridCells_meeting_ball_finite 0 hℓ A
  let S := hfin.toFinset
  let w := fun (z : Lattice) (i : Fin 2 → Fin L) =>
    fieldWeight (ℓ / L) f (Bg.Cell.childIndex z i)
  let v := fieldWeight ℓ f
  let c := ((L : ℝ) ^ 2)⁻¹
  have hs (z : Lattice) (hz : z ∉ S) (i : Fin 2 → Fin L) : w z i = 0 := by
    apply child_weights_vanish hℓ hL hfs z _ i
    intro hz'
    exact hz (hfin.mem_toFinset.mpr hz')
  have he (q : Ω) : (∑' z : Lattice, ∑ i : Fin 2 → Fin L, w z i • H (z, i) q) =
      ∑ z ∈ S, ∑ i : Fin 2 → Fin L, w z i • H (z, i) q := by
    exact tsum_eq_sum (fun z hz => by simp [hs z hz])
  have hmoment := refined_array_moment (μ := μ) (ENNReal.one_le_ofReal.mpr hp)
    S w v c (fun z i => H (z, i)) (ENNReal.ofReal D) (ENNReal.ofReal E)
    (fun z _ i => (hH z i).2) (fun z _ => hbar z)
  have hparent : ENNReal.ofReal (∑ z ∈ S, |v z|) ≤ eLpNorm f 1 volume := by
    rw [eLpNorm_one_eq_lintegral_enorm hfi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm hfi]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [v, fieldWeight, Real.norm_eq_abs] using cellMass_finset_abs_le hfi 0 hℓ S)
  have hdev : (∑ z ∈ S, ∑ i, |w z i - v z * c|) ≤ C * ℓ * V := by
    have h := hP f hfi V hV hvar 0 ℓ L hℓ hL
    dsimp only at h
    have hsum := h.1.sum_le_tsum S (fun z _ => Finset.sum_nonneg fun i _ => abs_nonneg _)
    simp only [c, ← div_eq_mul_inv]
    exact hsum.trans (h.2.trans (min_le_right _ _))
  change eLpNorm (fun q => ∑' z : Lattice, ∑ i, w z i • H (z, i) q)
    (ENNReal.ofReal p) μ ≤ _
  simp_rw [he]
  refine hmoment.trans (add_le_add ?_ ?_)
  · rw [mul_comm (ENNReal.ofReal (∑ z ∈ S, |v z|))]
    exact mul_le_mul_right hparent _
  · rw [ENNReal.ofReal_mul (show 0 ≤ C * ℓ * V by positivity)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hdev) _

end SigmaModel
