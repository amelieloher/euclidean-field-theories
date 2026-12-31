module

public import SigmaModel.Statements.Stiff.ClockSupply
import SigmaModel.Proofs.Stiff.GridStrip.Inputs
import SigmaModel.Proofs.Pred.Prediction.Closed.CutGridPrediction
import SigmaModel.Proofs.Pred.ReferenceForm.Fold

/-!
# Inputs of `ClockStrips`: the plane inverse, the reference kernel and the step assumptions

P2:L2887–2940. The inverse on the plane and its bounds on a reference grid come from
`CutGridPrediction` at the folded kernel, where the strip discrepancy vanishes; so no limit over
large grids is taken. The estimates of one level give `StepAssumptions`.
-/

public section

namespace SigmaModel.ClockStrips

open Compact SigmaModel.Pred SigmaModel.Stiff
open scoped Matrix

/-- The plane inverse of a free-like kernel on a reference grid, with the bounds read by
`GridStrip`. The constants precede the block side. -/
theorem reference_inverse {φ : ℝ → ℝ} (hφ : IsBump φ) {c B h : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hh : 0 < h) :
    ∃ a D : ℝ, 0 < a ∧ 0 < D ∧ ∃ L₀ : ℕ, ∀ g : Grid, g.Legal → L₀ ≤ g.L →
      ∀ κ : Lattice → ℝ, PlaneForm c B (h / 2) (convKer κ) →
      ∃ G : Lattice → Lattice → ℝ, g.IsLiftInverse φ (convKer κ) G ∧
        PlanePredictionBound g φ G a D ∧
        ∀ x y, |G x y| ≤ D * (g.L : ℝ) ^ 2 * Real.exp (-a * stepNorm (x - y) / g.L) := by
  obtain ⟨_, _, ai, Ci, rp, Dp, _, _, hai, hCi, hrp, hDp, H⟩ :=
    CutGridPrediction.proof φ hφ c B h hc hB hh
  obtain ⟨L₀, hL₀, H⟩ := H (h / 8) (h / 128) (h / 128) 1 1 1 (by positivity)
    (by linarith only [hh]) (by linarith only [hh]) (by positivity) (by linarith only [hh])
    one_pos zero_le_one one_pos
  obtain ⟨_, _, hfold⟩ := CutReferenceFold.proof (h / 2) (by positivity)
  refine ⟨min ai rp, max Ci Dp, lt_min hai hrp, lt_max_of_lt_left hCi, L₀,
    fun g hg hL κ hk => ?_⟩
  have hfine : 3 ≤ g.fine := by
    obtain ⟨h3, _, hf, _, _⟩ := hg
    have h10 : 10 ≤ g.L := hL₀.trans hL
    nlinarith only [h3, hf, h10]
  obtain ⟨ht, hs, _, _⟩ := hfold c B hc hB κ hk g.fine hfine
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, G, hG, _, hGb, hGp, _, _, _, _⟩ :=
    H g hg hL κ _ hk ht hs (GridStrip.stripBound_self zero_le_one zero_le_one _)
  rw [GridStrip.liftedK_self] at hG
  have hD : 0 ≤ max Ci Dp := (hCi.trans_le (le_max_left _ _)).le
  refine ⟨G, hG, fun x Y μ => (hGp x Y μ).trans ?_, fun x y => (hGb x y).trans ?_⟩
  · refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hD
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)
  · refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _)

/-- The folded reference kernel decays at the rate `2 csp` of the class of regular energies. -/
theorem fold_decay {B h csp C : ℝ} (hB : 0 < B) (hC : 0 < C) (hcsp : 4 * csp ≤ h) {R : ℕ}
    [NeZero R] {κ : Lattice → ℝ}
    (hf : ∀ x y : Site R R,
      |planeFold R (convKer κ) x y| ≤ C * B * Real.exp (-(h / 2) * siteDist x y)) {D : ℝ}
    (hD : C * B ≤ D) (x y : Site R R) :
    |planeFold R (convKer κ) x y| ≤ D * Real.exp (-2 * csp * siteDist x y) := by
  refine (hf x y).trans (mul_le_mul hD (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
    ((mul_pos hC hB).le.trans hD))
  exact mul_le_mul_of_nonneg_right (by linarith only [hcsp]) (Nat.cast_nonneg _)

/-- The estimates of one level are the assumptions of the step of `GridStrip`. -/
theorem stepAssumptions_of_level {d : ℕ} (r : ClockRules d) {g g' : Grid} (hp : r.Pair g g')
    {b : ℝ} {k : ℕ} {I : Incoming g (d + 1)} {I' : Incoming g' (d + 1)} {κ : Lattice → ℝ}
    (hl : r.Level k b I.U I.K I'.U I'.K κ) (hK : I.K.transpose = I.K)
    (hs : ∀ x, ∑ y, I.K x y = 0) :
    StepAssumptions g g' I I' r.F κ (r.κ₀ k) r.h r.CL b r.t.τ r.csp r.η r.α r.A r.E r.cK
      r.M r.M' r.p r.s₀ := by
  have hfine : g.fine ≤ g'.fine := by
    have := hp.room.1
    omega
  refine ⟨hp.legal.1, hp.legal.2, hp.block.2.trans hp.block.1.symm, hp.reference, hfine,
    hl.actual.1, hl.reference.1, hl.symmetry, hl.actual.2, hl.reference.2, hl.pair, hl.bound,
    hl.kernel, hK, hs, ?_⟩
  rw [hp.block.1]
  exact hl.strip

end SigmaModel.ClockStrips
