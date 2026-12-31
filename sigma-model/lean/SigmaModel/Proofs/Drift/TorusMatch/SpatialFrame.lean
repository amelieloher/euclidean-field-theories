module

public import SigmaModel.Proofs.Drift.TorusMatch.FrameOuter
public import SigmaModel.Proofs.Drift.TorusMatch.SpatialDerivative

/-!
# Combining the spatial error with the exact change of frame,
L2236–2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical FormalBoundsEstimates

variable {X Y A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype B] {d : ℕ}

/-- The moving-frame error through degree four is bounded by the spatial
value error at the same readout and its first derivative. -/
theorem frame_spatial_bound (p : Y → B) (I : FormalInput A B)
    (y o : B) {F G : Gram X Y}
    (hF : F.IsOuterLe 2) (h₂ : (I.second y).IsOuterLe 2)
    (hs : Summable (fun m => |MvPowerSeries.coeff m F|))
    {E : ℝ} (hE : ∀ v : B → Amb d, ‖v‖ ≤ 1 →
      |driftEvalFormalOuter F (v ∘ p)-driftEvalFormalOuter (I.second y) v| ≤ E ∧
      |driftEvalFormalOuter G (v ∘ p)-driftEvalFormalOuter (I.fourth y) v| ≤ E)
    (v : B → Amb d) (hv : ‖v‖ ≤ 1/4)
    (hf : driftEvalFormalOuter (I.second y) v =
        driftEvalFormalOuter (I.second y) (relativeField v o) ∧
      driftEvalFormalOuter (I.fourth y) v =
        fderiv ℝ (driftEvalFormalOuter (I.second y)) (relativeField v o)
          (relativeVelocity v o) +
        driftEvalFormalOuter (I.fourth y) (relativeField v o)) :
    let S := fun u : B → Amb d => driftEvalFormalOuter F (u ∘ p)
    let H := fun u : B → Amb d => driftEvalFormalOuter G (u ∘ p)
    |driftEvalFormalOuter (I.second y) v - S (relativeField v o)| ≤ E ∧
      |driftEvalFormalOuter (I.fourth y) v -
        (fderiv ℝ S (relativeField v o) (relativeVelocity v o) + H (relativeField v o))| ≤
          (1+derivativeConstant 4*12)*E := by
  let S := fun u : B → Amb d => driftEvalFormalOuter F (u ∘ p)
  let H := fun u : B → Amb d => driftEvalFormalOuter G (u ∘ p)
  let a := relativeField v o
  let b := relativeVelocity v o
  obtain ⟨ha,hb⟩ := relative_field_budget v o hv
  have ha' : ‖a‖ ≤ 1 := ha.trans (by norm_num)
  obtain ⟨hS,hH⟩ := hE a ha'
  have hder := projected_outer_error_derivative p hF h₂ hs (fun u hu => (hE u hu).1)
    a b ha hb
  have hfS : DifferentiableAt ℝ S a :=
    ((projected_outer_smooth (d := d) p hF hs).1.differentiable (by simp)) a
  have hf₂ : DifferentiableAt ℝ (driftEvalFormalOuter (I.second y)) a :=
    ((outer_eval_smooth (d := d) h₂).differentiable (by simp)) a
  change |fderiv ℝ (S-driftEvalFormalOuter (I.second y)) a b| ≤ _ at hder
  rw [fderiv_sub hfS hf₂,sub_apply] at hder
  norm_num at hder
  dsimp only
  rw [hf.1,hf.2]
  refine ⟨by simpa only [abs_sub_comm] using hS,?_⟩
  rw [show fderiv ℝ (driftEvalFormalOuter (I.second y)) a b +
      driftEvalFormalOuter (I.fourth y) a -
      (fderiv ℝ S a b+H a) =
      -((fderiv ℝ S a b-fderiv ℝ (driftEvalFormalOuter (I.second y)) a b) +
        (H a-driftEvalFormalOuter (I.fourth y) a)) by ring,abs_neg]
  exact (abs_add_le _ _).trans (by linarith only [hder,hH])

end SigmaModel.DriftTorusMatch
