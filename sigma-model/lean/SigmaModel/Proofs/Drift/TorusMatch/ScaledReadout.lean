module

public import SigmaModel.Proofs.Drift.TorusMatch.FrameOuter
import all SigmaModel.Proofs.Drift.TorusMatch.FrameOuter
import all SigmaModel.Proofs.Drift.FiniteJoint.Phase
public import SigmaModel.Proofs.Drift.FiniteJoint.Phase
import all SigmaModel.Proofs.Drift.TorusMatch.RotatedJets
import all SigmaModel.Proofs.Drift.TorusMatch.AnchorFrame
import SigmaModel.Proofs.Drift.Ward.Energy
import SigmaModel.Proofs.Drift.Finite.PartitionJets

/-!
# Identification of the relative Gram path with the scaled graph-chart
Gram used by the finite energy, L2234–L2243
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter DriftFiniteJoint DriftTorus DriftFinite
open scoped Topology

private theorem chartSpin_pad {d : ℕ} (v : Amb d) (g : ℝ) :
    chartSpin (commonPole d) (pad v) g = driftChart (g • v) := by
  have hnorm : ‖g • v‖^2 = g^2*‖v‖^2 := by rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  unfold chartSpin chartScalar driftChart
  rw [pad_norm_eq,hnorm]
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [commonPole,pad]
  · simp [commonPole,pad]

private theorem anchorField_inner {n : ℕ} {e v w z : Amb n} {g : ℝ}
    (he : inner ℝ e e = 1) (hv : inner ℝ e v = 0)
    (hw : inner ℝ e w = 0) (hz : inner ℝ e z = 0)
    (h : g^2*‖v‖^2 ≤ 1) :
    g^2*inner ℝ (anchorField e v w g) (anchorField e v z g) =
      inner ℝ (chartSpin e w g) (chartSpin e z g) -
        anchorCos v w g*anchorCos v z g := by
  have ha := anchor_reconstruction (e := e) (w := w) h
  have hb := anchor_reconstruction (e := e) (w := z) h
  rw [ha,hb,inner_add_left,inner_add_right,inner_add_right]
  have h₁ := anchorField_tangent he hv hw h
  have h₂ := anchorField_tangent he hv hz h
  have h₃ : inner ℝ (anchorField e v w g) (chartSpin e v g) = 0 :=
    (real_inner_comm _ _).trans h₁
  simp only [real_inner_smul_left,real_inner_smul_right,h₂,h₃,
    chartSpin_unit he hv h,mul_zero,zero_add,add_zero,mul_one]
  ring

/-- The scaled tangent Gram is read by the same rotated field as the
plane evaluation. The equality extends through alignment. -/
theorem scaled_readout_germ {Y : Type} [Fintype Y] {d : ℕ}
    (v : Y → Amb d) (o x y : Y) :
    (fun g : ℝ => inner ℝ (relativePath v o (g^2) x) (relativePath v o (g^2) y))
      =ᶠ[𝓝 0] fun g => scaledTangentGram o (g^2) (scaledGram v (g^2)) x y := by
  have hsmall (z : Y) : ∀ᶠ g : ℝ in 𝓝 0, g^2*‖v z‖^2 ≤ 1/4 :=
    ((show ContinuousAt (fun g : ℝ => g^2*‖v z‖^2) 0 by fun_prop
      ).eventually_lt_const (by norm_num)).mono fun _ h => h.le
  have he : inner ℝ (commonPole d) (commonPole d) = 1 := by
    rw [real_inner_self_eq_norm_sq,commonPole_norm]; norm_num
  have hpunct : (fun g : ℝ => inner ℝ (relativePath v o (g^2) x)
      (relativePath v o (g^2) y)) =ᶠ[𝓝[≠] 0]
      fun g => scaledTangentGram o (g^2) (scaledGram v (g^2)) x y := by
    filter_upwards [(hsmall o).filter_mono nhdsWithin_le_nhds,
      (hsmall x).filter_mono nhdsWithin_le_nhds,(hsmall y).filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin (s := {0}ᶜ) (a := (0:ℝ))] with g ho hx hy hg
    have hne : g ≠ 0 := by simpa using hg
    have h : g^2*‖pad (v o)‖^2 ≤ 1 := by rw [pad_norm_eq]; linarith
    have hxy := anchorField_inner he (pad_tangent_eq (v o)) (pad_tangent_eq (v x))
      (pad_tangent_eq (v y)) h
    rw [rotatedTangent_gram he (pad_tangent_eq _) (pad_tangent_eq _)
      (pad_tangent_eq _) h, pad_rotated,pad_rotated,pad_inner,rotatedTangent_sq,
      rotatedTangent_sq,chartSpin_pad,chartSpin_pad] at hxy
    have hox := chartSpin_inner g he (pad_tangent_eq (v o)) (pad_tangent_eq (v x))
    have hoy := chartSpin_inner g he (pad_tangent_eq (v o)) (pad_tangent_eq (v y))
    rw [chartSpin_pad,chartSpin_pad,scaledChord_chart _ _ g ho hx] at hox
    rw [chartSpin_pad,chartSpin_pad,scaledChord_chart _ _ g ho hy] at hoy
    rw [← hox,← hoy,scaledChord_chart _ _ g hx hy] at hxy
    apply (mul_left_cancel₀ (pow_ne_zero 2 hne))
    change _ = g^2*(scaledChord (v x) (v y) (g^2)-scaledChord (v o) (v x) (g^2)-
      scaledChord (v o) (v y) (g^2)-g^2*scaledChord (v o) (v x) (g^2)*
        scaledChord (v o) (v y) (g^2))
    change g^2*inner ℝ (rotatedTangentSq (v o) (v x) (g^2))
      (rotatedTangentSq (v o) (v y) (g^2)) = _
    rw [hxy]
    ring
  have hc₁ : ContinuousAt (fun g : ℝ => inner ℝ (relativePath v o (g^2) x)
      (relativePath v o (g^2) y)) 0 := by
    have h (z : Y) : ContinuousAt (fun g : ℝ => relativePath v o (g^2) z) 0 :=
      by
        have h0 : ContinuousAt (fun g : ℝ => g^2) 0 := by fun_prop
        have h1 := (rotatedTangentSq_smooth (v o) (v z) 0).continuousAt
        have h1' : ContinuousAt (rotatedTangentSq (v o) (v z)) ((0:ℝ)^2) := by simpa using h1
        exact ContinuousAt.comp (f := fun g : ℝ => g^2) h1' h0
    exact ContinuousAt.inner (h x) (h y)
  have hg (a b : Y) : Continuous (fun g : ℝ => scaledGram v (g^2) a b) :=
    (DriftFinite.scaledChord_smooth (k := 0)).continuous.comp
      (show Continuous (fun g : ℝ => ((v a,v b),g^2)) by fun_prop)
  have hc₂ : ContinuousAt (fun g : ℝ => scaledTangentGram o (g^2) (scaledGram v (g^2)) x y)
      0 := by unfold scaledTangentGram; fun_prop
  have h0 := tendsto_nhds_unique (hc₁.mono_left nhdsWithin_le_nhds)
    ((hc₂.mono_left nhdsWithin_le_nhds).congr' hpunct.symm)
  rw [eventuallyEq_nhdsWithin_iff] at hpunct
  filter_upwards [hpunct] with g hg
  by_cases h : g = 0
  · subst g
    exact h0
  · exact hg h

end SigmaModel.DriftTorusMatch


