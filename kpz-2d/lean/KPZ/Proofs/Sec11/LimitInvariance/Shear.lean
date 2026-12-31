module

public import KPZ.Statements.Sec11.Limit
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Sec11.Kernels.Scale
import KPZ.Proofs.Sec11.LimitIndependence.KernelSlice

/-! The shear law at a fixed prelimit scale
(Section 11.1 and Step 4 of the proof of Theorem 11.1). -/

public noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace KPZ.LimitInvariance

/-- The compensating term in the shear of the landscape. -/
@[expose] def shearCorrection (st : OrderedTimes) (e x y : Plane) : ℝ :=
  -⟪e, y - x⟫_ℝ + (‖e‖ ^ 2 / 2) * (st.1.2 - st.1.1)

private theorem shear_cost (st : OrderedTimes) (e x y : Plane) :
    ‖(x - st.1.1 • e) - (y - st.1.2 • e)‖ ^ 2 / (2 * (st.1.2 - st.1.1)) =
      ‖x - y‖ ^ 2 / (2 * (st.1.2 - st.1.1)) + shearCorrection st e x y := by
  let d := st.1.2 - st.1.1
  have hd : 0 < d := sub_pos.2 st.2
  have hdiff : (y - st.1.2 • e) - (x - st.1.1 • e) = (y - x) - d • e := by
    rw [show d • e = st.1.2 • e - st.1.1 • e from sub_smul _ _ _]
    abel
  rw [norm_sub_rev (x - st.1.1 • e), hdiff, norm_sub_sq_real,
    real_inner_smul_right, real_inner_comm e (y - x), norm_smul, Real.norm_eq_abs,
    abs_of_pos hd, mul_pow, norm_sub_rev y x]
  change (‖x - y‖ ^ 2 - 2 * (d * ⟪e, y - x⟫_ℝ) + d ^ 2 * ‖e‖ ^ 2) / (2 * d) = _
  unfold shearCorrection
  change _ = ‖x - y‖ ^ 2 / (2 * d) + (-⟪e, y - x⟫_ℝ + (‖e‖ ^ 2 / 2) * d)
  field_simp [hd.ne']
  ring

/-- The compensated shear preserves every finite joint law of kernel evaluations. -/
theorem prelimitShear {Cw : ℝ} (B : KernelScale Cw) (η : Mollifier)
    (e : Plane) (k : ℕ) (st : Fin k → OrderedTimes) (x y : Fin k → Plane)
    (hT : 0 < B.T) (hst : ∀ i, 2 ≤ B.T * ((st i).1.2 - (st i).1.1)) :
    B.P.map (fun ω i => B.continuousSlice η (st i) ω
      (x i - (st i).1.1 • e, y i - (st i).1.2 • e) + shearCorrection (st i) e (x i) (y i)) =
    B.P.map (fun ω i => B.continuousSlice η (st i) ω (x i, y i)) := by
  let s (i : Fin k) := B.T * (st i).1.1
  let t (i : Fin k) := B.T * (st i).1.2
  let r := B.radius η
  let α : Plane := (r / B.T) • (-e)
  let d (i : Fin k) := B.T * ((st i).1.2 - (st i).1.1)
  let γ := velocity η B.d B.v B.Pp B.ξp
  let A := B.size η B.T
  let q (i : Fin k) := ‖x i - y i‖ ^ 2 / (2 * ((st i).1.2 - (st i).1.1))
  let read (v : Fin k → ℝ) (i : Fin k) :=
    (v i - γ * d i - Real.log (2 * Real.pi * d i)) / A - q i
  have hr : Measurable read :=
    measurable_pi_iff.2 fun i => ((((measurable_pi_apply i).sub_const _).sub_const
      _).div_const _).sub_const _
  have hg (i : Fin k) : s i + 2 ≤ t i := by
    have hi := hst i
    rw [mul_sub] at hi
    dsimp only [s, t]
    linarith only [hi]
  have hα (u : ℝ) (z : Plane) : r • z + (B.T * u) • α = r • (z - u • e) := by
    have hscale : B.T * u * (r / B.T) = r * u := by
      field_simp [hT.ne']
    simp only [α, smul_sub, smul_smul, hscale, smul_neg, ← sub_eq_add_neg]
  let X (ω : B.Ω) (i : Fin k) :=
    twoEndedHeight η B.d B.v B.ξ (s i) (t i)
      (r • (x i - (st i).1.1 • e)) (r • (y i - (st i).1.2 • e)) ω
  let Y (ω : B.Ω) (i : Fin k) :=
    twoEndedHeight η B.d B.v B.ξ (s i) (t i) (r • x i) (r • y i) ω
  have he : B.P.map X = B.P.map Y := by
    have h := (Foundations.twoEndedInvariance η B.d B.v B.side B.window.d_pos B.window.v_pos.le
      (KernelEstimates.cutoff_le_side B) B.Ω B.P B.ξ B.white.toIsWhiteNoise 0 α 0 k s t
      (fun i => r • x i) (fun i => r • y i) hg).1
    simpa only [add_zero, s, t, hα, X, Y] using h
  have hm (x' y' : Fin k → Plane) : Measurable (fun ω i =>
      twoEndedHeight η B.d B.v B.ξ (s i) (t i) (x' i) (y' i) ω) :=
    measurable_pi_iff.2 fun i =>
      (Foundations.twoEndedConvex η B.d B.v B.side B.window.d_pos B.window.v_pos.le
        (KernelEstimates.cutoff_le_side B) B.Ω B.P B.ξ B.white.toIsWhiteNoise
        _ _ (hg i)).2.1 _ _
  have hh := congrArg (Measure.map read) he
  rw [Measure.map_map hr (hm _ _), Measure.map_map hr (hm _ _)] at hh
  refine Eq.trans (Measure.map_congr (ae_of_all _ ?_)) (hh.trans (Measure.map_congr (ae_of_all _ ?_)))
  · intro ω
    funext i
    dsimp only
    rw [fixedTimes_continuousSlice_apply B (st i) (hst i)]
    have hf := KernelEstimates.gain_formula B η hT (st i).2
      (x i - (st i).1.1 • e) (y i - (st i).1.2 • e) ω
    rw [KernelScale.gain, shear_cost] at hf
    change _ = (X ω i - γ * d i - Real.log (2 * Real.pi * d i)) / A - q i
    change _ + (q i + shearCorrection (st i) e (x i) (y i)) =
      (X ω i - γ * d i - Real.log (2 * Real.pi * d i)) / A at hf
    rw [← hf]
    ring
  · intro ω
    funext i
    dsimp only
    rw [fixedTimes_continuousSlice_apply B (st i) (hst i)]
    have hf := KernelEstimates.gain_formula B η hT (st i).2 (x i) (y i) ω
    change _ + q i = (Y ω i - γ * d i - Real.log (2 * Real.pi * d i)) / A at hf
    change (Y ω i - γ * d i - Real.log (2 * Real.pi * d i)) / A - q i = _
    rw [← hf, add_sub_cancel_right]

end KPZ.LimitInvariance
