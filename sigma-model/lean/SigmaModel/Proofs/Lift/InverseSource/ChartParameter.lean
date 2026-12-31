module

public import SigmaModel.Proofs.Lift.FlatScore.ParentGeometry
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Smooth
public import SigmaModel.Proofs.Lift.InverseSource.Frame
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Smooth common-frame linear data

L3881–L3890 and L4036–L4039. The output parameter is in the open
common graph chart, where the frame, precision and drift have ordinary jets.
-/

public section

open scoped Matrix RealInnerProductSpace Matrix.Norms.Elementwise Topology
open Filter Set

namespace SigmaModel.LiftInverseSource

open Bg LiftFlatScore

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

def outputDomain (D : LiftChart X Y n) (e : Sph n) :
    Set (LiftChart.Coord Y n → ℝ) :=
  {w | ∀ j, |spinNoise D.strength| * ‖projection e (siteVector j w)‖ < 1}

omit [Fintype X] in
theorem outputDomain_open (D : LiftChart X Y n) (e : Sph n) :
    IsOpen (outputDomain D e) := by
  have h : outputDomain D e =
      ⋂ j : Y, {w : LiftChart.Coord Y n → ℝ |
        |spinNoise D.strength| * ‖projection e (siteVector j w)‖ < 1} := by
    ext w
    simp [outputDomain]
  rw [h]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const

omit [Fintype X] in
theorem output_smooth_at (D : LiftChart X Y n) (e : Sph n)
    {w : LiftChart.Coord Y n → ℝ} (hw : w ∈ outputDomain D e) (j : Y) :
    ContDiffAt ℝ (⊤ : ENat) (fun y => (D.outputAt e y j : Amb n)) w := by
  let u := fun y : LiftChart.Coord Y n → ℝ => projection e (siteVector j y)
  let g := spinNoise D.strength
  have hu : ContDiff ℝ (⊤ : ENat) u := (projection e).contDiff.comp (siteVector j).contDiff
  have hpos : 0 < 1 - g ^ 2 * ‖u w‖ ^ 2 := by
    have h := hw j
    change |g| * ‖u w‖ < 1 at h
    have h' := (sq_lt_sq₀ (by positivity : 0 ≤ |g| * ‖u w‖) zero_le_one).mpr h
    rw [mul_pow, sq_abs, one_pow] at h'
    linarith
  have hf : ContDiffAt ℝ (⊤ : ENat) (fun y => graphPoint e g (u y)) w := by
    unfold graphPoint height
    exact (((contDiffAt_const.sub ((contDiffAt_const.mul
      ((contDiff_norm_sq ℝ).contDiffAt.comp w hu.contDiffAt)))).sqrt hpos.ne').smul
      contDiffAt_const).add (hu.contDiffAt.const_smul g)
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [(outputDomain_open D e).mem_nhds hw] with y hy
  have h := outputAt_eq D e (R := 1) one_ne_zero y j (by simpa using (hy j).le)
  simpa [u, g] using h

omit [Fintype X] in
theorem output_inner_nonneg (D : LiftChart X Y n) (e : Sph n)
    {w : LiftChart.Coord Y n → ℝ} (hw : w ∈ outputDomain D e) (j : Y) :
    0 ≤ inner ℝ (e : Amb n) (D.outputAt e w j : Amb n) := by
  have h := outputAt_eq D e (R := 1) one_ne_zero w j (by simpa using (hw j).le)
  rw [show (D.outputAt e w j : Amb n) =
      graphPoint e (spinNoise D.strength) (projection e (siteVector j w)) by simpa using h]
  rw [graphPoint_inner _ _ (inner_projection e _)]
  exact Real.sqrt_nonneg _

private theorem frame_smooth_at (D : LiftChart X Y n) (e : Sph n)
    {w : LiftChart.Coord Y n → ℝ} (hw : w ∈ outputDomain D e) :
    ContDiffAt ℝ (⊤ : ENat) (fun y => D.commonFrame e (D.outputAt e y)) w := by
  classical
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  by_cases hij : i.1 = j.1
  · simp only [LiftChart.commonFrame, Matrix.of_apply, ite_eq_left hij]
    have hp : ContDiffAt ℝ (⊤ : ENat)
        (fun y => ((e : Amb n), (D.outputAt e y (D.parent i.1) : Amb n))) w :=
      contDiffAt_const.prodMk (output_smooth_at D e hw _)
    have hS : IsOpen {p : Amb n × Amb n | -1 < inner ℝ p.1 p.2} :=
      isOpen_lt continuous_const (by fun_prop)
    have hM : ((e : Amb n), (D.outputAt e w (D.parent i.1) : Amb n)) ∈
        {p : Amb n × Amb n | -1 < inner ℝ p.1 p.2} := by
      exact lt_of_lt_of_le (by norm_num) (output_inner_nonneg D e hw _)
    have h := ((ShortestRotationSmooth.proof n) _ hM).contDiffAt (hS.mem_nhds hM)
    have hrot := h.comp w hp
    change ContDiffAt ℝ (⊤ : ENat)
      (fun y => shortestRotation e (D.outputAt e y (D.parent i.1))
        (EuclideanSpace.single j.2 1) i.2) w
    have heval := (ContinuousLinearMap.apply ℝ (Amb n)
      (EuclideanSpace.single j.2 1 : Amb n)).contDiff.contDiffAt.comp w hrot
    let C := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
    have hc := C.contDiff.contDiffAt.comp w heval
    let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i.2
    exact L.contDiff.contDiffAt.comp w hc
  · simpa only [LiftChart.commonFrame, Matrix.of_apply, ite_eq_right hij] using
      (contDiffAt_const : ContDiffAt ℝ (⊤ : ENat) (fun _ : LiftChart.Coord Y n → ℝ => (0 : ℝ)) w)

private theorem tangent_smooth_at (D : LiftChart X Y n) (e : Sph n)
    {w : LiftChart.Coord Y n → ℝ} (hw : w ∈ outputDomain D e) :
    ContDiffAt ℝ (⊤ : ENat) (fun y => D.tangent (D.outputAt e y)) w := by
  classical
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  by_cases hij : i.1 = j.1
  · simp only [LiftChart.tangent, Matrix.of_apply, ite_eq_left hij, spinProj]
    let V := fun y => (D.outputAt e y (D.parent i.1) : Amb n)
    have hV := output_smooth_at D e hw (D.parent i.1)
    have hinner : ContDiffAt ℝ (⊤ : ENat)
        (fun y => inner ℝ (V y) (EuclideanSpace.single j.2 1)) w :=
      hV.inner ℝ contDiffAt_const
    have hp : ContDiffAt ℝ (⊤ : ENat)
        (fun y => (EuclideanSpace.single j.2 1 : Amb n) -
          inner ℝ (V y) (EuclideanSpace.single j.2 1) • V y) w :=
      contDiffAt_const.sub (hinner.smul hV)
    let C := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
    let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i.2
    exact L.contDiff.contDiffAt.comp w (C.contDiff.contDiffAt.comp w hp)
  · simpa only [LiftChart.tangent, Matrix.of_apply, ite_eq_right hij] using
      (contDiffAt_const : ContDiffAt ℝ (⊤ : ENat) (fun _ : LiftChart.Coord Y n → ℝ => (0 : ℝ)) w)

private theorem mul_smooth_at {E I J K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [Fintype J] [Fintype K] {x : E}
    {A : E → Matrix I J ℝ} {B : E → Matrix J K ℝ}
    (hA : ContDiffAt ℝ (⊤ : ENat) A x) (hB : ContDiffAt ℝ (⊤ : ENat) B x) :
    ContDiffAt ℝ (⊤ : ENat) (fun y => A y * B y) x := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro k
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun j _ =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp hA i) j).mul
      (contDiffAt_pi.mp (contDiffAt_pi.mp hB j) k)

private theorem transpose_smooth_at {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [Fintype J] {x : E} {A : E → Matrix I J ℝ}
    (hA : ContDiffAt ℝ (⊤ : ENat) A x) :
    ContDiffAt ℝ (⊤ : ENat) (fun y => (A y)ᵀ) x := by
  exact contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun i =>
    contDiffAt_pi.mp (contDiffAt_pi.mp hA i) j

private theorem mulVec_smooth_at {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype I] [Fintype J] {x : E}
    {A : E → Matrix I J ℝ} {v : E → J → ℝ}
    (hA : ContDiffAt ℝ (⊤ : ENat) A x) (hv : ContDiffAt ℝ (⊤ : ENat) v x) :
    ContDiffAt ℝ (⊤ : ENat) (fun y => A y *ᵥ v y) x := by
  apply contDiffAt_pi.mpr
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiffAt.sum fun j _ =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp hA i) j).mul (contDiffAt_pi.mp hv j)

/-- Common-frame precision, obtained by conjugating the parent precision. -/
@[expose] def commonPrecision (D : LiftChart X Y n) (e : Sph n)
    (w : LiftChart.Coord Y n → ℝ) : Matrix (LiftChart.Coord X n) (LiftChart.Coord X n) ℝ :=
  let V := D.outputAt e w
  let R := D.commonFrame e V
  Rᵀ * D.precision V * R

/-- Drift in the common frame. -/
@[expose] def commonLinear (D : LiftChart X Y n) (e : Sph n)
    (w : LiftChart.Coord Y n → ℝ) : LiftChart.Coord X n → ℝ :=
  let V := D.outputAt e w
  (D.commonFrame e V)ᵀ *ᵥ D.drift V

theorem commonPrecision_smooth_at (D : LiftChart X Y n) (e : Sph n)
    {w : LiftChart.Coord Y n → ℝ} (hw : w ∈ outputDomain D e) :
    ContDiffAt ℝ (⊤ : ENat) (commonPrecision D e) w := by
  classical
  have hT := tangent_smooth_at D e hw
  have hR := frame_smooth_at D e hw
  have hP : ContDiffAt ℝ (⊤ : ENat) (fun y => D.precision (D.outputAt e y)) w := by
    unfold LiftChart.precision
    exact (mul_smooth_at (mul_smooth_at hT contDiffAt_const) hT).add
      (contDiffAt_const.sub hT)
  exact mul_smooth_at (mul_smooth_at (transpose_smooth_at hR) hP) hR

theorem commonLinear_smooth_at (D : LiftChart X Y n) (e : Sph n)
    {w : LiftChart.Coord Y n → ℝ} (hw : w ∈ outputDomain D e) :
    ContDiffAt ℝ (⊤ : ENat) (commonLinear D e) w := by
  have hT := tangent_smooth_at D e hw
  have hR := frame_smooth_at D e hw
  have hV : ContDiffAt ℝ (⊤ : ENat) (fun y (i : LiftChart.Coord X n) =>
      (D.outputAt e y (D.parent i.1) : Amb n) i.2) w := by
    apply contDiffAt_pi.mpr
    intro i
    let C := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
    let L : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i.2
    exact L.contDiff.contDiffAt.comp w
      (C.contDiff.contDiffAt.comp w (output_smooth_at D e hw _))
  have hd : ContDiffAt ℝ (⊤ : ENat) (fun y => D.drift (D.outputAt e y)) w := by
    unfold LiftChart.drift
    exact (mulVec_smooth_at hT (mulVec_smooth_at contDiffAt_const hV)).const_smul _
  exact mulVec_smooth_at (transpose_smooth_at hR) hd

omit [Fintype X] in
/-- A sufficient coordinate-box bound for the open output chart. -/
theorem outputDomain_of_norm (D : LiftChart X Y n) (e : Sph n)
    {w : LiftChart.Coord Y n → ℝ} {T : ℝ} (hw : ‖w‖ ≤ T)
    (hsmall : |spinNoise D.strength| * (n : ℝ) * T < 1) :
    w ∈ outputDomain D e := by
  intro j
  have h₁ : ‖projection e (siteVector j w)‖ ≤ ‖siteVector j w‖ :=
    ((projection e).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (projection_norm e))
  have h₂ : ‖siteVector j w‖ ≤ (n : ℝ) * T :=
    ((siteVector j).le_opNorm _).trans
      (mul_le_mul (siteVector_norm j) hw (norm_nonneg _) (Nat.cast_nonneg _))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h₁.trans h₂) (abs_nonneg _))
    (by rwa [← mul_assoc])

omit [Fintype X] in
theorem outputAt_zero (D : LiftChart X Y n) (e : Sph n) :
    D.outputAt e 0 = fun _ => e := by
  funext j
  apply Subtype.ext
  have h := outputAt_eq D e (R := 1) one_ne_zero 0 j (by simp [spinProj])
  simpa [graphPoint, height, spinProj] using h

omit [Fintype X] [Fintype Y] in
open Classical in
theorem commonFrame_constant (D : LiftChart X Y n) (e : Sph n) :
    D.commonFrame e (fun _ => e) = 1 := by
  have he : inner ℝ (e : Amb n) (e : Amb n) = 1 := by simp
  have h := (ShortestRotation.proof n e e (by rw [he]; norm_num)).2.2.2.1
  have hR : shortestRotation (e : Amb n) e = ContinuousLinearMap.id ℝ (Amb n) := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    simpa using h
  ext i j
  by_cases hij : i.1 = j.1
  · simp [LiftChart.commonFrame, hR, spinMatrix, Matrix.one_apply, Prod.ext_iff, hij]
  · simp [LiftChart.commonFrame, Prod.ext_iff, hij]

theorem commonPrecision_zero (D : LiftChart X Y n) (e : Sph n) :
    commonPrecision D e 0 = D.precision (fun _ => e) := by
  classical
  simp [commonPrecision, outputAt_zero, commonFrame_constant]

theorem commonPrecision_spectrum (D : LiftChart X Y n) (e : Sph n)
    {c C : ℝ} (hprec : ∀ V, MatrixInSpectralInterval c C (D.precision V))
    {w : LiftChart.Coord Y n → ℝ} (hw : w ∈ outputDomain D e) :
    MatrixInSpectralInterval c C (commonPrecision D e w) := by
  classical
  let V := D.outputAt e w
  let R := D.commonFrame e V
  have hR := commonFrame_orthogonal D e V
    (fun x => lt_of_lt_of_le (by norm_num) (output_inner_nonneg D e hw _))
  exact spectral_conjugate (D.precision V) R hR.1 (hprec V)

/-- Coordinatewise smooth clip, equal to the identity on a neighbourhood
of the radius-r box and with values in the radius-(r+2) box. -/
def parameterClip {I : Type*} (r : ℝ) (hr : 0 < r) (w : I → ℝ) : I → ℝ :=
  let χ : ContDiffBump (0 : ℝ) := ⟨r + 1, r + 2, by linarith, by linarith⟩
  fun i => χ (w i) * w i

theorem parameterClip_smooth {I : Type*} [Fintype I] (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ (⊤ : ENat) (parameterClip (I := I) r hr) := by
  apply contDiff_pi.mpr
  intro i
  let χ : ContDiffBump (0 : ℝ) := ⟨r + 1, r + 2, by linarith, by linarith⟩
  change ContDiff ℝ (⊤ : ENat) (fun w : I → ℝ => χ (w i) * w i)
  exact (χ.contDiff.comp (contDiff_apply ℝ ℝ i)).mul (contDiff_apply ℝ ℝ i)

theorem parameterClip_norm {I : Type*} [Fintype I] (r : ℝ) (hr : 0 < r)
    (w : I → ℝ) : ‖parameterClip r hr w‖ ≤ r + 2 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨r + 1, r + 2, by linarith, by linarith⟩
  apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
  intro i
  change ‖χ (w i) * w i‖ ≤ r + 2
  by_cases hi : ‖w i‖ ≤ r + 2
  · rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans hi
  · have hzero : χ (w i) = 0 := Function.notMem_support.mp (by
      rw [χ.support_eq]
      intro h
      apply hi
      exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using h))
    rw [hzero, zero_mul, norm_zero]
    linarith

theorem parameterClip_eq {I : Type*} [Fintype I] (r : ℝ) (hr : 0 < r)
    (w : I → ℝ) (hw : ‖w‖ ≤ r + 1) : parameterClip r hr w = w := by
  let χ : ContDiffBump (0 : ℝ) := ⟨r + 1, r + 2, by linarith, by linarith⟩
  funext i
  change χ (w i) * w i = w i
  rw [χ.one_of_mem_closedBall, one_mul]
  exact (by simpa only [Metric.mem_closedBall, dist_zero_right] using
    (norm_le_pi_norm w i).trans hw : w i ∈ Metric.closedBall 0 (r + 1))

theorem parameterClip_eventually_eq {I : Type*} [Fintype I] (r : ℝ) (hr : 0 < r)
    (w : I → ℝ) (hw : ‖w‖ ≤ r) :
    parameterClip r hr =ᶠ[𝓝 w] (fun x => x) := by
  filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds
    (show ‖w‖ < r + 1 by linarith)] with y hy
  exact parameterClip_eq r hr y hy.le

end

end SigmaModel.LiftInverseSource
