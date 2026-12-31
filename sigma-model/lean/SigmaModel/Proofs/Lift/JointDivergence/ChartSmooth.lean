module

public import SigmaModel.Proofs.Lift.InverseSource.ChartParameter
public import SigmaModel.Proofs.Lift.FlatScore.ChartData
public import SigmaModel.Proofs.Lift.UncutEquivariance.Action

/-!
# Smooth data in the common output chart
LiftJointDivergence, L3881, L4005 and L4052–L4056.
-/

public section

open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace
open Filter Set
namespace SigmaModel.LiftJointDivergenceProof

open Bg LiftFlatScore LiftInverseSource

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (e : Sph n)

/-- The common-frame clipped perturbation. -/
@[expose] def commonPerturbation (p : D.CommonCoords) : ℝ :=
  let V := D.chart.outputAt e p.1
  D.chart.perturbation V (D.chart.commonFrame e V *ᵥ p.2)

private theorem coherent_of_norm {p : D.CommonCoords}
    (hs : 0 < Real.log D.strength)
    (hgeom : |spinNoise D.strength| * n * radius D < 1)
    (hp : ‖p.1‖ ≤ radius D) :
    coherent D e p := by
  intro j
  have hR : 0 < radius D := pow_pos hs _
  have hu : ‖projection e (siteVector j p.1)‖ ≤ n * radius D :=
    (((projection e).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (projection_norm e))).trans
      (((siteVector j).le_opNorm _).trans
        (mul_le_mul (siteVector_norm j) hp (norm_nonneg _) (Nat.cast_nonneg _)))
  change |spinNoise D.strength * radius D| *
    ‖(radius D)⁻¹ • projection e (siteVector j p.1)‖ < 1
  rw [abs_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hR, abs_of_pos (inv_pos.mpr hR),
    mul_assoc, ← mul_assoc (radius D), mul_inv_cancel₀ hR.ne', one_mul]
  exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_lt
    (by rwa [← mul_assoc])

private theorem clipped_smooth_at {p : D.CommonCoords}
    (hs : 0 < Real.log D.strength)
    (hgeom : |spinNoise D.strength| * n * radius D < 1)
    (hp : ‖p.1‖ < radius D) (x : Fine D) :
    ContDiffAt ℝ (⊤ : ENat)
      (fun q => D.chart.clip (D.chart.outputAt e q.1)
        (D.chart.commonFrame e (D.chart.outputAt e q.1) *ᵥ q.2) x) p := by
  have hdom := outputDomain_of_norm D.chart e hp.le hgeom
  have hP := output_smooth_at D.chart e hdom (D.chart.parent x)
  have hv : ContDiffAt ℝ (⊤ : ENat)
      (fun q : D.CommonCoords => (D.chart.outputAt e q.1 (D.chart.parent x) : Amb n)) p :=
    hP.comp p contDiffAt_fst
  have hM : ((e : Amb n), (D.chart.outputAt e p.1 (D.chart.parent x) : Amb n)) ∈
      {q : Amb n × Amb n | -1 < inner ℝ q.1 q.2} :=
    lt_of_lt_of_le (by norm_num) (output_inner_nonneg D.chart e hdom _)
  have hO : IsOpen {q : Amb n × Amb n | -1 < inner ℝ q.1 q.2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hrot := ((ShortestRotationSmooth.proof n) _ hM).contDiffAt (hO.mem_nhds hM)
  have hrot' := hrot.comp p (contDiffAt_const.prodMk hv :
    ContDiffAt ℝ (⊤ : ENat) (fun q => ((e : Amb n),
      (D.chart.outputAt e q.1 (D.chart.parent x) : Amb n))) p)
  have hc : ContDiff ℝ (⊤ : ENat) (inputClip D e x) := by
    rw [contDiff_infty]
    intro r
    exact (contDiff_unitClip r).comp (inputRaw D e x).contDiff
  have hmodel := ((hrot'.clm_apply hc.contDiffAt).const_smul (radius D))
  refine hmodel.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds hp]
    with q hq
  have hq' := coherent_of_norm D e hs hgeom hq.le
  rw [modelTangent_eq D hs (hq' (D.chart.parent x)), modelTangent,
    ← modelParent_eq D hs (hq' (D.chart.parent x)).le]
  rfl

/-- Smooth readout on the common chart with the clipped input. -/
theorem commonRead_smooth_at {p : D.CommonCoords}
    (hs : 0 < Real.log D.strength) (hsmall : |scale D| * 2 < 1)
    (hgeom : |spinNoise D.strength| * n * radius D < 1)
    (hp : ‖p.1‖ < radius D) (x : Fine D) :
    ContDiffAt ℝ (⊤ : ENat) (fun q => ((D.commonRead e q).1 x : Amb n)) p := by
  let V := fun q : D.CommonCoords => (D.chart.outputAt e q.1 (D.chart.parent x) : Amb n)
  let u := fun q : D.CommonCoords => D.chart.clip (D.chart.outputAt e q.1)
    (D.chart.commonFrame e (D.chart.outputAt e q.1) *ᵥ q.2) x
  have hv : ContDiffAt ℝ (⊤ : ENat) V p :=
    (output_smooth_at D.chart e (outputDomain_of_norm D.chart e hp.le hgeom) _).comp p
      contDiffAt_fst
  have hu : ContDiffAt ℝ (⊤ : ENat) u p := clipped_smooth_at D e hs hgeom hp x
  have hn (q : D.CommonCoords) (hq : ‖q.1‖ < radius D) :
      |spinNoise D.strength| * ‖u q‖ < 1 := by
    have hq' := coherent_of_norm D e hs hgeom hq.le
    dsimp only [u]
    rw [modelTangent_eq D hs (hq' _), norm_smul, Real.norm_eq_abs,
      modelTangent_norm D hs (hq' _), ← mul_assoc, ← abs_mul, ← scale]
    exact (mul_le_mul_of_nonneg_left (norm_unitClip_le _) (abs_nonneg _)).trans_lt hsmall
  have hpos : 0 < 1 - spinNoise D.strength ^ 2 * ‖u p‖ ^ 2 := by
    have h := sq_lt_sq₀ (by positivity : 0 ≤ |spinNoise D.strength| * ‖u p‖)
      zero_le_one |>.mpr (hn p hp)
    rw [mul_pow, sq_abs, one_pow] at h
    linarith
  have hj := (((contDiffAt_const.sub (contDiffAt_const.mul (hu.norm_sq ℝ))).sqrt
    hpos.ne').smul hv).add (hu.const_smul (spinNoise D.strength))
  refine hj.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds hp]
    with q hq
  change (D.chart.read (D.chart.outputAt e q.1)
    (D.chart.commonFrame e (D.chart.outputAt e q.1) *ᵥ q.2) x : Amb n) = _
  rw [read_eq_graphPoint _ _ _ _ (hn q hq).le]
  rfl

private theorem parent_matrix_smooth_at {p : D.CommonCoords}
    (hgeom : |spinNoise D.strength| * n * radius D < 1)
    (hp : ‖p.1‖ < radius D) :
    ContDiffAt ℝ (⊤ : ENat) (fun q : D.CommonCoords =>
      D.chart.tangent (D.chart.outputAt e q.1)) p := by
  classical
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  by_cases hij : i.1 = j.1
  · simp only [LiftChart.tangent, Matrix.of_apply, ite_eq_left hij, spinProj]
    let V := fun q : D.CommonCoords => (D.chart.outputAt e q.1 (D.chart.parent i.1) : Amb n)
    have hv : ContDiffAt ℝ (⊤ : ENat) V p :=
      (output_smooth_at D.chart e (outputDomain_of_norm D.chart e hp.le hgeom) _).comp p
        contDiffAt_fst
    have hproj : ContDiffAt ℝ (⊤ : ENat)
        (fun y => (EuclideanSpace.single j.2 1 : Amb n) -
          inner ℝ (V y) (EuclideanSpace.single j.2 1) • V y) p :=
      contDiffAt_const.sub ((hv.inner ℝ
      (contDiffAt_const : ContDiffAt ℝ (⊤ : ENat)
        (fun _ : D.CommonCoords => (EuclideanSpace.single j.2 1 : Amb n)) p)).smul hv)
    let C := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
    let E := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i.2
    exact E.contDiff.contDiffAt.comp p (C.contDiff.contDiffAt.comp p hproj)
  · simpa only [LiftChart.tangent, Matrix.of_apply, ite_eq_right hij] using
      (contDiffAt_const : ContDiffAt ℝ (⊤ : ENat) (fun _ : D.CommonCoords => (0 : ℝ)) p)

/-- The scalar perturbation is smooth on the open common chart on which the
clipped input is a graph. -/
theorem commonPerturbation_smooth_at {p : D.CommonCoords}
    (hs : 0 < Real.log D.strength) (hsmall : |scale D| * 2 < 1)
    (hgeom : |spinNoise D.strength| * n * radius D < 1)
    (hp : ‖p.1‖ < radius D)
    (F : (Fine D → Amb n) × (Coarse D → Amb n) → ℝ)
    (hF : ContDiff ℝ (⊤ : ENat) F)
    (htrace : ∀ q V, F (ambientConfig q, ambientConfig V) =
      D.chart.action q + D.chart.cost q V) :
    ContDiffAt ℝ (⊤ : ENat) (commonPerturbation D e) p := by
  classical
  let V := fun q : D.CommonCoords => D.chart.outputAt e q.1
  let Q := fun q : D.CommonCoords => (D.commonRead e q).1
  let u := fun q : D.CommonCoords => D.chart.clip (V q)
    (D.chart.commonFrame e (V q) *ᵥ q.2)
  have hv : ContDiffAt ℝ (⊤ : ENat) (fun q => ambientConfig (V q)) p :=
    contDiffAt_pi.mpr fun j => (output_smooth_at D.chart e
      (outputDomain_of_norm D.chart e hp.le hgeom) j).comp p contDiffAt_fst
  have hq : ContDiffAt ℝ (⊤ : ENat) (fun q => ambientConfig (Q q)) p :=
    contDiffAt_pi.mpr fun x => commonRead_smooth_at D e hs hsmall hgeom hp x
  have hu : ContDiffAt ℝ (⊤ : ENat) u p :=
    contDiffAt_pi.mpr fun x => clipped_smooth_at D e hs hgeom hp x
  let T := fun q => D.chart.tangent (V q)
  have hT : ContDiffAt ℝ (⊤ : ENat) T p := parent_matrix_smooth_at D e hgeom hp
  have hTe (i j : D.InputCoord) : ContDiffAt ℝ (⊤ : ENat)
      (fun q => D.chart.tangent (V q) i j) p :=
    contDiffAt_pi.mp (contDiffAt_pi.mp hT i) j
  have hH : ContDiffAt ℝ (⊤ : ENat) (fun q => D.chart.precision (V q)) p := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    unfold LiftChart.precision
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply]
    exact (ContDiffAt.sum fun k _ => (ContDiffAt.sum fun l _ =>
      (hTe i l).mul contDiffAt_const).mul (hTe k j)).add (contDiffAt_const.sub (hTe i j))
  have hlin : ContDiffAt ℝ (⊤ : ENat) (fun q => D.chart.drift (V q)) p := by
    have hc : ContDiffAt ℝ (⊤ : ENat) (fun q (i : D.InputCoord) =>
      (V q (D.chart.parent i.1) : Amb n) i.2) p := by
      apply contDiffAt_pi.mpr
      intro i
      let C := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
      let E := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i.2
      exact E.contDiff.contDiffAt.comp p (C.contDiff.contDiffAt.comp p
        (contDiffAt_pi.mp hv (D.chart.parent i.1)))
    apply contDiffAt_pi.mpr
    intro i
    have hc' (j : D.InputCoord) := contDiffAt_pi.mp hc j
    change ContDiffAt ℝ (⊤ : ENat) (fun q => (spinNoise D.chart.strength)⁻¹ *
      (T q *ᵥ (Matrix.of (spinCovCoords n D.chart.kinetic) *ᵥ
        fun i => (V q (D.chart.parent i.1) : Amb n) i.2)) i) p
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have harea (x : Fine D) : ContDiffAt ℝ (⊤ : ENat)
      (fun q => Real.log (1 - spinNoise D.strength ^ 2 * ‖u q x‖ ^ 2) / 2) p := by
    have hn : |spinNoise D.strength| * ‖u p x‖ < 1 := by
      have hcoh := coherent_of_norm D e hs hgeom hp.le
      change |spinNoise D.strength| *
        ‖D.chart.clip (D.chart.outputAt e p.1)
          (D.chart.commonFrame e (D.chart.outputAt e p.1) *ᵥ p.2) x‖ < 1
      rw [modelTangent_eq D hs (hcoh _), norm_smul, Real.norm_eq_abs,
        modelTangent_norm D hs (hcoh _), ← mul_assoc, ← abs_mul, ← scale]
      exact (mul_le_mul_of_nonneg_left (norm_unitClip_le _) (abs_nonneg _)).trans_lt hsmall
    have hpos : 0 < 1 - spinNoise D.strength ^ 2 * ‖u p x‖ ^ 2 := by
      have h := (sq_lt_sq₀ (by positivity : 0 ≤ |spinNoise D.strength| * ‖u p x‖)
        zero_le_one).mpr hn
      rw [mul_pow, sq_abs, one_pow] at h
      linarith
    exact ((contDiffAt_const.sub (contDiffAt_const.mul
      ((contDiffAt_pi.mp hu x).norm_sq ℝ))).log hpos.ne').div_const _
  have hquad : ContDiffAt ℝ (⊤ : ENat)
      (fun q => spinChartQuadratic (D.chart.precision (V q)) (-D.chart.drift (V q))
        (fun i => u q i.1 i.2)) p := by
    have hc : ContDiffAt ℝ (⊤ : ENat) (fun q (i : D.InputCoord) => u q i.1 i.2) p := by
      apply contDiffAt_pi.mpr
      intro i
      let C := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
      let E := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i.2
      exact E.contDiff.contDiffAt.comp p (C.contDiff.contDiffAt.comp p
        (contDiffAt_pi.mp hu i.1))
    unfold spinChartQuadratic
    fun_prop
  have hj := ((hF.contDiffAt.comp p (hq.prodMk hv)).add
    (ContDiffAt.sum (s := Finset.univ) fun x _ => harea x)).sub hquad
  refine hj.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  change commonPerturbation D e q =
    F (ambientConfig (Q q), ambientConfig (V q)) + _ - _
  rw [htrace]
  rfl

end

end SigmaModel.LiftJointDivergenceProof
