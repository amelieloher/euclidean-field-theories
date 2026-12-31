module

public import SigmaModel.Proofs.Pin.TensorResidual.TensorPushforward
public import SigmaModel.Proofs.Pin.TensorResidual.Score

/-! The factor of spin noise in the physical tensor residual at L4491–L4493.
A componentwise coordinate residual is passed through one chart differential. -/

public section

open scoped Matrix RealInnerProductSpace
open ContinuousLinearMap Matrix
namespace SigmaModel.PinTensorResidual

open Bg LiftPushforward
open LiftFlatScore (siteVector siteVector_norm)
noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] {n : ℕ}
variable (D : LiftChart X Y n) (V : Config Y n)

private abbrev Q := fun z => ambientConfig (D.read V z)

omit [Fintype Y] [DecidableEq X] in
private theorem site_deriv (S : ChartScale D) (z v : Coords X n) (x : X) :
    fderiv ℝ (fun y => (D.read V y x : Amb n)) z v = fderiv ℝ (Q D V) z v x := by
  let P := (ContinuousLinearMap.proj x : (X → Amb n) →L[ℝ] Amb n)
  have h := P.hasFDerivAt.comp z ((read_smooth D V S).differentiable (by simp) z).hasFDerivAt
  exact congrArg (fun F : Coords X n →L[ℝ] Amb n => F v) h.fderiv

omit [Fintype X] [Fintype Y] [DecidableEq X] in
private theorem open_norm_small (S : ChartScale D) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60) (x : X) :
    |noise D| * ‖spinChartProject (pole D V x) z x‖ < 1 / 4 := by
  rw [abs_of_pos S.noise_pos]
  exact (mul_le_mul_of_nonneg_left (hz x).le S.noise_pos.le).trans_lt
    (by linarith [S.small])

omit [Fintype X] [Fintype Y] [DecidableEq X] in
private theorem height_lower (S : ChartScale D) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60) (x : X) :
    1 / 2 ≤ inner ℝ (pole D V x : Amb n) (D.read V z x : Amb n) := by
  rw [read_open_eq D V S z (fun x => (hz x).le), openRead_height, LiftFlatScore.height]
  have h := open_norm_small D V S z hz x
  rw [abs_of_pos S.noise_pos] at h
  have hpos : 0 ≤ 1 - (noise D * ‖spinChartProject (pole D V x) z x‖) ^ 2 := by
    nlinarith [mul_nonneg S.noise_pos.le (norm_nonneg (spinChartProject (pole D V x) z x))]
  change 1 / 2 ≤ Real.sqrt (1 - noise D ^ 2 *
    ‖spinChartProject (pole D V x) z x‖ ^ 2)
  rw [← mul_pow]
  apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hpos]
  have hmul := (sq_lt_sq₀ (mul_nonneg S.noise_pos.le (norm_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr h
  nlinarith

omit [Fintype Y] [DecidableEq X] in
/-- The differential of the clipped graph inverts the scaled tangent
projection on physical tangent velocities within the plateau. -/
theorem read_inverse_tangent (S : ChartScale D) (z : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60)
    (u : X → Amb n) (hu : ∀ x, inner ℝ (D.read V z x : Amb n) (u x) = 0) :
    fderiv ℝ (fun y => ambientConfig (D.read V y)) z (coordMap D V u) = u := by
  funext x
  rw [← site_deriv D V S, read_fderiv_eq_open D V S z hz,
    (openRead_deriv D V z x ((open_norm_small D V S z hz x).trans (by norm_num))).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, coordMap_site]
  have hproj : SpinOutput.project (pole D V x)
      ((noise D)⁻¹ • ambientProj (pole D V x) (u x)) =
      (noise D)⁻¹ • SpinOutput.project (pole D V x) (u x) := by
    apply Subtype.ext
    rw [map_smul]
    change (noise D)⁻¹ • ambientProj (pole D V x) (ambientProj (pole D V x) (u x)) =
      (noise D)⁻¹ • ambientProj (pole D V x) (u x)
    rw [ambientProj_idem]
  rw [hproj]
  apply Tools.graphDifferential_rightInverse (pole D V x) S.noise_pos.ne'
    (spinChartProject (pole D V x) z x)
    ((open_norm_small D V S z hz x).trans (by norm_num))
  rw [← openRead_graph, ← read_open_eq D V S z (fun x => (hz x).le)]
  exact hu x

omit [Fintype Y] [DecidableEq X] in
/-- A single read differential costs one noise factor, with a constant depending
only on ambient dimension. -/
theorem read_deriv_bound (S : ChartScale D) (z v : Coords X n)
    (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60) (x : X) :
    ‖fderiv ℝ (fun y => ambientConfig (D.read V y)) z v x‖ ≤
      3 * n * noise D * ‖v‖ := by
  rw [← read_deriv_projected D V S z v, ← site_deriv D V S,
    read_fderiv_eq_open D V S z hz,
    graph_deriv_horizontal D V z _ (D.read V z) x
      (read_open_eq D V S z (fun x => (hz x).le) x)
      ((open_norm_small D V S z hz x).trans (by norm_num))
      (by rw [projection_site]; exact ambientProj_inner _ _)]
  rw [projection_site, norm_smul, Real.norm_of_nonneg S.noise_pos.le, horizontal_apply]
  let e := pole D V x
  let q := D.read V z x
  let w := ambientProj e (siteVector x v)
  have hh : 1 / 2 ≤ inner ℝ (e : Amb n) (q : Amb n) := height_lower D V S z hz x
  have hh' : 0 < inner ℝ (e : Amb n) (q : Amb n) := by linarith
  have hw : ‖w‖ ≤ n * ‖v‖ :=
    (SpinOutput.project_norm_le e (siteVector x v)).trans
      (((siteVector x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (siteVector_norm x) (norm_nonneg _)))
  have hinner : |inner ℝ (q : Amb n) w| ≤ ‖w‖ := by
    simpa using abs_real_inner_le_norm (q : Amb n) w
  have hratio : |inner ℝ (q : Amb n) w / inner ℝ (e : Amb n) (q : Amb n)| ≤
      2 * ‖w‖ := by
    rw [abs_div, abs_of_pos hh', div_le_iff₀ hh']
    nlinarith [mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hh)]
  have hg : 0 ≤ noise D := S.noise_pos.le
  calc
    noise D * ‖w - (inner ℝ (q : Amb n) w / inner ℝ (e : Amb n) (q : Amb n)) •
        (e : Amb n)‖ ≤ noise D * (‖w‖ + |inner ℝ (q : Amb n) w /
          inner ℝ (e : Amb n) (q : Amb n)|) := by
      apply mul_le_mul_of_nonneg_left _ S.noise_pos.le
      simpa [norm_smul, Real.norm_eq_abs, abs_div] using norm_sub_le w
        ((inner ℝ (q : Amb n) w / inner ℝ (e : Amb n) (q : Amb n)) • (e : Amb n))
    _ ≤ noise D * (‖w‖ + 2 * ‖w‖) := by gcongr
    _ ≤ noise D * (n * ‖v‖ + 2 * (n * ‖v‖)) := by gcongr
    _ = _ := by ring

private theorem tensor_divergence_vector (S : ChartScale D)
    (C : Coords X n → Matrix (X × Fin n) (X × Fin n) ℝ)
    (hC : ∀ i j, ContDiff ℝ (⊤ : ENat) (fun z => C z i j))
    (hCp : ∀ z, C (D.tangent V *ᵥ z) = C z)
    (hskew : ∀ z i j, C z i j = -C z j i)
    (z : Coords X n) (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60)
    (hTz : D.tangent V *ᵥ z = z)
    (hH : (D.precision V)ᵀ = D.precision V)
    (hW : DifferentiableAt ℝ (D.perturbation V) z)
    (U : (X → Amb n) → ℝ) (hU : Differentiable ℝ U)
    (htrace : ∀ q, U (ambientConfig q) = D.action q + D.cost q V) :
    let q := D.read V z
    let score := fun y i => (D.precision V *ᵥ y) i + D.drift V i +
      coordDeriv i (D.perturbation V) y
    (fun x => liftGenerator (pinDiv (fun r => D.action r + D.cost r V)
      (pushTensor D V C) q) x (q x)) =
      fderiv ℝ (Q D V) z (coordDivTwo score (fun y i j => C y i j) z) := by
  intro q score
  let v := coordDivTwo score (fun y i j => C y i j) z
  funext x
  ext j
  let test := (EuclideanSpace.proj j).comp
    (ContinuousLinearMap.proj x : (X → Amb n) →L[ℝ] Amb n)
  change test (fun x => liftGenerator (pinDiv (fun r => D.action r + D.cost r V)
    (pushTensor D V C) q) x (q x)) = test (fderiv ℝ (Q D V) z v)
  have h := tensor_divergence D V S C hC hCp hskew z hz hTz hH hW U hU htrace
    test (score_projected D V z hTz hW)
  rw [h]
  change ∑ i, v i * coordDeriv i (fun y => test (Q D V y)) z =
    test (fderiv ℝ (Q D V) z v)
  have he : v = ∑ i, v i • (Pi.single i 1 : Coords X n) := by
    ext i
    simp [Pi.single_apply]
  conv_rhs => rw [he]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hd := test.hasFDerivAt.comp z
    ((read_smooth D V S).differentiable (by simp) z).hasFDerivAt
  have hi := congrArg (fun L : Coords X n →L[ℝ] ℝ => L (Pi.single i 1)) hd.fderiv
  exact congrArg (fun r : ℝ => v i * r) hi

/-- A bound on the coordinate residual implies a physical bound with a single
factor of noise. The estimate applies to any smooth alternating input tensor
that ignores the normal coordinate directions. -/
theorem physical_residual_bound (S : ChartScale D)
    (C : Coords X n → Matrix (X × Fin n) (X × Fin n) ℝ)
    (hC : ∀ i j, ContDiff ℝ (⊤ : ENat) (fun z => C z i j))
    (hCp : ∀ z, C (D.tangent V *ᵥ z) = C z)
    (hskew : ∀ z i j, C z i j = -C z j i)
    (z : Coords X n) (hz : ∀ x, ‖spinChartProject (pole D V x) z x‖ < scale D ^ 60)
    (hTz : D.tangent V *ᵥ z = z)
    (hH : (D.precision V)ᵀ = D.precision V)
    (hW : DifferentiableAt ℝ (D.perturbation V) z)
    (U : (X → Amb n) → ℝ) (hU : Differentiable ℝ U)
    (htrace : ∀ q, U (ambientConfig q) = D.action q + D.cost q V)
    (F : LiftLabel X n → ℝ) (ε : ℝ) (hε : 0 ≤ ε) :
    let q := D.read V z
    let score := fun y i => (D.precision V *ᵥ y) i + D.drift V i +
      coordDeriv i (D.perturbation V) y
    let r := coordMap D V (fun x => liftGenerator F x (q x)) -
      coordDivTwo score (fun y i j => C y i j) z
    (∀ i, |r i| ≤ ε) →
    ∀ x, ‖liftGenerator (F - pinDiv (fun r => D.action r + D.cost r V)
      (pushTensor D V C) q) x (q x)‖ ≤ 3 * n * noise D * ε := by
  intro q score r hr x
  let u := fun x => liftGenerator F x (q x)
  have hu (x : X) : inner ℝ (q x : Amb n) (u x) = 0 := by
    have hs := LiftUncut.generator_skew F x (q x) (q x)
    rw [real_inner_comm] at hs
    linarith
  have hF := read_inverse_tangent D V S z hz u hu
  have hC' := tensor_divergence_vector D V S C hC hCp hskew z hz hTz hH hW U hU htrace
  have h : liftGenerator (F - pinDiv (fun r => D.action r + D.cost r V)
      (pushTensor D V C) q) x (q x) = fderiv ℝ (Q D V) z r x := by
    have hsub (A B : LiftLabel X n → ℝ) :
        liftGenerator (A-B) x = liftGenerator A x - liftGenerator B x := by
      ext v : 1
      simp only [liftGenerator, Pi.sub_apply, _root_.sum_apply, _root_.smul_apply,
        _root_.sub_apply, _root_.sub_smul, Finset.sum_sub_distrib]
    rw [hsub, _root_.sub_apply]
    change u x - (fun x => liftGenerator (pinDiv (fun r => D.action r + D.cost r V)
      (pushTensor D V C) q) x (q x)) x = _
    rw [hC', ← hF]
    simp only [r, map_sub, Pi.sub_apply]
    congr 3
  have hr' : ‖r‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε).mpr fun i => by
    simpa [Real.norm_eq_abs] using hr i
  rw [h]
  exact (read_deriv_bound D V S z r hz x).trans
    (mul_le_mul_of_nonneg_left hr' (by positivity [S.noise_pos]))

/-- The geometric part of PinTensorResidual for the explicit finite inverse.
Only the quantitative coordinate inverse estimate is needed in addition to
the smooth chart data. -/
theorem pin_inverse_residual_bound {n L : ℕ} [NeZero L]
    (D : LiftStepData n L) (V : Config ((liftAux L D.strength).Grp 1) n)
    (S : PinSource ((liftAux L D.strength).Grp 1) n) (J : ℕ)
    (scaleReady : ChartScale D.chart)
    (z : D.InputCoord → ℝ)
    (hz : ∀ x, ‖spinChartProject (pole D.chart V x) z x‖ < scale D.chart ^ 60)
    (hTz : D.chart.tangent V *ᵥ z = z)
    (hH : (D.chart.precision V)ᵀ = D.chart.precision V)
    (hW : HasPolynomialJets (D.chart.perturbation V))
    (hF : ∀ i, HasPolynomialJets (fun z => D.pinChartSource V S z i))
    (hP : (liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)).PosDef)
    (U : ((liftAux L D.strength).Grp 0 → Amb n) → ℝ)
    (hU : Differentiable ℝ U)
    (htrace : ∀ q, U (ambientConfig q) = D.chart.action q + D.chart.cost q V)
    (ε : ℝ) (hε : 0 ≤ ε) :
    let score := fun y i => (D.chart.precision V *ᵥ y) i + D.chart.drift V i +
      coordDeriv i (D.chart.perturbation V) y
    (∀ i, |D.pinChartSource V S z i -
        coordDivTwo score (fun y i j => D.pinChartInverse J V S y i j) z i| ≤ ε) →
    let q := D.chart.read V z
    ∀ x, ‖liftGenerator (pinSource D.uncut q V S -
        pinDiv (fun r => D.chart.action r + D.chart.cost r V)
          (fun r => D.pinUncutTensor J r V S) q) x (q x)‖ ≤
      3 * n * spinNoise D.strength * ε := by
  classical
  intro score herr q x
  let T := D.chart.tangent V
  let P := liftGaussianCov (Real.log D.strength) D.upper (D.chart.precision V)
  let m := liftGaussianMean P (D.chart.drift V)
  let W := D.chart.perturbation V
  let F := D.pinChartSource V S
  let C := D.pinChartInverse J V S
  have hC (i j : D.InputCoord) : ContDiff ℝ (⊤ : ENat) (fun z => C z i j) :=
    (inverse_jets P m W F hP hW hF J i j).1
  have hFarg (y : D.InputCoord → ℝ) : F (T *ᵥ y) = F y := by
    simp only [F, LiftStepData.pinChartSource, T, read_projected]
  have hCp (y : D.InputCoord → ℝ) : C (T *ᵥ y) = C y := by
    ext i j
    exact inverse_projected_arg T P (tangent_idem D.chart V) m W F
      (hW.1.differentiable (by simp)) (perturbation_projected D.chart V) hFarg J y i j
  have hskew (y : D.InputCoord → ℝ) (i j : D.InputCoord) : C y i j = -C y j i :=
    inverse_skew P m W F J y i j
  have he : (fun r => D.pinUncutTensor J r V S) = pushTensor D.chart V C := by
    funext r
    unfold LiftStepData.pinUncutTensor pushTensor C
    congr 2
  rw [he]
  apply physical_residual_bound D.chart V scaleReady C hC hCp hskew z hz hTz hH
    (hW.1.differentiable (by simp) z) U hU htrace (pinSource D.uncut q V S) ε hε
  exact herr

end
end SigmaModel.PinTensorResidual
