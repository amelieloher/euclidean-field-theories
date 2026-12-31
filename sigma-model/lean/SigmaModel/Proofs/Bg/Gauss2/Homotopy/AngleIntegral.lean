module

public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Angle
public import SigmaModel.Proofs.Bg.Gauss.Param.ParamSmooth
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Differentiating the Gaussian angle integral

The smoothness and polynomial bounds used in GaussianHomotopyScalar and
GaussianHomotopyVector, at L3933–3948 and L3965–3973.
-/

public section

open MeasureTheory Finset Set
open scoped Matrix

namespace SigmaModel.Bg.Homotopy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def angleMeasure : Measure ℝ := volume.restrict (Ioc 0 (Real.pi / 2))

@[expose] noncomputable def angleAverage (P : Matrix ι ι ℝ) (m : ι → ℝ)
    (w : ℝ → (ι → ℝ) → ℝ) (f : (ι → ℝ) → ℝ) (z : ι → ℝ) : ℝ :=
  ∫ θ in Ioc 0 (Real.pi / 2), ∫ ζ, w θ ζ * f (gaussianAngle m z ζ θ) ∂gaussianCoords 0 P

omit [Fintype ι] [DecidableEq ι] in
theorem angle_point_affine (m ζ : ι → ℝ) (θ : ℝ) :
    (fun z => gaussianAngle m z ζ θ) =
      fun z => (m - Real.cos θ • m + Real.sin θ • ζ) + Real.cos θ • z := by
  funext z
  rw [angle_eq, smul_sub]
  abel

omit [DecidableEq ι] in
private theorem iteratedFDeriv_angle_weight {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    (r : ℕ) (m z ζ : ι → ℝ) (θ w : ℝ) :
    iteratedFDeriv ℝ r (fun y => w * f (gaussianAngle m y ζ θ)) z =
      (w * Real.cos θ ^ r) • iteratedFDeriv ℝ r f (gaussianAngle m z ζ θ) := by
  have hc : ContDiff ℝ (↑r : WithTop ENat) (fun y => f (gaussianAngle m y ζ θ)) := by
    rw [show (fun y => f (gaussianAngle m y ζ θ)) = f ∘ (fun y => gaussianAngle m y ζ θ)
      from rfl, angle_point_affine]
    exact ((jets_affine hf _ _).1.of_le (by simp))
  change iteratedFDeriv ℝ r (fun y => w • f (gaussianAngle m y ζ θ)) z = _
  rw [iteratedFDeriv_const_smul_apply' hc.contDiffAt]
  change w • iteratedFDeriv ℝ r (f ∘ (fun y => gaussianAngle m y ζ θ)) z = _
  rw [angle_point_affine]
  change w • iteratedFDeriv ℝ r (fun y => f (_ + Real.cos θ • y)) z = _
  rw [iteratedFDeriv_affine hf, smul_smul]
  congr 2
  exact congrFun (angle_point_affine m ζ θ).symm z

omit [DecidableEq ι] in
private theorem angle_jet_bound {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    {w : ℝ → (ι → ℝ) → ℝ} {B : ℝ} {k r : ℕ}
    (hw : ∀ θ ζ, ‖w θ ζ‖ ≤ B * (1 + ‖ζ‖) ^ k) :
    ∃ A : ℝ, ∃ l : ℕ, 0 ≤ A ∧ ∀ (m z : ι → ℝ) (p : ℝ × (ι → ℝ)),
      ‖iteratedFDeriv ℝ r (fun y => w p.1 p.2 * f (gaussianAngle m y p.2 p.1)) z‖ ≤
        A * (1 + 2 * ‖m‖) ^ l * (1 + ‖z‖) ^ l * (1 + ‖p.2‖) ^ (k + l) := by
  obtain ⟨C, l, hC, hb⟩ := hf.2 r
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hw 0 0)
  refine ⟨B * C, l, mul_nonneg hB hC, fun m z p => ?_⟩
  rw [iteratedFDeriv_angle_weight hf, mul_smul]
  rw [mul_assoc B C]
  refine le_trans ?_ (angle_weight_bound hC hb hw m z p.2 p.1)
  simp only [norm_smul, norm_pow, Real.norm_eq_abs (Real.cos p.1)]
  have hcos : |Real.cos p.1| ^ r ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hcos) (norm_nonneg _)

omit [DecidableEq ι] in
private theorem angle_smooth_family {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    (m : ι → ℝ) (w : ℝ → (ι → ℝ) → ℝ) (r : ℕ) (p : ℝ × (ι → ℝ)) :
    ContDiff ℝ (↑r : WithTop ENat) (fun y => w p.1 p.2 * f (gaussianAngle m y p.2 p.1)) := by
  have he : (fun y => f (gaussianAngle m y p.2 p.1)) =
      f ∘ (fun y => gaussianAngle m y p.2 p.1) := rfl
  have hc : ContDiff ℝ (↑r : WithTop ENat) (fun y => f (gaussianAngle m y p.2 p.1)) := by
    rw [he, angle_point_affine]
    exact (jets_affine hf _ _).1.of_le (by simp)
  exact contDiff_const.mul hc


private instance angleMeasure_finite : IsFiniteMeasure angleMeasure := by
  unfold angleMeasure
  exact ⟨by simp [Measure.restrict_apply, Real.volume_Ioc]⟩

theorem angleAverage_eq_prod (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    {w : ℝ → (ι → ℝ) → ℝ} (hwc : Continuous (Function.uncurry w))
    {B : ℝ} {k : ℕ} (hw : ∀ θ ζ, ‖w θ ζ‖ ≤ B * (1 + ‖ζ‖) ^ k) :
    angleAverage P m w f z =
      ∫ p, w p.1 p.2 * f (gaussianAngle m z p.2 p.1) ∂angleMeasure.prod (gaussianCoords 0 P) := by
  obtain ⟨C, l, hC, hb⟩ := hf.2 0
  simp only [norm_iteratedFDeriv_zero] at hb
  symm
  apply integral_prod
  refine (((gaussian_power_integrable 0 P (k + l)).const_mul
    (B * (C * (1 + 2 * ‖m‖) ^ l) * (1 + ‖z‖) ^ l)).comp_snd angleMeasure).mono' ?_ ?_
  · exact (hwc.mul (hf.1.continuous.comp (angle_joint_continuous m z))).aestronglyMeasurable
  · exact ae_of_all _ fun p => angle_weight_bound hC hb hw m z p.2 p.1

private theorem angle_locally_integrated_jets (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    {w : ℝ → (ι → ℝ) → ℝ} (hwc : Continuous (Function.uncurry w))
    {B : ℝ} {k : ℕ} (hw : ∀ θ ζ, ‖w θ ζ‖ ≤ B * (1 + ‖ζ‖) ^ k) (r : ℕ) :
    ContDiffOn ℝ (↑r : WithTop ENat) (angleAverage P m w f) (Metric.ball z 1) ∧
    ∀ j ≤ r,
      let J := fun p : ℝ × (ι → ℝ) =>
        iteratedFDeriv ℝ j (fun y => w p.1 p.2 * f (gaussianAngle m y p.2 p.1)) z
      Integrable J (angleMeasure.prod (gaussianCoords 0 P)) ∧
        iteratedFDeriv ℝ j (angleAverage P m w f) z =
          ∫ p, J p ∂angleMeasure.prod (gaussianCoords 0 P) := by
  choose A l hA hb using fun j => angle_jet_bound hf (r := j) hw
  let b (j : ℕ) (ζ : ι → ℝ) :=
    A j * (1 + 2 * ‖m‖) ^ l j * (2 + ‖z‖) ^ l j * (1 + ‖ζ‖) ^ (k + l j)
  let μ := angleMeasure.prod (gaussianCoords 0 P)
  let F (y : ι → ℝ) (p : ℝ × (ι → ℝ)) := w p.1 p.2 * f (gaussianAngle m y p.2 p.1)
  let U := Metric.ball z 1
  let bound (p : ℝ × (ι → ℝ)) := ∑ j ∈ range (r + 1), b j p.2
  have hi : Integrable bound μ :=
    integrable_finsetSum _ (fun j _ => ((gaussian_power_integrable 0 P _).const_mul
      (A j * (1 + 2 * ‖m‖) ^ l j * (2 + ‖z‖) ^ l j)).comp_snd angleMeasure)
  have hs : ∀ᵐ p ∂μ, ContDiffOn ℝ (↑r : WithTop ENat) (F · p) U :=
    ae_of_all _ fun p => (angle_smooth_family hf m w r p).contDiffOn
  have hm : ∀ y ∈ U, AEStronglyMeasurable (F y) μ := fun y _ =>
    (hwc.mul (hf.1.continuous.comp (angle_joint_continuous m y))).aestronglyMeasurable
  have hbound : ∀ᵐ p ∂μ, ContDiffOn ℝ (↑r : WithTop ENat) (F · p) U ∧
      ∀ y ∈ U, ∀ j ≤ r, ‖iteratedFDeriv ℝ j (F · p) y‖ ≤ bound p := by
    refine hs.mono fun p hp => ⟨hp, fun y hy j hj => (hb j m y p).trans ?_⟩
    have hn : ‖y‖ ≤ ‖z‖ + 1 := by
      have hy' : ‖y - z‖ < 1 := by simpa only [U, Metric.mem_ball, dist_eq_norm] using hy
      calc
        ‖y‖ = ‖y - z + z‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    calc
      _ ≤ b j p.2 := by
        dsimp [b]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity [hA j])
      _ ≤ bound p := single_le_sum (f := fun j => b j p.2)
        (fun j _ => by dsimp [b]; positivity [hA j]) (mem_range.mpr (Nat.lt_succ_of_le hj))
  have h := ParametricIntegralJet.proof μ r U F bound Metric.isOpen_ball hi
    (IteratedFDerivMeasurable.proof μ r U F Metric.isOpen_ball hm hs) hbound
  have he : (fun y => ∫ p, F y p ∂μ) = angleAverage P m w f :=
    funext fun y => (angleAverage_eq_prod P m y hf hwc hw).symm
  rw [he] at h
  exact ⟨h.1, (h.2 z (Metric.mem_ball_self zero_lt_one)).1⟩

theorem jets_angleAverage (P : Matrix ι ι ℝ) (m : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    {w : ℝ → (ι → ℝ) → ℝ} (hwc : Continuous (Function.uncurry w))
    {B : ℝ} {k : ℕ} (hw : ∀ θ ζ, ‖w θ ζ‖ ≤ B * (1 + ‖ζ‖) ^ k) :
    HasPolynomialJets (angleAverage P m w f) := by
  refine ⟨contDiff_infty.mpr (fun r => contDiff_iff_contDiffAt.mpr fun z => ?_), fun r => ?_⟩
  · exact (angle_locally_integrated_jets P m z hf hwc hw r).1.contDiffAt
      (Metric.ball_mem_nhds _ zero_lt_one)
  obtain ⟨A, l, hA, hb⟩ := angle_jet_bound hf (r := r) hw
  let q := fun p : ℝ × (ι → ℝ) => (1 + ‖p.2‖) ^ (k + l)
  let μ := angleMeasure.prod (gaussianCoords 0 P)
  have hq : Integrable q μ := (gaussian_power_integrable 0 P _).comp_snd angleMeasure
  have hq0 : 0 ≤ ∫ p, q p ∂μ := integral_nonneg fun _ => by dsimp [q]; positivity
  refine ⟨A * (1 + 2 * ‖m‖) ^ l * (∫ p, q p ∂μ), l, by positivity, fun z => ?_⟩
  have he := ((angle_locally_integrated_jets P m z hf hwc hw r).2 r le_rfl).2
  rw [he]
  calc
    _ ≤ ∫ p, (A * (1 + 2 * ‖m‖) ^ l * (1 + ‖z‖) ^ l) * q p ∂μ :=
      norm_integral_le_of_norm_le (hq.const_mul _) (ae_of_all _ (hb m z))
    _ = _ := by rw [integral_const_mul]; ring

theorem coordDeriv_angleAverage (P : Matrix ι ι ℝ) (m z : ι → ℝ)
    {f : (ι → ℝ) → ℝ} (hf : HasPolynomialJets f)
    {w : ℝ → (ι → ℝ) → ℝ} (hwc : Continuous (Function.uncurry w))
    {B : ℝ} {k : ℕ} (hw : ∀ θ ζ, ‖w θ ζ‖ ≤ B * (1 + ‖ζ‖) ^ k) (i : ι) :
    coordDeriv i (angleAverage P m w f) z =
      angleAverage P m (fun θ ζ => w θ ζ * Real.cos θ) (coordDeriv i f) z := by
  have h := (angle_locally_integrated_jets P m z hf hwc hw 1).2 1 le_rfl
  let e : Fin 1 → ι → ℝ := fun _ => Pi.single i 1
  rw [show coordDeriv i (angleAverage P m w f) z =
      iteratedFDeriv ℝ 1 (angleAverage P m w f) z e from (iteratedFDeriv_one_apply e).symm,
    h.2, ContinuousMultilinearMap.integral_apply h.1]
  have hc : Continuous (Function.uncurry (fun θ ζ => w θ ζ * Real.cos θ)) :=
    hwc.mul (Real.continuous_cos.comp continuous_fst)
  have hb (θ : ℝ) (ζ : ι → ℝ) :
      ‖w θ ζ * Real.cos θ‖ ≤ B * (1 + ‖ζ‖) ^ k := by
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hw θ ζ)
  rw [angleAverage_eq_prod P m z (jets_coordDeriv hf i) hc hb]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [iteratedFDeriv_angle_weight hf]
  simp only [smul_apply, pow_one, iteratedFDeriv_one_apply,
    smul_eq_mul, coordDeriv, e]

end SigmaModel.Bg.Homotopy
