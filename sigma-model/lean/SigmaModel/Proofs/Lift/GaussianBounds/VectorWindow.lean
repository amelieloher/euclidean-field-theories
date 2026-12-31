module

public import SigmaModel.Statements.Lift.GaussianBounds
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Scalar
public import SigmaModel.Proofs.Bg.Gauss.Measure.CoordinateTail
public import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# LiftGaussianVectorWindow

The angle averages for the two wedge terms localize to the larger window by the
Gaussian maximum bound at L3973–L3979, as used at L4474–L4477.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter

namespace SigmaModel

open Bg Bg.Homotopy

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private def weight (i : I) (θ : ℝ) (ζ : I → ℝ) : ℝ := Real.cos θ * ζ i

omit [Fintype I] [DecidableEq I] in
private theorem weight_continuous (i : I) :
    Continuous (Function.uncurry (weight i)) :=
  (Real.continuous_cos.comp continuous_fst).mul (coordinateWeight_continuous i)

omit [Fintype I] [DecidableEq I] in
private theorem weight_bound (i : I) (θ : ℝ) (ζ : I → ℝ) :
    ‖weight i θ ζ‖ ≤ ‖ζ i‖ := by
  rw [weight, norm_mul, Real.norm_eq_abs (Real.cos θ)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

omit [DecidableEq I] in
private theorem weight_growth (i : I) (θ : ℝ) (ζ : I → ℝ) :
    ‖weight i θ ζ‖ ≤ 1 * (1 + ‖ζ‖) ^ (1 : ℕ) :=
  (weight_bound i θ ζ).trans (angle_coord_weight_bound i ζ)

private theorem wedge_eq_angle_sub (P : Matrix I I ℝ) (m : I → ℝ)
    {f : (I → ℝ) → I → ℝ} (hf : ∀ j, HasPolynomialJets (fun x => f x j)) (i j : I) :
    (fun z => gaussianG1 P m f z i j) =
      angleAverage P m (weight i) (fun x => f x j) -
      angleAverage P m (weight j) (fun x => f x i) := by
  funext z
  have hint (i j : I) θ := angle_avg_integrable P m z (hf j) (coordinateWeight_continuous i)
    (fun _ ζ => angle_coord_weight_bound i ζ) θ
  have hc (i j : I) := Real.continuous_cos.mul (angleMoment_continuous P m z (hf j) i)
  simp only [gaussianG1, wedgeCoeffs, angleAverage, weight, Pi.sub_apply]
  simp_rw [integral_sub (hint i j _) (hint j i _), mul_sub, mul_assoc, integral_const_mul]
  exact integral_sub (hc i j).integrableOn_Ioc (hc j i).integrableOn_Ioc

omit [DecidableEq I] in
private theorem weighted_jet {f : (I → ℝ) → ℝ} (hf : HasPolynomialJets f)
    (k : ℕ) (m z ζ : I → ℝ) (θ w : ℝ) :
    iteratedFDeriv ℝ k (fun y => w * f (gaussianAngle m y ζ θ)) z =
      (w * Real.cos θ ^ k) • iteratedFDeriv ℝ k f (gaussianAngle m z ζ θ) := by
  have h := angle_point_affine m ζ θ
  have hc : ContDiff ℝ (↑k : WithTop ENat) (f ∘ fun y => gaussianAngle m y ζ θ) := by
    rw [h]
    exact (jets_affine hf _ _).1.of_le (by simp)
  change iteratedFDeriv ℝ k (fun y => w • (f ∘ fun y => gaussianAngle m y ζ θ) y) z = _
  rw [iteratedFDeriv_const_smul_apply' hc.contDiffAt, h]
  rw [show (f ∘ fun y => (m - Real.cos θ • m + Real.sin θ • ζ) + Real.cos θ • y) =
      (fun y => f ((m - Real.cos θ • m + Real.sin θ • ζ) + Real.cos θ • y)) from rfl,
    iteratedFDeriv_affine hf, smul_smul]
  rw [← congrFun h z]

omit [DecidableEq I] in
private theorem weighted_jet_norm_le {f : (I → ℝ) → ℝ} (hf : HasPolynomialJets f)
    (k : ℕ) (m z ζ : I → ℝ) (θ : ℝ) (i : I) :
    ‖iteratedFDeriv ℝ k (fun y => weight i θ ζ * f (gaussianAngle m y ζ θ)) z‖ ≤
      ‖ζ i‖ * ‖iteratedFDeriv ℝ k f (gaussianAngle m z ζ θ)‖ := by
  rw [weighted_jet hf, norm_smul, norm_mul, norm_pow, Real.norm_eq_abs (Real.cos θ)]
  refine mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (weight_bound i θ ζ)) (norm_nonneg _)
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)

private def angles : Measure ℝ := volume.restrict (Ioc 0 (Real.pi / 2))

private local instance : IsFiniteMeasure angles := by
  unfold angles
  infer_instance

private theorem angle_average_prod (P : Matrix I I ℝ) (m z : I → ℝ) (i : I)
    {f : (I → ℝ) → ℝ} (hf : HasPolynomialJets f) :
    angleAverage P m (weight i) f z =
      ∫ p, weight i p.1 p.2 * f (gaussianAngle m z p.2 p.1) ∂angles.prod (gaussianCoords 0 P) := by
  obtain ⟨L, d, hL, hg⟩ := hf.2 0
  simp only [norm_iteratedFDeriv_zero] at hg
  symm
  apply integral_prod
  refine (((gaussian_power_integrable 0 P (1 + d)).const_mul
    (1 * (L * (1 + 2 * ‖m‖) ^ d) * (1 + ‖z‖) ^ d)).comp_snd angles).mono' ?_ ?_
  · exact ((weight_continuous i).mul
      (hf.1.continuous.comp (angle_joint_continuous m z))).aestronglyMeasurable
  · exact ae_of_all _ fun p => angle_weight_bound hL hg (weight_growth i) m z p.2 p.1

private theorem angle_jet_integral (P : Matrix I I ℝ) (m z : I → ℝ) (i : I)
    {f : (I → ℝ) → ℝ} (hf : HasPolynomialJets f) (k d : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ L * (1 + ‖y‖) ^ d) :
    iteratedFDeriv ℝ k (angleAverage P m (weight i) f) z =
      ∫ p, iteratedFDeriv ℝ k (fun y => weight i p.1 p.2 *
        f (gaussianAngle m y p.2 p.1)) z ∂angles.prod (gaussianCoords 0 P) := by
  let μ := angles.prod (gaussianCoords 0 P)
  let U := Metric.ball z 1
  let F (y : I → ℝ) (p : ℝ × (I → ℝ)) := weight i p.1 p.2 * f (gaussianAngle m y p.2 p.1)
  let M := L * (1 + 2 * ‖m‖) ^ d * (2 + ‖z‖) ^ d
  let Q (p : ℝ × (I → ℝ)) := M * (1 + ‖p.2‖) ^ (d + 1)
  have hi : Integrable Q μ := ((gaussian_power_integrable 0 P _).const_mul M).comp_snd _
  have hs : ∀ᵐ p ∂μ, ContDiffOn ℝ k (F · p) U := ae_of_all _ fun p => by
    apply ContDiff.contDiffOn
    apply contDiff_const.mul
    change ContDiff ℝ k (f ∘ fun y => gaussianAngle m y p.2 p.1)
    rw [angle_point_affine]
    exact (jets_affine hf _ _).1.of_le (by simp)
  have hm : ∀ y ∈ U, AEStronglyMeasurable (F y) μ := fun y _ =>
    ((weight_continuous i).mul
      (hf.1.continuous.comp (angle_joint_continuous m y))).aestronglyMeasurable
  have hb : ∀ᵐ p ∂μ, ContDiffOn ℝ k (F · p) U ∧
      ∀ y ∈ U, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (F · p) y‖ ≤ Q p :=
    hs.mono fun p hp => ⟨hp, fun y hy j hj => by
      have hdist : ‖y - z‖ < 1 := by simpa [U, Metric.mem_ball, dist_eq_norm] using hy
      have hyz : ‖y‖ ≤ ‖z‖ + 1 := by
        have := norm_add_le (y - z) z
        rw [sub_add_cancel] at this
        linarith
      refine (weighted_jet_norm_le hf j m y p.2 p.1 i).trans ?_
      have hnoise := (norm_le_pi_norm p.2 i).trans (le_add_of_nonneg_left zero_le_one)
      have hjet := angle_norm_growth hL (hg j hj) m y p.2 p.1
      refine (mul_le_mul hnoise hjet (norm_nonneg _) (by positivity)).trans ?_
      dsimp [Q, M]
      rw [pow_succ]
      calc
        _ = L * (1 + 2 * ‖m‖) ^ d * (1 + ‖y‖) ^ d * ((1 + ‖p.2‖) ^ d * (1 + ‖p.2‖)) := by
          ring
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (show 1 + ‖y‖ ≤ 2 + ‖z‖ by linarith) d)
              (by positivity)) (by positivity)⟩
  have h := ParametricIntegralJet.proof μ k U F Q Metric.isOpen_ball hi
    (IteratedFDerivMeasurable.proof μ k U F Metric.isOpen_ball hm hs) hb
  have he : (fun y => ∫ p, F y p ∂μ) = angleAverage P m (weight i) f :=
    funext fun y => (angle_average_prod P m y i hf).symm
  rw [he] at h
  exact ((h.2 z (Metric.mem_ball_self zero_lt_one)).1 k le_rfl).2

omit [DecidableEq I] in
private theorem angle_add_bound (m z ζ : I → ℝ) (θ : ℝ) :
    ‖gaussianAngle m z ζ θ‖ ≤ 2 * ‖m‖ + ‖z‖ + ‖ζ‖ := by
  rw [angle_eq]
  have hc : ‖Real.cos θ • (z - m)‖ ≤ ‖z‖ + ‖m‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ)).trans
      (norm_sub_le _ _)
  have hs : ‖Real.sin θ • ζ‖ ≤ ‖ζ‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one θ)
  have h₁ := norm_add_le (m + Real.cos θ • (z - m)) (Real.sin θ • ζ)
  have h₂ := norm_add_le m (Real.cos θ • (z - m))
  linarith

private theorem scale_exp {s t : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t) :
    s ^ t ≤ Real.exp (t * s) := by
  have hpos : 0 < s := zero_lt_one.trans_le hs
  rw [Real.rpow_def_of_pos hpos, Real.exp_le_exp, mul_comm t]
  exact mul_le_mul_of_nonneg_right ((Real.log_le_sub_one_of_pos hpos).trans (by linarith)) ht

omit [DecidableEq I] in
private theorem scale_window {s B u v : ℝ} (hs : 1 ≤ s) (hB : 0 ≤ B) (hu : 45 < u)
    (hsize : 2 + 2 * B ≤ s ^ (v - u)) (m z ζ : I → ℝ) (θ : ℝ)
    (hm : ‖m‖ ≤ B * s ^ (45 : ℕ)) (hz : ‖z‖ ≤ s ^ u) (hζ : ‖ζ‖ ≤ s) :
    ‖gaussianAngle m z ζ θ‖ ≤ s ^ v := by
  have hpos : 0 < s := zero_lt_one.trans_le hs
  have hm' : ‖m‖ ≤ B * s ^ u := hm.trans (mul_le_mul_of_nonneg_left
    (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hs (by simpa using hu.le))
    hB)
  have hsu : s ≤ s ^ u := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hs (show (1 : ℝ) ≤ u by linarith)
  calc
    _ ≤ 2 * ‖m‖ + ‖z‖ + ‖ζ‖ := angle_add_bound m z ζ θ
    _ ≤ (2 + 2 * B) * s ^ u := by linarith only [hm', hz, hζ.trans hsu]
    _ ≤ s ^ (v - u) * s ^ u := mul_le_mul_of_nonneg_right hsize (Real.rpow_nonneg hpos.le _)
    _ = _ := by rw [← Real.rpow_add hpos]; congr 1; ring

private def tailEnvelope (b s : ℝ) (d : ℕ) (ζ : I → ℝ) : ℝ :=
  Real.exp (-b * s ^ 2) * (1 + ‖ζ‖) ^ ((d + 1) * 2) +
    {x : I → ℝ | s < ‖x‖}.indicator (fun _ => Real.exp (b * s ^ 2)) ζ

omit [DecidableEq I] in
private theorem tailEnvelope_nonneg (b s : ℝ) (d : ℕ) (ζ : I → ℝ) :
    0 ≤ tailEnvelope b s d ζ := by
  refine add_nonneg (by positivity) ?_
  exact indicator_nonneg (fun _ _ => Real.exp_nonneg _) _

omit [DecidableEq I] in
private theorem le_tailEnvelope {b s : ℝ} {d : ℕ} {ζ : I → ℝ} (hζ : s < ‖ζ‖) :
    (1 + ‖ζ‖) ^ (d + 1) ≤ tailEnvelope b s d ζ := by
  let e := Real.exp (-b * s ^ 2)
  let q := (1 + ‖ζ‖) ^ (d + 1)
  have he : 0 < e := Real.exp_pos _
  have h : q ≤ e * q ^ 2 + e⁻¹ := by
    apply le_of_mul_le_mul_left _ he
    rw [mul_add, mul_inv_cancel₀ he.ne', ← mul_assoc, ← pow_two, ← mul_pow]
    nlinarith only [sq_nonneg (e * q - 1 / 2)]
  have hmem : ζ ∈ {x : I → ℝ | s < ‖x‖} := hζ
  simpa only [tailEnvelope, indicator_of_mem hmem, pow_mul, e, q, ← Real.exp_neg, neg_mul,
    neg_neg] using h

private theorem tailEnvelope_integral (P : Matrix I I ℝ) (b s : ℝ) (d : ℕ) {M N L : ℝ}
    (hM : (∫ ζ, (1 + ‖ζ‖) ^ ((d + 1) * 2) ∂gaussianCoords 0 P) ≤ M * Real.exp (L * s))
    (hN : (gaussianCoords 0 P).real {ζ | s < ‖ζ‖} ≤ N * Real.exp (L * s - 2 * b * s ^ 2)) :
    Integrable (tailEnvelope b s d) (gaussianCoords 0 P) ∧
    (∫ ζ, tailEnvelope b s d ζ ∂gaussianCoords 0 P) ≤
      (M + N) * Real.exp (L * s - b * s ^ 2) := by
  let ν := gaussianCoords (0 : I → ℝ) P
  let bad := {ζ : I → ℝ | s < ‖ζ‖}
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const continuous_norm.measurable
  have h₁ := (gaussian_power_integrable (0 : I → ℝ) P ((d + 1) * 2)).const_mul
    (Real.exp (-b * s ^ 2))
  have h₂ : Integrable (bad.indicator fun _ => Real.exp (b * s ^ 2)) ν :=
    (integrable_const _).indicator hbad
  refine ⟨h₁.add h₂, ?_⟩
  change (∫ ζ, Real.exp (-b * s ^ 2) * (1 + ‖ζ‖) ^ ((d + 1) * 2) +
    bad.indicator (fun _ => Real.exp (b * s ^ 2)) ζ ∂ν) ≤ _
  rw [integral_add h₁ h₂, integral_const_mul, integral_indicator hbad, setIntegral_const,
    smul_eq_mul]
  calc
    _ ≤ Real.exp (-b * s ^ 2) * (M * Real.exp (L * s)) +
        N * Real.exp (L * s - 2 * b * s ^ 2) * Real.exp (b * s ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hM (Real.exp_nonneg _))
        (mul_le_mul_of_nonneg_right hN (Real.exp_nonneg _))
    _ = _ := by
      rw [mul_comm (Real.exp (-b * s ^ 2)), mul_assoc M, ← Real.exp_add, mul_assoc N,
        ← Real.exp_add, show L * s - 2 * b * s ^ 2 + b * s ^ 2 = L * s - b * s ^ 2 by ring,
        sub_eq_add_neg, neg_mul, add_mul]

private theorem angle_window_jet (P : Matrix I I ℝ) (m z : I → ℝ) (i : I)
    {f : (I → ℝ) → ℝ} (hf : HasPolynomialJets f) (k d : ℕ) {L T s b η C J : ℝ}
    (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hg : ∀ j ≤ k, ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ L * (1 + ‖y‖) ^ d)
    (hT : L * (1 + 2 * ‖m‖) ^ d * (1 + ‖z‖) ^ d ≤ T)
    (hsmall : ∀ θ ζ, ‖ζ‖ ≤ s → ‖iteratedFDeriv ℝ k f (gaussianAngle m z ζ θ)‖ ≤ η)
    (hcoord : Integrable (fun ζ => ‖ζ i‖) (gaussianCoords 0 P) ∧
      (∫ ζ, ‖ζ i‖ ∂gaussianCoords 0 P) ≤ 1 + C)
    (htail : Integrable (tailEnvelope b s d) (gaussianCoords 0 P) ∧
      (∫ ζ, tailEnvelope b s d ζ ∂gaussianCoords 0 P) ≤ J) :
    ‖iteratedFDeriv ℝ k (angleAverage P m (weight i) f) z‖ ≤
      (Real.pi / 2) * (η * (1 + C) + T * J) := by
  let ν := gaussianCoords (0 : I → ℝ) P
  let Q (ζ : I → ℝ) := η * ‖ζ i‖ + T * tailEnvelope b s d ζ
  have hQ : Integrable Q ν := (hcoord.1.const_mul η).add (htail.1.const_mul T)
  have hT₀ : 0 ≤ T := (by positivity : 0 ≤ L * (1 + 2 * ‖m‖) ^ d * (1 + ‖z‖) ^ d).trans hT
  rw [angle_jet_integral P m z i hf k d hL hg]
  calc
    _ ≤ ∫ p : ℝ × (I → ℝ), Q p.2 ∂angles.prod ν := by
      refine norm_integral_le_of_norm_le (hQ.comp_snd angles) (ae_of_all _ fun p => ?_)
      refine (weighted_jet_norm_le hf k m z p.2 p.1 i).trans ?_
      by_cases hs : ‖p.2‖ ≤ s
      · exact ((mul_le_mul_of_nonneg_left (hsmall p.1 p.2 hs) (norm_nonneg _)).trans_eq
          (mul_comm _ _)).trans (le_add_of_nonneg_right
            (mul_nonneg hT₀ (tailEnvelope_nonneg b s d p.2)))
      · have h1 := angle_norm_growth hL (hg k le_rfl) m z p.2 p.1
        have h2 := (norm_le_pi_norm p.2 i).trans (le_add_of_nonneg_left zero_le_one)
        calc
          _ ≤ (1 + ‖p.2‖) * (L * (1 + 2 * ‖m‖) ^ d * (1 + ‖z‖) ^ d *
              (1 + ‖p.2‖) ^ d) := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
          _ = (L * (1 + 2 * ‖m‖) ^ d * (1 + ‖z‖) ^ d) * (1 + ‖p.2‖) ^ (d + 1) := by
            rw [pow_succ]
            ring
          _ ≤ T * tailEnvelope b s d p.2 :=
            mul_le_mul hT (le_tailEnvelope (not_le.mp hs)) (by positivity) hT₀
          _ ≤ Q p.2 := le_add_of_nonneg_left (mul_nonneg hη (norm_nonneg _))
    _ = (Real.pi / 2) * (∫ ζ, Q ζ ∂ν) := by
      rw [integral_prod _ (hQ.comp_snd angles)]
      change (∫ _ in Ioc 0 (Real.pi / 2), (∫ ζ, Q ζ ∂ν)) = _
      rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change (∫ ζ : I → ℝ, η * ‖ζ i‖ + T * tailEnvelope b s d ζ ∂gaussianCoords 0 P) ≤ _
      rw [integral_add (hcoord.1.const_mul η) (htail.1.const_mul T), integral_const_mul,
        integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hcoord.2 hη)
        (mul_le_mul_of_nonneg_left htail.2 hT₀)

omit [DecidableEq I] in
private theorem norm_ofLp_le (x : EuclideanSpace ℝ I) : ‖x.ofLp‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 (PiLp.norm_apply_le x)

private theorem noise_moment (P : Matrix I I ℝ) {C M : ℝ} {q : ℕ}
    (hP : P.PosSemidef) (hC : 0 ≤ C) (hdiag : ∀ i, P i i ≤ C)
    (hm : (∫ x : EuclideanSpace ℝ I, (1 + ‖x‖) ^ q ∂multivariateGaussian 0 P) ≤
      M * (1 + (Fintype.card I : ℝ)) ^ q * (1 + Real.sqrt C) ^ q) :
    (∫ ζ, (1 + ‖ζ‖) ^ q ∂gaussianCoords 0 P) ≤
      M * (1 + (Fintype.card I : ℝ)) ^ q * (1 + Real.sqrt C) ^ q := by
  have hmeas : Measurable (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).continuous.measurable
  rw [gaussianCoords, integral_map hmeas.aemeasurable (by fun_prop)]
  change (∫ x : EuclideanSpace ℝ I, (1 + ‖x.ofLp‖) ^ q ∂multivariateGaussian 0 P) ≤ _
  have hi : Integrable (fun x : EuclideanSpace ℝ I => (1 + ‖x‖) ^ q)
      (multivariateGaussian 0 P) := by
    obtain ⟨_, _, h⟩ := GaussianPolynomialMoment.proof q
    exact (h P C hP hC hdiag).1
  have hle (x : EuclideanSpace ℝ I) : (1 + ‖x.ofLp‖) ^ q ≤ (1 + ‖x‖) ^ q :=
    pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_ofLp_le x) 1) _
  have hc : Continuous (fun x : EuclideanSpace ℝ I => (1 + ‖x.ofLp‖) ^ q) :=
    (continuous_const.add (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).continuous.norm).pow q
  have hi' : Integrable (fun x : EuclideanSpace ℝ I => (1 + ‖x.ofLp‖) ^ q)
      (multivariateGaussian 0 P) :=
    hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle x)
  exact (integral_mono hi' hi hle).trans hm

private theorem noise_tail (P : Matrix I I ℝ) {C s : ℝ} (hP : P.PosSemidef)
    (hC : 0 < C) (hs : 0 ≤ s) (hdiag : ∀ i, P i i ≤ C) :
    (gaussianCoords 0 P).real {ζ | s < ‖ζ‖} ≤
      2 * (Fintype.card I : ℝ) * Real.exp (-(s ^ 2) / (2 * C)) := by
  have hmeas : Measurable (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).continuous.measurable
  unfold Measure.real gaussianCoords
  rw [Measure.map_apply hmeas (measurableSet_lt measurable_const continuous_norm.measurable)]
  have hsubset : (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) ⁻¹' {ζ | s < ‖ζ‖} ⊆
      {x | ∃ i, s ≤ |x i|} := by
    intro x hx
    change s < ‖x.ofLp‖ at hx
    change ∃ i : I, s ≤ |x i|
    by_contra! hn
    exact hx.not_ge ((pi_norm_le_iff_of_nonneg hs).2 (fun i => (hn i).le))
  have h := (measure_mono (μ := multivariateGaussian 0 P) hsubset).trans
    (GaussianCoordinateTail.proof P C s hP hC hs hdiag)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem noise_coordinate_moment (P : Matrix I I ℝ) (hP : P.PosSemidef)
    (i : I) {C : ℝ} (hC : P i i ≤ C) :
    Integrable (fun ζ => ‖ζ i‖) (gaussianCoords 0 P) ∧
      (∫ ζ, ‖ζ i‖ ∂gaussianCoords 0 P) ≤ 1 + C := by
  let ν := gaussianCoords (0 : I → ℝ) P
  have hi₂ : Integrable (fun ζ : I → ℝ => (ζ i) ^ 2) ν :=
    gaussian_integrable_of_growth (by fun_prop) 0 P (C := 1) (k := 2) (fun ζ => by
      simpa only [norm_pow, one_mul] using
        pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm ζ i).trans (by linarith)) 2)
  have hi₁ : Integrable (fun ζ : I → ℝ => ‖ζ i‖) ν :=
    gaussian_integrable_of_growth (by fun_prop) 0 P (C := 1) (k := 1) (fun ζ => by
      simpa only [norm_norm, one_mul, pow_one] using
        (norm_le_pi_norm ζ i).trans (le_add_of_nonneg_left zero_le_one))
  have heq : (∫ ζ, (ζ i) ^ 2 ∂ν) = P i i := by
    have hmeas : Measurable (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).continuous.measurable
    rw [show ν = gaussianCoords 0 P from rfl, gaussianCoords,
      integral_map (f := fun ζ : I → ℝ => (ζ i) ^ 2) hmeas.aemeasurable
        ((continuous_apply i).pow 2).aestronglyMeasurable]
    change (∫ x : EuclideanSpace ℝ I, (x i) ^ 2 ∂multivariateGaussian 0 P) = _
    have h := variance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I)) hP i
    rw [variance_eq_integral (by fun_prop)] at h
    have hmean : (∫ x : EuclideanSpace ℝ I, x i ∂multivariateGaussian 0 P) = 0 := by
      have h₀ := integral_centered_coordinate P i
      rw [gaussianCoords,
        integral_map hmeas.aemeasurable (continuous_apply i).aestronglyMeasurable] at h₀
      exact h₀
    simpa only [hmean, sub_zero] using h
  refine ⟨hi₁, ?_⟩
  calc
    _ ≤ ∫ ζ : I → ℝ, 1 + (ζ i) ^ 2 ∂ν :=
      integral_mono hi₁ ((integrable_const _).add hi₂) fun ζ => by
        rw [Real.norm_eq_abs, ← sq_abs]
        nlinarith only [sq_nonneg (|ζ i| - 1 / 2)]
    _ = 1 + P i i := by
      rw [integral_add (integrable_const _) hi₂, integral_const, probReal_univ, one_smul, heq]
    _ ≤ _ := add_le_add_right hC 1

private theorem pow_scale_exp {s t x M : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t) (hx : 0 ≤ x)
    (hM : 0 ≤ M) (h : x ≤ M * s ^ t) (n : ℕ) :
    x ^ n ≤ M ^ n * Real.exp (t * n * s) := by
  calc
    _ ≤ (M * s ^ t) ^ n := pow_le_pow_left₀ hx h _
    _ = M ^ n * s ^ (t * n) := by rw [mul_pow, Real.rpow_mul_natCast (by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (scale_exp hs (by positivity)) (pow_nonneg hM _)

omit [DecidableEq I] in
private theorem jet_scale {s B u : ℝ} (hs : 1 ≤ s) (hB : 0 ≤ B) (hu : 45 < u)
    {m z : I → ℝ} (hm : ‖m‖ ≤ B * s ^ (45 : ℕ)) (hz : ‖z‖ ≤ s ^ u) (A d : ℕ) :
    B * Real.exp ((A : ℝ) * s) * (1 + 2 * ‖m‖) ^ d * (1 + ‖z‖) ^ d ≤
      (B * ((1 + 2 * B) * 2) ^ d) * Real.exp (((A : ℝ) + 2 * u * d) * s) := by
  have hu₀ : 0 ≤ u := by linarith
  have hsu : 1 ≤ s ^ u := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hs hu₀
  have hm₁ : ‖m‖ ≤ B * s ^ u :=
    hm.trans (mul_le_mul_of_nonneg_left (by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hs
      norm_num
      linarith) hB)
  have hm₂ : 1 + 2 * ‖m‖ ≤ (1 + 2 * B) * s ^ u := by
    rw [add_mul, mul_assoc, one_mul]
    linarith only [hm₁, hsu]
  have hm₃ := pow_scale_exp hs hu₀ (by positivity) (by positivity) hm₂ d
  have hz₁ : 1 + ‖z‖ ≤ 2 * s ^ u := by linarith only [hz, hsu]
  have hz₂ := pow_scale_exp hs hu₀ (by positivity) (by positivity) hz₁ d
  calc
    _ ≤ B * Real.exp ((A : ℝ) * s) * ((1 + 2 * B) ^ d * Real.exp (u * d * s)) *
        (2 ^ d * Real.exp (u * d * s)) := by
      gcongr
    _ = _ := by
      rw [show ((A : ℝ) + 2 * u * d) * s = A * s + u * d * s + u * d * s by ring,
        Real.exp_add, Real.exp_add, mul_pow]
      ring

omit [DecidableEq I] in
private theorem card_scale {s B : ℝ} (hs : 1 ≤ s) (hB : 0 ≤ B) (D q : ℕ)
    (hcard : (Fintype.card I : ℝ) ≤ B * s ^ D) :
    (1 + (Fintype.card I : ℝ)) ^ q ≤ (1 + B) ^ q * Real.exp ((D : ℝ) * q * s) := by
  have h : 1 + (Fintype.card I : ℝ) ≤ (1 + B) * s ^ (D : ℝ) := by
    rw [Real.rpow_natCast, add_mul, one_mul]
    linarith only [hcard, (one_le_pow₀ hs : 1 ≤ s ^ D)]
  exact pow_scale_exp hs (Nat.cast_nonneg _) (by positivity) (by positivity) h q

omit [DecidableEq I] in
private theorem card_exp {s B : ℝ} (hs : 1 ≤ s) (hB : 0 ≤ B) {D q : ℕ}
    (hq : 1 ≤ q) (hcard : (Fintype.card I : ℝ) ≤ B * s ^ D) :
    (Fintype.card I : ℝ) ≤ B * Real.exp ((D : ℝ) * q * s) := by
  rw [← Real.rpow_natCast] at hcard
  refine hcard.trans (mul_le_mul_of_nonneg_left ?_ hB)
  refine (scale_exp hs (Nat.cast_nonneg _)).trans (Real.exp_le_exp.mpr ?_)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hq' hD
  rw [mul_one] at hm
  exact mul_le_mul_of_nonneg_right hm (by linarith)

private theorem scaled_tail_envelope (P : Matrix I I ℝ) {s B C M : ℝ} (D d : ℕ)
    (hs : 1 ≤ s) (hB : 0 ≤ B) (hC : 0 < C) (hM : 0 ≤ M)
    (hP : P.PosSemidef) (hdiag : ∀ i, P i i ≤ C)
    (hcard : (Fintype.card I : ℝ) ≤ B * s ^ D) :
    let q := (d + 1) * 2
    let b := 1 / (4 * C)
    (∫ x : EuclideanSpace ℝ I, (1 + ‖x‖) ^ q ∂multivariateGaussian 0 P) ≤
      M * (1 + (Fintype.card I : ℝ)) ^ q * (1 + Real.sqrt C) ^ q →
    Integrable (tailEnvelope b s d) (gaussianCoords 0 P) ∧
      (∫ ζ, tailEnvelope b s d ζ ∂gaussianCoords 0 P) ≤
        (M * (1 + B) ^ q * (1 + Real.sqrt C) ^ q + 2 * B) *
          Real.exp ((D : ℝ) * q * s - b * s ^ 2) := by
  intro q b hMom
  let Λ : ℝ := (D : ℝ) * q
  have hMoment :
      (∫ ζ, (1 + ‖ζ‖) ^ q ∂gaussianCoords 0 P) ≤
        (M * (1 + B) ^ q * (1 + Real.sqrt C) ^ q) * Real.exp (Λ * s) := by
    calc
      _ ≤ M * (1 + (Fintype.card I : ℝ)) ^ q * (1 + Real.sqrt C) ^ q :=
        noise_moment P hP hC.le hdiag hMom
      _ ≤ M * ((1 + B) ^ q * Real.exp (Λ * s)) * (1 + Real.sqrt C) ^ q :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (card_scale (I := I) hs hB D q hcard) hM) (by positivity)
      _ = _ := by ring
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hTail : (gaussianCoords 0 P).real {ζ | s < ‖ζ‖} ≤
      (2 * B) * Real.exp (Λ * s - 2 * b * s ^ 2) := by
    have hrate : -(s ^ 2) / (2 * C) = -(2 * b * s ^ 2) := by
      dsimp [b]
      field_simp
      ring
    calc
      _ ≤ 2 * (Fintype.card I : ℝ) * Real.exp (-(s ^ 2) / (2 * C)) :=
        noise_tail P hP hC (by linarith) hdiag
      _ ≤ (2 * B * Real.exp (Λ * s)) * Real.exp (-(s ^ 2) / (2 * C)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (card_exp hs hB hq hcard) (by norm_num)
      _ = _ := by rw [mul_assoc (2 * B), ← Real.exp_add, hrate, sub_eq_add_neg]
  exact tailEnvelope_integral P b s d hMoment hTail

theorem LiftGaussianVectorWindow.proof : LiftGaussianVectorWindow.Stmt := by
  intro C B D A d r u v hC hB hu hv
  let q := (d + 1) * 2
  obtain ⟨M, hM, hMom⟩ := GaussianPolynomialMoment.proof q
  let b : ℝ := 1 / (4 * C)
  let δ := b / 2
  have hδ : 0 < δ := by dsimp [δ, b]; positivity
  let g : ℝ := (A : ℝ) + 2 * u * d
  let p : ℝ := (D : ℝ) * q
  let K₁ := B * ((1 + 2 * B) * 2) ^ d
  let K₂ := M * (1 + B) ^ q * (1 + Real.sqrt C) ^ q + 2 * B
  have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 < K₂ := by dsimp [K₂]; positivity
  let K := Real.pi * (1 + C + K₁ * K₂)
  have hK : 0 < K := by dsimp [K]; positivity [Real.pi_pos]
  obtain ⟨t, ht⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop (sub_pos.mpr hv))
    (2 + 2 * B)
  let s₀ := max 2 (max t ((g + p) / δ))
  have hs₀ : 1 < s₀ := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
  refine ⟨K, δ, hK, hδ, s₀, hs₀, ?_⟩
  intro I _ _ s η P m f hs hη hP hdiag hcard hm hf hg hsmall i j
  have hs₁ : 1 ≤ s := hs₀.le.trans hs
  have hsize := ht s ((le_max_left _ _).trans ((le_max_right _ _).trans hs))
  have hs₂ : (g + p) / δ ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
  let T := K₁ * Real.exp (g * s)
  let J := K₂ * Real.exp (p * s - b * s ^ 2)
  have hTail : Integrable (tailEnvelope b s d) (gaussianCoords 0 P) ∧
      (∫ ζ, tailEnvelope b s d ζ ∂gaussianCoords 0 P) ≤ J :=
    scaled_tail_envelope P D d hs₁ hB.le hC hM.le hP.posSemidef hdiag hcard
      (hMom P C hP.posSemidef hC.le hdiag).2
  have hAbsorb : (g + p) * s ≤ δ * s ^ 2 := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hs₂) (by linarith : 0 ≤ s)
    nlinarith only [h]
  have hRate : (g + p) * s - b * s ^ 2 ≤ -δ * s ^ 2 := by
    have hb : b * s ^ 2 = 2 * (δ * s ^ 2) := by dsimp [δ]; ring
    linarith only [hAbsorb, hb]
  have hTJ : T * J ≤ K₁ * K₂ * Real.exp (-δ * s ^ 2) := by
    dsimp only [T, J]
    rw [mul_mul_mul_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith only [hRate])) (mul_nonneg hK₁.le hK₂.le)
  have hSmooth (a j : I) : HasPolynomialJets (angleAverage P m (weight a) (fun x => f x j)) :=
    jets_angleAverage P m (hf j) (weight_continuous a) (weight_growth a)
  have hBound (a j : I) (k : ℕ) (hk : k ≤ r) (z : I → ℝ) (hz : ‖z‖ ≤ s ^ u) :
      ‖iteratedFDeriv ℝ k (angleAverage P m (weight a) (fun x => f x j)) z‖ ≤
        (Real.pi / 2) * (η * (1 + C) + K₁ * K₂ * Real.exp (-δ * s ^ 2)) := by
    refine (angle_window_jet P m z a (hf j) k d (by positivity) hη
      (fun ℓ hℓ => hg j ℓ (hℓ.trans hk)) (jet_scale hs₁ hB.le hu hm hz A d)
      (fun θ ζ hζ => (hsmall j).2 k hk _ (scale_window hs₁ hB.le hu hsize m z ζ θ hm hz hζ))
      (noise_coordinate_moment P hP.posSemidef a (hdiag a)) hTail).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add_right hTJ _) (by positivity)
  unfold LiftJetLe
  rw [wedge_eq_angle_sub P m hf i j]
  refine ⟨((hSmooth i j).1.sub (hSmooth j i).1).contDiffOn.of_le (by simp), ?_⟩
  intro k hk z hz
  rw [iteratedFDeriv_sub ((hSmooth i j).1.of_le (by simp)) ((hSmooth j i).1.of_le (by simp)),
    Pi.sub_apply]
  refine (norm_sub_le _ _).trans
    ((add_le_add (hBound i j k hk z hz) (hBound j i k hk z hz)).trans ?_)
  have hGood : Real.pi * (1 + C) ≤ K := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg hK₁.le hK₂.le)) Real.pi_pos.le
  have hErr : Real.pi * (K₁ * K₂) ≤ K := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by positivity)) Real.pi_pos.le
  calc
    _ = (Real.pi * (1 + C)) * η + (Real.pi * (K₁ * K₂)) * Real.exp (-δ * s ^ 2) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hGood hη)
      (mul_le_mul_of_nonneg_right hErr (Real.exp_nonneg _))

end
end SigmaModel
