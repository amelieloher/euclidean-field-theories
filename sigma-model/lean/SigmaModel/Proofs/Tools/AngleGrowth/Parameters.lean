module

public import SigmaModel.Proofs.Tools.AngleGrowth.Growth
public import Mathlib.Analysis.Normed.Operator.Prod
public import SigmaModel.Proofs.Lift.GaussianCompare.ClosedJets
public import SigmaModel.Statements.Lift.GaussianBounds

/-!
Joint parameter and coordinate jet bounds for Gaussian angle operators (L3958–L3967).
Use a differentiable covariance factor to integrate against a fixed standard Gaussian;
the estimates preserve the polynomial growth degree in the spatial argument. Closed convex
parameter sets also admit single-step bounds on closed coordinate boxes.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Metric

namespace SigmaModel.Tools

open Bg Bg.Homotopy LiftFlatScore
open ContinuousLinearMap (fst snd)

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem centered_linear_jet {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (r : ℕ)
    (L : U →L[ℝ] V) (hL : ‖L‖ ≤ 1) (x : U) :
    JetAt r (fun y => L y - L x) x 1 := by
  have hzero : JetAt r (ContinuousLinearMap.id ℝ V) (-L x + L x) 1 := by
    rw [neg_add_cancel]
    exact (JetAt.linear (r := r) (ContinuousLinearMap.id ℝ V) (0 : V)).mono
      (by simpa using ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V))
  have h := JetAt.affine L (-L x) hzero
  rw [max_eq_left hL, one_pow, mul_one] at h
  convert h using 1
  funext y
  simp [sub_eq_add_neg, add_comm]

omit [DecidableEq I] in
private theorem sampled_noise_jet (r : ℕ) {T : ℝ}
    {R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)} {p : E × (I → ℝ)}
    (hR : JetAt r R p.1 T) (ξ : EuclideanSpace ℝ I) :
    JetAt r (fun y : E × (I → ℝ) => R y.1 ξ) p (T * ‖ξ‖) := by
  -- The evaluation map is linear in the sampled covariance factor.
  let F : (EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.apply ℝ (I → ℝ) ξ
  have hF : ‖F‖ ≤ ‖ξ‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun A => by
    change ‖A ξ‖ ≤ ‖ξ‖ * ‖A‖
    rw [mul_comm]
    exact A.le_opNorm ξ
  have hr := JetAt.affine (fst ℝ E (I → ℝ)) 0
    (by simpa using hR : JetAt r R (0 + fst ℝ E (I → ℝ) p) T)
  rw [max_eq_left (ContinuousLinearMap.norm_fst_le ..), one_pow, mul_one] at hr
  have hr' : JetAt r (fun y : E × (I → ℝ) => R y.1) p T := by
    simpa using hr
  refine (hr'.map F).mono ?_
  rw [mul_comm T]
  exact mul_le_mul_of_nonneg_right hF hR.nonneg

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

omit [DecidableEq I] in
private theorem sampled_argument_jet
    (r : ℕ) {T : ℝ} (hT : 1 ≤ T)
    {m : E → I → ℝ} {R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)}
    {p : E × (I → ℝ)} (hm : JetAt r m p.1 T) (hR : JetAt r R p.1 T)
    (θ : ℝ) (ξ : EuclideanSpace ℝ I) :
    let arg := fun y : E × (I → ℝ) =>
      (y.1, gaussianAngle (m y.1) y.2 (R y.1 ξ) θ)
    JetAt r (fun y => arg y - arg p) p (8 * T * (1 + ‖ξ‖)) := by
  intro arg
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hmp := JetAt.affine (fst ℝ E (I → ℝ)) 0
    (by simpa using hm : JetAt r m (0 + fst ℝ E (I → ℝ) p) T)
  rw [max_eq_left (ContinuousLinearMap.norm_fst_le ..), one_pow, mul_one] at hmp
  have hm' : JetAt r (fun y : E × (I → ℝ) => m y.1) p T := by simpa using hmp
  have hn := sampled_noise_jet r hR ξ
  have hw := centered_linear_jet r (fst ℝ E (I → ℝ)) (ContinuousLinearMap.norm_fst_le ..) p
  have hz := centered_linear_jet r (snd ℝ E (I → ℝ)) (ContinuousLinearMap.norm_snd_le ..) p
  have hm0 : JetAt r (fun y : E × (I → ℝ) => m y.1 - m p.1) p (2 * T) := by
    refine (hm'.sub (JetAt.const r (m p.1) p)).mono ?_
    have h := hm.norm_le 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h
    linarith
  have hn0 : JetAt r (fun y : E × (I → ℝ) => R y.1 ξ - R p.1 ξ) p (2 * (T * ‖ξ‖)) := by
    refine (hn.sub (JetAt.const r (R p.1 ξ) p)).mono ?_
    have h := hn.norm_le 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h
    linarith
  have hcos : ‖Real.cos θ‖ ≤ 1 := Real.abs_cos_le_one θ
  have hsin : ‖Real.sin θ‖ ≤ 1 := Real.abs_sin_le_one θ
  have hcz := ((hz.sub hm0).smul (Real.cos θ)).mono
    (mul_le_of_le_one_left (by positivity : 0 ≤ 1 + 2 * T) hcos)
  have hsn := (hn0.smul (Real.sin θ)).mono
    (mul_le_of_le_one_left (by positivity : 0 ≤ 2 * (T * ‖ξ‖)) hsin)
  have hh := hw.pair ((hm0.add hcz).add hsn)
  have he : (fun y => arg y - arg p) = (fun y =>
      (y.1 - p.1, m y.1 - m p.1 +
        Real.cos θ • (y.2 - p.2 - (m y.1 - m p.1)) +
        Real.sin θ • (R y.1 ξ - R p.1 ξ))) := by
    funext y
    change (y.1 - p.1, gaussianAngle (m y.1) y.2 (R y.1 ξ) θ -
      gaussianAngle (m p.1) p.2 (R p.1 ξ) θ) = _
    simp only [angle_eq, smul_sub]
    congr 1
    abel
  -- Derivatives of the centered argument have no factor depending on the spatial point.
  rw [he]
  refine hh.mono (max_le ?_ ?_)
  · nlinarith [mul_nonneg hT0 (norm_nonneg ξ)]
  · nlinarith [mul_nonneg hT0 (norm_nonneg ξ)]

omit [DecidableEq I] in
private theorem sampled_test_jet
    (r d : ℕ) {T B : ℝ} (hT : 1 ≤ T) (hB : 0 ≤ B)
    {m : E → I → ℝ} {R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)}
    {p : E × (I → ℝ)} (hm : JetAt r m p.1 T) (hR : JetAt r R p.1 T)
    {f : E × (I → ℝ) → ℝ}
    (hf : ∀ z, JetAt r f (p.1, z) (B * (1 + ‖z‖) ^ d))
    (i : I) (θ : ℝ) (ξ : EuclideanSpace ℝ I) {ω : ℝ} (hω : ‖ω‖ ≤ 1) :
    JetAt r (fun y : E × (I → ℝ) =>
      ω * ((R y.1 ξ) i * f (y.1, gaussianAngle (m y.1) y.2 (R y.1 ξ) θ))) p
      (2 ^ r * r.factorial * B * (8 * T) ^ (d + r + 1) *
        (1 + ‖p.2‖) ^ d * (1 + ‖ξ‖) ^ (d + r + 1)) := by
  let V := 8 * T * (1 + ‖ξ‖)
  let arg := fun y : E × (I → ℝ) => (y.1, gaussianAngle (m y.1) y.2 (R y.1 ξ) θ)
  have hT0 := zero_le_one.trans hT
  have hV : 1 ≤ V := by
    dsimp [V]
    nlinarith [mul_nonneg hT0 (norm_nonneg ξ)]
  have hcenter : JetAt r (fun y => arg y - arg p) p V :=
    sampled_argument_jet r hT hm hR θ ξ
  have hmval : ‖m p.1‖ ≤ T := by simpa using hm.norm_le 0 (Nat.zero_le _)
  have hn := sampled_noise_jet r hR ξ
  have hnval : ‖R p.1 ξ‖ ≤ T * ‖ξ‖ := by simpa using hn.norm_le 0 (Nat.zero_le _)
  have harg : 1 + ‖(arg p).2‖ ≤ V * (1 + ‖p.2‖) := by
    calc
      _ ≤ 1 + 2 * T + ‖p.2‖ + T * ‖ξ‖ := by
        dsimp [arg]
        linarith only [angle_add_bound (m p.1) p.2 (R p.1 ξ) θ, hmval, hnval]
      _ ≤ V + V * ‖p.2‖ := by
        have hbase : 1 + 2 * T + T * ‖ξ‖ ≤ V := by
          dsimp [V]
          nlinarith [mul_nonneg hT0 (norm_nonneg ξ)]
        linarith only [hbase, mul_le_mul_of_nonneg_right hV (norm_nonneg p.2)]
      _ = _ := by ring
  let N := B * (V * (1 + ‖p.2‖)) ^ d
  have hf' : JetAt r f (arg p) N := (hf (arg p).2).mono
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) harg d) hB)
  have htrans : JetAt r (fun u => f (arg p + u)) (arg p - arg p) N := by
    let L := ContinuousLinearMap.id ℝ (E × (I → ℝ))
    have h := JetAt.affine L (arg p) (x := arg p - arg p)
      (by simpa [L] using hf' : JetAt r f (arg p + L (arg p - arg p)) N)
    simpa [L, max_eq_left ContinuousLinearMap.norm_id_le] using h
  have hcomp := hcenter.comp htrans
  rw [max_eq_right hV] at hcomp
  have hcomp' : JetAt r (fun y => f (arg y)) p (r.factorial * N * V ^ r) := by
    convert hcomp using 1
    funext y
    change f (arg y) = f (arg p + (arg y - arg p))
    congr 1
    abel
  let L : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa [L] using norm_le_pi_norm x i
  have hcoord : JetAt r (fun y => (R y.1 ξ) i) p V := by
    refine (hn.map L).mono ((mul_le_of_le_one_left (by positivity) hL).trans ?_)
    dsimp [V]
    nlinarith [mul_nonneg hT0 (norm_nonneg ξ)]
  refine ((hcoord.mul hcomp').smul ω).mono ?_
  calc
    _ ≤ 2 ^ r * V * (r.factorial * N * V ^ r) :=
      mul_le_of_le_one_left (by positivity) hω
    _ = _ := by
      dsimp [N, V]
      simp only [pow_add, mul_pow, pow_succ]
      ring

private def angles : Measure ℝ := volume.restrict (Ioc 0 (Real.pi / 2))

private local instance : IsFiniteMeasure angles := by
  unfold angles
  infer_instance

private def sampleLaw (I : Type*) [Fintype I] : Measure (ℝ × EuclideanSpace ℝ I) :=
  angles.prod (stdGaussian (EuclideanSpace ℝ I))

private theorem sample_moment (q : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I : Type*} [Fintype I],
      Integrable (fun p : ℝ × EuclideanSpace ℝ I => (1 + ‖p.2‖) ^ q) (sampleLaw I) ∧
      (∫ p : ℝ × EuclideanSpace ℝ I, (1 + ‖p.2‖) ^ q ∂sampleLaw I) ≤
        K * (1 + (Fintype.card I : ℝ)) ^ q := by
  obtain ⟨K, hK, h⟩ := GaussianPolynomialMoment.proof q
  refine ⟨(Real.pi / 2) * K * 2 ^ q, by positivity, ?_⟩
  intro I _
  classical
  have hm := h (1 : Matrix I I ℝ) 1 Matrix.PosSemidef.one zero_le_one (by simp)
  rw [multivariateGaussian_zero_one] at hm
  refine ⟨hm.1.comp_snd angles, ?_⟩
  rw [sampleLaw, integral_fun_snd (fun x : EuclideanSpace ℝ I => (1 + ‖x‖) ^ q),
    angles, measureReal_restrict_apply_univ,
    measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul, Real.sqrt_one, one_add_one_eq_two] at hm ⊢
  calc
    _ ≤ (Real.pi / 2) * (K * (1 + (Fintype.card I : ℝ)) ^ q * 2 ^ q) :=
      mul_le_mul_of_nonneg_left hm.2 (by positivity)
    _ = _ := by ring

private def sampledTest (ω : ℝ → ℝ) (m : E → I → ℝ)
    (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) (f : E × (I → ℝ) → ℝ) (i : I)
    (p : E × (I → ℝ)) (q : ℝ × EuclideanSpace ℝ I) : ℝ :=
  ω q.1 * ((R p.1 q.2) i * f (p.1, gaussianAngle (m p.1) p.2 (R p.1 q.2) q.1))

omit [DecidableEq I] in
private theorem slice_continuous (r d : ℕ) {B : ℝ} {f : E × (I → ℝ) → ℝ} {w : E}
    (hf : ∀ z, JetAt r f (w, z) (B * (1 + ‖z‖) ^ d)) :
    Continuous (fun z => f (w, z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (hf z).smooth.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt

omit [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem sampledTest_continuous (ω : ℝ → ℝ) (hω : Continuous ω)
    (m : E → I → ℝ) (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ))
    (f : E × (I → ℝ) → ℝ) (i : I) (p : E × (I → ℝ))
    (hf : Continuous (fun z => f (p.1, z))) :
    Continuous (sampledTest ω m R f i p) := by
  have hnoise : Continuous (fun q : ℝ × EuclideanSpace ℝ I => R p.1 q.2) :=
    (R p.1).continuous.comp continuous_snd
  have harg : Continuous (fun q : ℝ × EuclideanSpace ℝ I =>
      gaussianAngle (m p.1) p.2 (R p.1 q.2) q.1) :=
    (angle_joint_continuous (m p.1) p.2).comp (continuous_fst.prodMk hnoise)
  exact (hω.comp continuous_fst).mul
    (((continuous_apply i).comp hnoise).mul (hf.comp harg))

variable [FiniteDimensional ℝ E]

omit [DecidableEq I] [FiniteDimensional ℝ E] in
private theorem sampledTest_integrable
    (r d : ℕ) {T B : ℝ} (hT : 1 ≤ T) (hB : 0 ≤ B)
    {m : E → I → ℝ} {R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)}
    {p : E × (I → ℝ)} (hm : JetAt r m p.1 T) (hR : JetAt r R p.1 T)
    {f : E × (I → ℝ) → ℝ}
    (hf : ∀ z, JetAt r f (p.1, z) (B * (1 + ‖z‖) ^ d))
    (i : I) (ω : ℝ → ℝ) (hωc : Continuous ω) (hω : ∀ θ, ‖ω θ‖ ≤ 1)
    (hMom : Integrable (fun q : ℝ × EuclideanSpace ℝ I => (1 + ‖q.2‖) ^ (d + r + 1))
      (sampleLaw I)) :
    Integrable (sampledTest ω m R f i p) (sampleLaw I) := by
  refine (hMom.const_mul
    (2 ^ r * r.factorial * B * (8 * T) ^ (d + r + 1) * (1 + ‖p.2‖) ^ d)).mono'
    (sampledTest_continuous ω hωc m R f i p (slice_continuous r d hf)).aestronglyMeasurable ?_
  exact ae_of_all _ fun q => by
    simpa only [sampledTest, norm_iteratedFDeriv_zero] using
      (sampled_test_jet r d hT hB hm hR hf i q.1 q.2 (hω q.1)).norm_le 0 (Nat.zero_le _)

omit [DecidableEq I] in
private theorem sampled_average_growth (r d : ℕ) {T B : ℝ} (hT : 1 ≤ T) (hB : 0 ≤ B)
    {S : Set E} (hS : IsOpen S)
    {m : E → I → ℝ} {R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)}
    (hm : ∀ w ∈ S, JetAt r m w T) (hR : ∀ w ∈ S, JetAt r R w T)
    {f : E × (I → ℝ) → ℝ} (hf : ∀ w ∈ S, ∀ z, JetAt r f (w, z) (B * (1 + ‖z‖) ^ d))
    (i : I) (ω : ℝ → ℝ) (hωc : Continuous ω) (hω : ∀ θ, ‖ω θ‖ ≤ 1)
    {p : E × (I → ℝ)} (hp : p.1 ∈ S)
    (hMom : Integrable (fun q : ℝ × EuclideanSpace ℝ I => (1 + ‖q.2‖) ^ (d + r + 1))
      (sampleLaw I)) :
    JetAt r (fun y => ∫ q, sampledTest ω m R f i y q ∂sampleLaw I) p
      (2 ^ r * r.factorial * B * (8 * T) ^ (d + r + 1) * (1 + ‖p.2‖) ^ d *
        ∫ q : ℝ × EuclideanSpace ℝ I, (1 + ‖q.2‖) ^ (d + r + 1) ∂sampleLaw I) := by
  let H := fun y : E × (I → ℝ) =>
    2 ^ r * r.factorial * B * (8 * T) ^ (d + r + 1) * (1 + ‖y.2‖) ^ d
  let U := (Prod.fst : E × (I → ℝ) → E) ⁻¹' S
  have hU : IsOpen U := hS.preimage continuous_fst
  exact integral_jet_le_of_growth (sampleLaw I) r (sampledTest ω m R f i) H
    (fun q => (1 + ‖q.2‖) ^ (d + r + 1)) hU (by dsimp [H]; fun_prop)
    hMom (fun _ => by positivity)
    (fun y hy => (sampledTest_continuous ω hωc m R f i y
      (slice_continuous r d (hf y.1 hy))).aestronglyMeasurable)
    (fun y hy q => sampled_test_jet r d hT hB (hm y.1 hy) (hR y.1 hy)
      (hf y.1 hy) i q.1 q.2 (hω q.1)) hp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem sampled_gaussianG0_eq (P : Matrix I I ℝ) (m : E → I → ℝ)
    (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ))
    (f : E × (I → ℝ) → ℝ) (i : I) (p : E × (I → ℝ))
    (hLaw : (stdGaussian (EuclideanSpace ℝ I)).map (R p.1) = gaussianCoords 0 P)
    (hf : Continuous (fun z => f (p.1, z)))
    (hi : Integrable (sampledTest (fun _ => 1) m R f i p) (sampleLaw I)) :
    gaussianG0 P (m p.1) (fun z => f (p.1, z)) p.2 i =
      ∫ q, sampledTest (fun _ => 1) m R f i p q ∂sampleLaw I := by
  rw [sampleLaw, integral_prod _ hi]
  unfold gaussianG0 angles
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [sampledTest, one_mul]
  rw [← hLaw, integral_map (R p.1).continuous.measurable.aemeasurable]
  exact ((continuous_apply i).mul (hf.comp
    ((angle_joint_continuous (m p.1) p.2).comp
      (continuous_const.prodMk continuous_id)))).aestronglyMeasurable

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem sampled_gaussianG1_eq (P : Matrix I I ℝ) (m : E → I → ℝ)
    (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ))
    (f : E × (I → ℝ) → I → ℝ) (i j : I) (p : E × (I → ℝ))
    (hLaw : (stdGaussian (EuclideanSpace ℝ I)).map (R p.1) = gaussianCoords 0 P)
    (hf : ∀ k, Continuous (fun z => f (p.1, z) k))
    (hi : Integrable (sampledTest Real.cos m R (fun y => f y j) i p) (sampleLaw I))
    (hj : Integrable (sampledTest Real.cos m R (fun y => f y i) j p) (sampleLaw I)) :
    gaussianG1 P (m p.1) (fun z => f (p.1, z)) p.2 i j =
      (∫ q, sampledTest Real.cos m R (fun y => f y j) i p q ∂sampleLaw I) -
      (∫ q, sampledTest Real.cos m R (fun y => f y i) j p q ∂sampleLaw I) := by
  rw [← integral_sub hi hj]
  change _ = ∫ q, (sampledTest Real.cos m R (fun y => f y j) i p -
    sampledTest Real.cos m R (fun y => f y i) j p) q ∂sampleLaw I
  rw [sampleLaw, integral_prod _ (hi.sub hj)]
  unfold gaussianG1 angles
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  let H := fun ζ : I → ℝ => wedgeCoeffs ζ (f (p.1, gaussianAngle (m p.1) p.2 ζ θ)) i j
  have ha : Continuous (fun ζ => gaussianAngle (m p.1) p.2 ζ θ) :=
    (angle_joint_continuous (m p.1) p.2).comp (continuous_const.prodMk continuous_id)
  have hH : Continuous H :=
    ((continuous_apply i).mul ((hf j).comp ha)).sub
      ((continuous_apply j).mul ((hf i).comp ha))
  change Real.cos θ * (∫ ζ, H ζ ∂gaussianCoords 0 P) = _
  rw [← hLaw, integral_map (R p.1).continuous.measurable.aemeasurable
    hH.aestronglyMeasurable, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by simp only [sampledTest, Pi.sub_apply, H, wedgeCoeffs]; ring

private theorem sampled_uniform_growth (A : ℝ) (D M r d : ℕ) (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (s B : ℝ) (S : Set E) (m : E → I → ℝ)
      (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) (f : E × (I → ℝ) → ℝ),
      1 ≤ s → 0 ≤ B → IsOpen S → (Fintype.card I : ℝ) ≤ A * s ^ D →
      (∀ w ∈ S, JetAt r m w (A * s ^ M)) → (∀ w ∈ S, JetAt r R w (A * s ^ M)) →
      (∀ w ∈ S, ∀ z, JetAt r f (w, z) (B * (1 + ‖z‖) ^ d)) →
      ∀ (ω : ℝ → ℝ), Continuous ω → (∀ θ, ‖ω θ‖ ≤ 1) → ∀ (i : I) (p : E × (I → ℝ)),
        p.1 ∈ S →
        Integrable (sampledTest ω m R f i p) (sampleLaw I) ∧
        JetAt r (fun y => ∫ q, sampledTest ω m R f i y q ∂sampleLaw I) p
          (K * B * s ^ ((M + D) * (d + r + 1)) * (1 + ‖p.2‖) ^ d) := by
  let q := d + r + 1
  obtain ⟨N, hN, hMom⟩ := sample_moment q
  refine ⟨2 ^ r * r.factorial * (8 * A) ^ q * N * (1 + A) ^ q, by positivity, ?_⟩
  intro I E _ _ _ _ s B S m R f hs hB hS hcard hm hR hf ω hωc hω i p hp
  have hA0 := zero_le_one.trans hA
  have hT : 1 ≤ A * s ^ M := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hs)
  have hcard' : 1 + (Fintype.card I : ℝ) ≤ (1 + A) * s ^ D := by
    rw [add_mul, one_mul]
    linarith only [hcard, (one_le_pow₀ hs : 1 ≤ s ^ D)]
  have hMoment := hMom (I := I)
  refine ⟨sampledTest_integrable r d hT hB (hm p.1 hp) (hR p.1 hp)
    (hf p.1 hp) i ω hωc hω hMoment.1, ?_⟩
  refine (sampled_average_growth r d hT hB hS hm hR hf i ω hωc hω hp hMoment.1).mono ?_
  calc
    _ ≤ 2 ^ r * r.factorial * B * (8 * (A * s ^ M)) ^ q * (1 + ‖p.2‖) ^ d *
        (N * ((1 + A) * s ^ D) ^ q) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hMoment.2.trans (by gcongr)
    _ = _ := by
      rw [← mul_assoc (8 : ℝ) A, mul_pow (8 * A) (s ^ M), mul_pow (1 + A) (s ^ D),
        Nat.add_mul M D q, pow_add s (M * q) (D * q), pow_mul s M q, pow_mul s D q]
      ring

/-- Joint parameter growth of the scalar angle operator with a smooth sampled covariance factor. -/
theorem gaussianG0_param_growth (A : ℝ) (D M r d : ℕ) (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I E : Type*} [Fintype I] [DecidableEq I]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (s B : ℝ) (S : Set E) (P : E → Matrix I I ℝ) (m : E → I → ℝ)
      (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) (f : E × (I → ℝ) → ℝ),
      1 ≤ s → 0 ≤ B → IsOpen S → (Fintype.card I : ℝ) ≤ A * s ^ D →
      (∀ w ∈ S, (stdGaussian (EuclideanSpace ℝ I)).map (R w) = gaussianCoords 0 (P w)) →
      (∀ w ∈ S, JetAt r m w (A * s ^ M)) → (∀ w ∈ S, JetAt r R w (A * s ^ M)) →
      (∀ w ∈ S, ∀ z, JetAt r f (w, z) (B * (1 + ‖z‖) ^ d)) →
      ∀ (i : I) (p : E × (I → ℝ)), p.1 ∈ S →
        JetAt r (fun y => gaussianG0 (P y.1) (m y.1) (fun z => f (y.1, z)) y.2 i) p
          (K * B * s ^ ((M + D) * (d + r + 1)) * (1 + ‖p.2‖) ^ d) := by
  obtain ⟨K, hK, hg⟩ := sampled_uniform_growth A D M r d hA
  refine ⟨K, hK, ?_⟩
  intro I E _ _ _ _ _ s B S P m R f hs hB hS hcard hLaw hm hR hf i p hp
  have hh := hg s B S m R f hs hB hS hcard hm hR hf (fun _ => 1) continuous_const
    (by simp) i
  refine (hh p hp).2.congr ?_
  filter_upwards [(hS.preimage continuous_fst).mem_nhds hp] with y hy
  exact sampled_gaussianG0_eq (P y.1) m R f i y (hLaw y.1 hy)
    (slice_continuous r d (hf y.1 hy)) (hh y hy).1

/-- Joint parameter growth of the wedge angle operator with a smooth sampled covariance factor. -/
theorem gaussianG1_param_growth (A : ℝ) (D M r d : ℕ) (hA : 1 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I E : Type*} [Fintype I] [DecidableEq I]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (s B : ℝ) (S : Set E) (P : E → Matrix I I ℝ) (m : E → I → ℝ)
      (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) (f : E × (I → ℝ) → I → ℝ),
      1 ≤ s → 0 ≤ B → IsOpen S → (Fintype.card I : ℝ) ≤ A * s ^ D →
      (∀ w ∈ S, (stdGaussian (EuclideanSpace ℝ I)).map (R w) = gaussianCoords 0 (P w)) →
      (∀ w ∈ S, JetAt r m w (A * s ^ M)) → (∀ w ∈ S, JetAt r R w (A * s ^ M)) →
      (∀ j w, w ∈ S → ∀ z, JetAt r (fun y => f y j) (w, z) (B * (1 + ‖z‖) ^ d)) →
      ∀ (i j : I) (p : E × (I → ℝ)), p.1 ∈ S →
        JetAt r (fun y => gaussianG1 (P y.1) (m y.1) (fun z => f (y.1, z)) y.2 i j) p
          (K * B * s ^ ((M + D) * (d + r + 1)) * (1 + ‖p.2‖) ^ d) := by
  obtain ⟨K, hK, hg⟩ := sampled_uniform_growth A D M r d hA
  refine ⟨2 * K, by positivity, ?_⟩
  intro I E _ _ _ _ _ s B S P m R f hs hB hS hcard hLaw hm hR hf i j p hp
  have hh (i j : I) := hg s B S m R (fun y => f y j) hs hB hS hcard hm hR (hf j)
    Real.cos Real.continuous_cos Real.abs_cos_le_one i
  have hjet := ((hh i j p hp).2.sub (hh j i p hp).2).mono
    (show _ ≤ (2 * K) * B * s ^ ((M + D) * (d + r + 1)) * (1 + ‖p.2‖) ^ d by linarith)
  refine hjet.congr ?_
  filter_upwards [(hS.preimage continuous_fst).mem_nhds hp] with y hy
  exact sampled_gaussianG1_eq (P y.1) m R f i j y (hLaw y.1 hy)
    (fun k => slice_continuous r d (hf k y.1 hy)) (hh i j y hy).1 (hh j i y hy).1

private theorem closed_box_geometry {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set V} (hS : IsClosed S) (hc : Convex ℝ S) (hne : (interior S).Nonempty)
    {Z : ℝ} (hZ : 0 < Z) :
    let U := S ×ˢ closedBall (0 : W) Z
    IsClosed U ∧ Convex ℝ U ∧ (interior U).Nonempty := by
  refine ⟨hS.prod isClosed_closedBall, hc.prod (convex_closedBall _ _), ?_⟩
  rw [interior_prod_eq]
  obtain ⟨w, hw⟩ := hne
  exact ⟨(w, 0), hw, interior_mono ball_subset_closedBall
    (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hZ)⟩

end

end SigmaModel.Tools
