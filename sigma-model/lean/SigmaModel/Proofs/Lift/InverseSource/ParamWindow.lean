module

public import SigmaModel.Proofs.Lift.InverseSource.WindowJets
public import SigmaModel.Proofs.Lift.InverseSource.SampleTail
public import SigmaModel.Proofs.Tools.Jet.Integral

/-!
# Parameter-dependent scalar Gaussian window

The transfer of a source jet from the larger window in L3973–L3979
is used in L4036–L4039. Parameter derivatives are taken under the fixed
standard Gaussian sample and retain the small local bound.
-/

public section

open MeasureTheory ProbabilityTheory Set Metric
open scoped Matrix ENNReal
namespace SigmaModel.LiftInverseSource

open Bg Bg.Homotopy LiftFlatScore

noncomputable section

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

private def angles : Measure ℝ := volume.restrict (Ioc 0 (Real.pi / 2))

private local instance : IsFiniteMeasure angles := by
  unfold angles
  infer_instance

private def samples (I : Type*) [Fintype I] : Measure (ℝ × EuclideanSpace ℝ I) :=
  angles.prod (stdGaussian (EuclideanSpace ℝ I))

private theorem angle_bound (m z ζ : I → ℝ) (θ : ℝ) :
    ‖gaussianAngle m z ζ θ‖ ≤ 2 * ‖m‖ + ‖z‖ + ‖ζ‖ := by
  rw [angle_eq]
  have hc : ‖Real.cos θ • (z - m)‖ ≤ ‖z‖ + ‖m‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ)).trans
      (norm_sub_le _ _)
  have hs : ‖Real.sin θ • ζ‖ ≤ ‖ζ‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one θ)
  linarith [norm_add_le (m + Real.cos θ • (z - m)) (Real.sin θ • ζ),
    norm_add_le m (Real.cos θ • (z - m))]

private theorem sample_moment (q : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I : Type*} [Fintype I],
      Integrable (fun ξ : EuclideanSpace ℝ I => (1 + ‖ξ‖) ^ q)
        (stdGaussian (EuclideanSpace ℝ I)) ∧
      (∫ ξ : EuclideanSpace ℝ I, (1 + ‖ξ‖) ^ q ∂stdGaussian _) ≤
        K * (1 + (Fintype.card I : ℝ)) ^ q := by
  obtain ⟨K, hK, h⟩ := GaussianPolynomialMoment.proof q
  refine ⟨K * 2 ^ q, by positivity, ?_⟩
  intro J _
  classical
  have hm := h (1 : Matrix J J ℝ) 1 Matrix.PosSemidef.one zero_le_one (by simp)
  rw [multivariateGaussian_zero_one] at hm
  simpa only [Real.sqrt_one, one_add_one_eq_two, mul_assoc, mul_left_comm, mul_comm] using hm

private def test (m : E → I → ℝ)
    (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) (f : E × (I → ℝ) → ℝ)
    (i : I) (p : E × (I → ℝ)) (q : ℝ × EuclideanSpace ℝ I) : ℝ :=
  (R p.1 q.2) i * f (p.1, gaussianAngle (m p.1) p.2 (R p.1 q.2) q.1)

omit [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem test_continuous
    (m : E → I → ℝ) (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ))
    (f : E × (I → ℝ) → ℝ) (i : I) (p : E × (I → ℝ))
    (hf : Continuous (fun z => f (p.1, z))) :
    Continuous (test m R f i p) := by
  have hnoise : Continuous (fun q : ℝ × EuclideanSpace ℝ I => R p.1 q.2) :=
    (R p.1).continuous.comp continuous_snd
  have harg : Continuous (fun q : ℝ × EuclideanSpace ℝ I =>
      gaussianAngle (m p.1) p.2 (R p.1 q.2) q.1) :=
    (angle_joint_continuous (m p.1) p.2).comp (continuous_fst.prodMk hnoise)
  exact ((continuous_apply i).comp hnoise).mul (hf.comp harg)

private theorem slice_cont {r : ℕ} {B : ℝ} {d : ℕ}
    {f : E × (I → ℝ) → ℝ} {w : E}
    (hf : ∀ z, JetAt r f (w, z) (B * (1 + ‖z‖) ^ d)) :
    Continuous (fun z => f (w, z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (hf z).smooth.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt

private theorem test_global_jet (r d : ℕ) {T B : ℝ} (hT : 1 ≤ T)
    (hB : 0 ≤ B) {m : E → I → ℝ}
    {R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)}
    {p : E × (I → ℝ)} (hp : ‖p‖ ≤ T)
    (hm : JetAt r m p.1 T) (hR : JetAt r R p.1 T)
    {f : E × (I → ℝ) → ℝ} (hf : ∀ z, JetAt r f (p.1, z) (B * (1 + ‖z‖) ^ d))
    (i : I) (q : ℝ × EuclideanSpace ℝ I) :
    JetAt r (fun y => test m R f i y q) p
      (2 ^ r * r.factorial * B * (8 * T) ^ (d + r + 1) *
        (1 + ‖q.2‖) ^ (d + r + 1)) := by
  have hmval : ‖m p.1‖ ≤ T := by simpa using hm.norm_le 0 (Nat.zero_le _)
  have hRval : ‖R p.1‖ ≤ T := by simpa using hR.norm_le 0 (Nat.zero_le _)
  have hn : ‖R p.1 q.2‖ ≤ T * ‖q.2‖ :=
    ((R p.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right hRval (norm_nonneg _))
  have hz : ‖p.2‖ ≤ T := (norm_snd_le p).trans hp
  let z := gaussianAngle (m p.1) p.2 (R p.1 q.2) q.1
  have ha : 1 + ‖z‖ ≤ 8 * T * (1 + ‖q.2‖) := by
    have h := angle_bound (m p.1) p.2 (R p.1 q.2) q.1
    change ‖z‖ ≤ _ at h
    nlinarith [mul_nonneg (zero_le_one.trans hT) (norm_nonneg q.2)]
  have h := sampled_local_jet r hT hp hm hR i q.1 q.2 (hf z)
  refine h.mono ?_
  calc
    _ ≤ 2 ^ r * r.factorial * (B * (8 * T * (1 + ‖q.2‖)) ^ d) *
        (8 * T * (1 + ‖q.2‖)) ^ (r + 1) := by gcongr
    _ = _ := by simp only [mul_pow, pow_add]; ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem test_gaussian_eq [DecidableEq I]
    (P : Matrix I I ℝ) (m : E → I → ℝ)
    (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ))
    (f : E × (I → ℝ) → ℝ) (i : I) (p : E × (I → ℝ))
    (hLaw : (stdGaussian (EuclideanSpace ℝ I)).map (R p.1) = gaussianCoords 0 P)
    (hf : Continuous (fun z => f (p.1, z)))
    (hi : Integrable (test m R f i p) (samples I)) :
    gaussianG0 P (m p.1) (fun z => f (p.1, z)) p.2 i =
      ∫ q, test m R f i p q ∂samples I := by
  rw [samples, integral_prod _ hi]
  unfold gaussianG0 angles
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  dsimp only [test]
  rw [← hLaw, integral_map (R p.1).continuous.measurable.aemeasurable]
  exact ((continuous_apply i).mul (hf.comp
    ((angle_joint_continuous (m p.1) p.2).comp
      (continuous_const.prodMk continuous_id)))).aestronglyMeasurable

/-- A small source jet on a larger input box transfers through the angle
operator, with joint parameter and input derivatives. The tail is suppressed
at the rate of a coordinate Gaussian, even though the derivatives may involve
the Euclidean norm of the entire standard sample. -/
theorem gaussianG0_param_window (r d : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I : Type} {E : Type*} [Fintype I] [DecidableEq I]
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (T B η Z t : ℝ) (S : Set E) (P : E → Matrix I I ℝ) (m : E → I → ℝ)
      (R : E → EuclideanSpace ℝ I →L[ℝ] (I → ℝ)) (f : E × (I → ℝ) → ℝ)
      (p : E × (I → ℝ)), 1 ≤ T → 0 ≤ B → 0 ≤ η → 0 ≤ t → IsOpen S →
      p.1 ∈ S → ‖p‖ < T → (P p.1).PosSemidef → (∀ i, P p.1 i i ≤ C) →
      2 * ‖m p.1‖ + ‖p.2‖ + t ≤ Z →
      (∀ w ∈ S, (stdGaussian (EuclideanSpace ℝ I)).map (R w) = gaussianCoords 0 (P w)) →
      (∀ w ∈ S, JetAt r m w T) → (∀ w ∈ S, JetAt r R w T) →
      (∀ w ∈ S, ∀ z, JetAt r f (w, z) (B * (1 + ‖z‖) ^ d)) →
      (∀ z, ‖z‖ ≤ Z → JetAt r f (p.1, z) η) →
      ∀ i, JetAt r (fun y => gaussianG0 (P y.1) (m y.1) (fun z => f (y.1, z)) y.2 i) p
        (K * T ^ (d + r + 1) * (1 + (Fintype.card I : ℝ)) ^ (2 * (d + r + 1)) *
          (η + B * Real.exp (-(t ^ 2) / (4 * C)))) := by
  let q := d + r + 1
  obtain ⟨N, hN, hMom⟩ := sample_moment q
  obtain ⟨M, hM, hTail⟩ := transformed_sample_tail q C hC
  let K := (Real.pi / 2) * (2 ^ r * r.factorial * 8 ^ q) * (N + M + 2)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro I E _ _ _ _ _ T B η Z t S P m R f p hT hB hη ht hS hp hpT hP hdiag hroom
    hLaw hm hR hf hsmall i
  let μ := stdGaussian (EuclideanSpace ℝ I)
  let D : Set (EuclideanSpace ℝ I) := {ξ | t < ‖R p.1 ξ‖}
  let W (ξ : EuclideanSpace ℝ I) := (1 + ‖ξ‖) ^ q
  let A := 2 ^ r * r.factorial * (8 * T) ^ q
  let U := (Prod.fst : E × (I → ℝ) → E) ⁻¹' S ∩ ball 0 T
  have hU : IsOpen U := (hS.preimage continuous_fst).inter isOpen_ball
  have hpU : p ∈ U := ⟨hp, by simpa [mem_ball, dist_eq_norm] using hpT⟩
  have hD : MeasurableSet D :=
    measurableSet_lt measurable_const (R p.1).continuous.norm.measurable
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hW : Integrable W μ := (hMom (I := I)).1
  have hWD : Integrable (D.indicator W) μ := hW.indicator hD
  let major (ξ : EuclideanSpace ℝ I) := A * (η * W ξ + B * D.indicator W ξ)
  have hmajor : Integrable major μ := ((hW.const_mul η).add (hWD.const_mul B)).const_mul A
  have hglobal (y : E × (I → ℝ)) (hy : y ∈ U) (a : ℝ × EuclideanSpace ℝ I) :
      JetAt r (fun z => test m R f i z a) y (A * B * W a.2) := by
    have hyT : ‖y‖ ≤ T := le_of_lt (by simpa [mem_ball, dist_eq_norm] using hy.2)
    refine (test_global_jet r d hT hB hyT (hm y.1 hy.1) (hR y.1 hy.1)
      (hf y.1 hy.1) i a).mono ?_
    dsimp [A, W, q]
    ring_nf
    exact le_rfl
  have hlocal (a : ℝ × EuclideanSpace ℝ I) :
      JetAt r (fun z => test m R f i z a) p (major a.2) := by
    by_cases ha : a.2 ∈ D
    · refine (hglobal p hpU a).mono ?_
      simp only [major, Set.indicator_of_mem ha]
      have hW0 : 0 ≤ W a.2 := by dsimp [W]; positivity
      nlinarith [mul_nonneg hA (mul_nonneg hη hW0)]
    · have hnoise : ‖R p.1 a.2‖ ≤ t := le_of_not_gt ha
      have hz : ‖gaussianAngle (m p.1) p.2 (R p.1 a.2) a.1‖ ≤ Z :=
        (angle_bound _ _ _ _).trans (by linarith)
      have h := sampled_local_jet r hT hpT.le (hm p.1 hp) (hR p.1 hp) i a.1 a.2
        (hsmall _ hz)
      refine h.mono ?_
      simp only [major, Set.indicator_of_notMem ha, mul_zero, add_zero]
      dsimp only [A, W]
      have hbase : 1 ≤ 8 * T * (1 + ‖a.2‖) := by nlinarith [norm_nonneg a.2]
      calc
        _ ≤ 2 ^ r * r.factorial * η * (8 * T * (1 + ‖a.2‖)) ^ q := by
          gcongr
          dsimp [q]
          omega
        _ = _ := by rw [mul_pow]; ring
  have hI (y : E × (I → ℝ)) (hy : y ∈ U) :
      Integrable (test m R f i y) (samples I) := by
    refine ((hW.const_mul (A * B)).comp_snd angles).mono'
      (test_continuous m R f i y (slice_cont (hf y.1 hy.1))).aestronglyMeasurable ?_
    exact ae_of_all _ fun a => by
      simpa only [norm_iteratedFDeriv_zero] using (hglobal y hy a).norm_le 0 (Nat.zero_le _)
  have hj := Tools.jetAt_integral_of_measurable_of_bound_at hU hpU
    ((hW.const_mul (A * B)).comp_snd angles) (hmajor.comp_snd angles)
    (fun y hy => (hI y hy).aestronglyMeasurable)
    (ae_of_all _ fun a y hy => hglobal y hy a)
    (ae_of_all _ fun a j hj => (hlocal a).norm_le j hj)
  refine (hj.congr ?_).mono ?_
  · filter_upwards [hU.mem_nhds hpU] with y hy
    exact test_gaussian_eq (P y.1) m R f i y (hLaw y.1 hy.1)
      (slice_cont (hf y.1 hy.1)) (hI y hy)
  · rw [integral_fun_snd major, angles, measureReal_restrict_apply_univ,
      measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
    simp only [smul_eq_mul, major, integral_const_mul, integral_add (hW.const_mul η)
      (hWD.const_mul B), integral_indicator hD]
    have htW : (∫ ξ in D, W ξ ∂μ) ≤
        (M * (1 + (Fintype.card I : ℝ)) ^ (2 * q) + 2 * Fintype.card I) *
          Real.exp (-(t ^ 2) / (4 * C)) := hTail (P p.1) (R p.1) t hP hdiag ht (hLaw p.1 hp)
    have hW' : (∫ ξ, W ξ ∂μ) ≤ N * (1 + (Fintype.card I : ℝ)) ^ q := (hMom (I := I)).2
    let n := 1 + (Fintype.card I : ℝ)
    have hn : 1 ≤ n := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hq : 1 ≤ 2 * q := by dsimp [q]; omega
    have hcard : (Fintype.card I : ℝ) ≤ n ^ (2 * q) :=
      (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hn (by omega))
    have hpow : n ^ q ≤ n ^ (2 * q) := pow_le_pow_right₀ hn (by omega)
    calc
      _ ≤ (Real.pi / 2) * (A * (η * (N * n ^ (2 * q)) +
          B * ((M + 2) * n ^ (2 * q) * Real.exp (-(t ^ 2) / (4 * C))))) := by
        gcongr
        · exact hW'.trans (by dsimp [n] at hpow ⊢; gcongr)
        · refine htW.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
          rw [add_mul]
          change M * n ^ (2 * q) + 2 * (Fintype.card I : ℝ) ≤
            M * n ^ (2 * q) + 2 * n ^ (2 * q)
          linarith
      _ ≤ _ := by
        dsimp [K, A]
        change _ ≤ (Real.pi / 2) * (2 ^ r * r.factorial * 8 ^ q) * (N + M + 2) *
          T ^ q * n ^ (2 * q) * (η + B * Real.exp (-(t ^ 2) / (4 * C)))
        rw [mul_pow]
        have hN0 := hN.le
        have hM0 := hM.le
        nlinarith only [mul_nonneg (by positivity : 0 ≤
          (Real.pi / 2) * 2 ^ r * r.factorial * 8 ^ q * T ^ q * n ^ (2 * q))
          (show 0 ≤ (M + 2) * η + N * B * Real.exp (-(t ^ 2) / (4 * C)) by positivity)]

end
end SigmaModel.LiftInverseSource
