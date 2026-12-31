module

public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.AngleIntegral
public import SigmaModel.Proofs.Bg.Gauss.Measure.PolynomialMoment
public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-!
Quantitative polynomial jet bounds for Gaussian angle averages, at L3965–L3967.
Use these estimates to retain the growth degree and derivative order under scalar
and vector angle homotopies, with constants uniform in the coordinate count.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix

namespace SigmaModel.Tools

open Bg Bg.Homotopy LiftFlatScore

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Polynomial moments in the ordinary coordinate sup norm, uniformly in dimension. -/
theorem gaussianCoords_polynomial_moment (q : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (P : Matrix I I ℝ) (C : ℝ), P.PosSemidef → 0 ≤ C →
      (∀ i, P i i ≤ C) →
      (∫ ζ, (1 + ‖ζ‖) ^ q ∂gaussianCoords 0 P) ≤
        M * (1 + (Fintype.card I : ℝ)) ^ q * (1 + Real.sqrt C) ^ q := by
  obtain ⟨M, hM, hMom⟩ := GaussianPolynomialMoment.proof q
  refine ⟨M, hM, ?_⟩
  intro I _ _ P C hP hC hdiag
  have hmeas : Measurable (WithLp.ofLp : EuclideanSpace ℝ I → I → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).continuous.measurable
  rw [gaussianCoords, integral_map hmeas.aemeasurable (by fun_prop)]
  change (∫ x : EuclideanSpace ℝ I, (1 + ‖x.ofLp‖) ^ q ∂multivariateGaussian 0 P) ≤ _
  have hi := (hMom P C hP hC hdiag).1
  have hle (x : EuclideanSpace ℝ I) : (1 + ‖x.ofLp‖) ^ q ≤ (1 + ‖x‖) ^ q :=
    pow_le_pow_left₀ (by positivity)
      (add_le_add_right ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
        (PiLp.norm_apply_le x)) 1) _
  have hc : Continuous (fun x : EuclideanSpace ℝ I => (1 + ‖x.ofLp‖) ^ q) :=
    (continuous_const.add (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).continuous.norm).pow q
  have hi' : Integrable (fun x : EuclideanSpace ℝ I => (1 + ‖x.ofLp‖) ^ q)
      (multivariateGaussian 0 P) :=
    hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle x)
  exact (integral_mono hi' hi hle).trans (hMom P C hP hC hdiag).2

/-- Integrate finite jets dominated by a continuous parameter envelope times an integrable one. -/
theorem integral_jet_le_of_growth {E Ω F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace Ω]
    (μ : Measure Ω) (r : ℕ) (G : E → Ω → F) (H : E → ℝ) (q : Ω → ℝ)
    {S : Set E} (hS : IsOpen S) (hH : Continuous H) (hq : Integrable q μ)
    (hq0 : ∀ p, 0 ≤ q p) (hm : ∀ y ∈ S, AEStronglyMeasurable (G y) μ)
    (hG : ∀ y ∈ S, ∀ p, JetAt r (G · p) y (H y * q p)) {x : E} (hx : x ∈ S) :
    JetAt r (fun y => ∫ p, G y p ∂μ) x (H x * ∫ p, q p ∂μ) := by
  let U := S ∩ H ⁻¹' Iio (H x + 1)
  have hU : IsOpen U := hS.inter (isOpen_Iio.preimage hH)
  have hxU : x ∈ U := ⟨hx, by change H x < H x + 1; linarith⟩
  have hs : ∀ᵐ p ∂μ, ContDiffOn ℝ r (G · p) U :=
    ae_of_all _ fun p y hy => (hG y hy.1 p).smooth.contDiffWithinAt
  have hb : ∀ᵐ p ∂μ, ContDiffOn ℝ r (G · p) U ∧
      ∀ y ∈ U, ∀ j ≤ r, ‖iteratedFDeriv ℝ j (G · p) y‖ ≤ (H x + 1) * q p :=
    hs.mono fun p hp => ⟨hp, fun y hy j hj =>
      ((hG y hy.1 p).norm_le j hj).trans (mul_le_mul_of_nonneg_right (le_of_lt hy.2) (hq0 p))⟩
  have h := ParametricIntegralJet.proof μ r U G ((H x + 1) • q) hU
    (hq.const_mul _) (IteratedFDerivMeasurable.proof μ r U G hU (fun y hy => hm y hy.1) hs) hb
  refine ⟨h.1.contDiffAt (hU.mem_nhds hxU), fun j hj => ?_⟩
  rw [((h.2 x hxU).1 j hj).2]
  calc
    _ ≤ ∫ p, H x * q p ∂μ :=
      norm_integral_le_of_norm_le (hq.const_mul _) (ae_of_all _ fun p => (hG x hx p).norm_le j hj)
    _ = _ := integral_const_mul _ _

private def angles : Measure ℝ := volume.restrict (Ioc 0 (Real.pi / 2))

private local instance : IsFiniteMeasure angles := by
  unfold angles
  infer_instance

omit [DecidableEq I] in
private theorem angle_weight_jet (r d : ℕ) {B : ℝ} (hB : 0 ≤ B)
    {f : (I → ℝ) → ℝ} (hf : ∀ z, JetAt r f z (B * (1 + ‖z‖) ^ d))
    {w : ℝ → (I → ℝ) → ℝ} (hw : ∀ θ ζ, ‖w θ ζ‖ ≤ 1 + ‖ζ‖)
    (m z : I → ℝ) (p : ℝ × (I → ℝ)) :
    JetAt r (fun y => w p.1 p.2 * f (gaussianAngle m y p.2 p.1)) z
      (B * (1 + 2 * ‖m‖) ^ d * (1 + ‖z‖) ^ d * (1 + ‖p.2‖) ^ (d + 1)) := by
  let L : (I → ℝ) →L[ℝ] (I → ℝ) := Real.cos p.1 • ContinuousLinearMap.id ℝ _
  let a := m - Real.cos p.1 • m + Real.sin p.1 • p.2
  have he : (fun y => gaussianAngle m y p.2 p.1) = fun y => a + L y := by
    rw [angle_point_affine]
    rfl
  have hL : ‖L‖ ≤ 1 := by
    dsimp [L]
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le) (norm_nonneg _)).trans
      (by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one p.1)
  have h := (JetAt.affine L a (hf (a + L z))).smul (w p.1 p.2)
  rw [max_eq_left hL, one_pow, mul_one, ← congrFun he z] at h
  have hfun : (fun y => w p.1 p.2 • f (a + L y)) =
      (fun y => w p.1 p.2 * f (gaussianAngle m y p.2 p.1)) := by
    funext y
    rw [congrFun he y, smul_eq_mul]
  rw [hfun] at h
  refine h.mono ?_
  have hg := angle_norm_bound m z p.2 p.1
  calc
    _ ≤ (1 + ‖p.2‖) * (B * ((1 + 2 * ‖m‖) * (1 + ‖z‖) * (1 + ‖p.2‖)) ^ d) :=
      mul_le_mul (hw _ _) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hg d) hB) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, pow_succ]; ring

private theorem angle_weight_integrable (P : Matrix I I ℝ) (m z : I → ℝ)
    (r d : ℕ) {B : ℝ} (hB : 0 ≤ B)
    {f : (I → ℝ) → ℝ} (hf : ∀ z, JetAt r f z (B * (1 + ‖z‖) ^ d))
    {w : ℝ → (I → ℝ) → ℝ} (hwc : Continuous (Function.uncurry w))
    (hw : ∀ θ ζ, ‖w θ ζ‖ ≤ 1 + ‖ζ‖) :
    Integrable (fun p : ℝ × (I → ℝ) => w p.1 p.2 * f (gaussianAngle m z p.2 p.1))
      (angles.prod (gaussianCoords 0 P)) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf y).smooth.continuousAt
  refine (((gaussian_power_integrable 0 P (d + 1)).const_mul
    (B * (1 + 2 * ‖m‖) ^ d * (1 + ‖z‖) ^ d)).comp_snd angles).mono' ?_ ?_
  · exact (hwc.mul (hc.comp (angle_joint_continuous m z))).aestronglyMeasurable
  · exact ae_of_all _ fun p => by
      simpa only [norm_iteratedFDeriv_zero] using
        (angle_weight_jet r d hB hf hw m z p).norm_le 0 (Nat.zero_le _)

/-- A weighted angle average keeps the input polynomial degree and derivative order. -/
theorem angleAverage_jet_growth (P : Matrix I I ℝ) (m : I → ℝ)
    (r d : ℕ) {B : ℝ} (hB : 0 ≤ B)
    {f : (I → ℝ) → ℝ} (hf : ∀ z, JetAt r f z (B * (1 + ‖z‖) ^ d))
    {w : ℝ → (I → ℝ) → ℝ} (hwc : Continuous (Function.uncurry w))
    (hw : ∀ θ ζ, ‖w θ ζ‖ ≤ 1 + ‖ζ‖) (z : I → ℝ) :
    JetAt r (angleAverage P m w f) z
      ((Real.pi / 2) * B * (1 + 2 * ‖m‖) ^ d *
        (∫ ζ, (1 + ‖ζ‖) ^ (d + 1) ∂gaussianCoords 0 P) * (1 + ‖z‖) ^ d) := by
  let ν := gaussianCoords (0 : I → ℝ) P
  let G (y : I → ℝ) (p : ℝ × (I → ℝ)) := w p.1 p.2 * f (gaussianAngle m y p.2 p.1)
  let H (y : I → ℝ) := B * (1 + 2 * ‖m‖) ^ d * (1 + ‖y‖) ^ d
  let q (p : ℝ × (I → ℝ)) := (1 + ‖p.2‖) ^ (d + 1)
  have hq : Integrable (fun ζ : I → ℝ => (1 + ‖ζ‖) ^ (d + 1)) ν :=
    gaussian_power_integrable 0 P _
  have h := integral_jet_le_of_growth (angles.prod ν) r G H q isOpen_univ
    (by dsimp [H]; fun_prop) (hq.comp_snd angles) (fun p => by dsimp [q]; positivity)
    (fun y _ => (angle_weight_integrable P m y r d hB hf hwc hw).aestronglyMeasurable)
    (fun y _ p => angle_weight_jet r d hB hf hw m y p) (mem_univ z)
  have he : (fun y => ∫ p, G y p ∂angles.prod ν) = angleAverage P m w f := by
    funext y
    exact integral_prod _ (angle_weight_integrable P m y r d hB hf hwc hw)
  have hqint : (∫ p, q p ∂angles.prod ν) =
      (Real.pi / 2) * ∫ ζ, (1 + ‖ζ‖) ^ (d + 1) ∂ν := by
    rw [integral_prod _ (hq.comp_snd angles)]
    change (∫ _ in Ioc 0 (Real.pi / 2), (∫ ζ, (1 + ‖ζ‖) ^ (d + 1) ∂ν)) = _
    rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [he, hqint] at h
  convert h using 1
  dsimp [H, ν]
  ring

omit [Fintype I] [DecidableEq I] in
private theorem cos_weight_continuous (i : I) :
    Continuous (Function.uncurry (fun (θ : ℝ) (ζ : I → ℝ) => Real.cos θ * ζ i)) :=
  (Real.continuous_cos.comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

omit [DecidableEq I] in
private theorem cos_weight_le (i : I) (θ : ℝ) (ζ : I → ℝ) :
    ‖Real.cos θ * ζ i‖ ≤ 1 + ‖ζ‖ := by
  rw [norm_mul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
    ((norm_le_pi_norm ζ i).trans (le_add_of_nonneg_left zero_le_one))

private theorem wedge_eq_angle_sub (P : Matrix I I ℝ) (m : I → ℝ)
    (r d : ℕ) {B : ℝ} (hB : 0 ≤ B)
    {f : (I → ℝ) → I → ℝ} (hf : ∀ j z, JetAt r (fun x => f x j) z (B * (1 + ‖z‖) ^ d))
    (i j : I) :
    (fun z => gaussianG1 P m f z i j) =
      angleAverage P m (fun θ ζ => Real.cos θ * ζ i) (fun x => f x j) -
      angleAverage P m (fun θ ζ => Real.cos θ * ζ j) (fun x => f x i) := by
  funext z
  have hc (j : I) : Continuous (fun x => f x j) :=
    continuous_iff_continuousAt.mpr fun y => (hf j y).smooth.continuousAt
  have hint (i j : I) (θ : ℝ) :
      Integrable (fun ζ => ζ i * f (gaussianAngle m z ζ θ) j) (gaussianCoords 0 P) := by
    refine gaussian_integrable_of_growth (C := B * (1 + 2 * ‖m‖) ^ d * (1 + ‖z‖) ^ d)
      (k := 1 + d) ?_ 0 P ?_
    · exact (continuous_apply i).mul ((hc j).comp
        ((angle_joint_continuous m z).comp (continuous_const.prodMk continuous_id)))
    · intro ζ
      have h := angle_weight_bound hB (f := fun x => f x j)
        (fun y => by simpa only [norm_iteratedFDeriv_zero] using (hf j y).norm_le 0 (Nat.zero_le _))
        (w := fun _ x => x i) (fun _ x => angle_coord_weight_bound i x) m z ζ θ
      simpa only [smul_eq_mul, one_mul, mul_assoc] using h
  have hout (i j : I) :=
    (angle_weight_integrable P m z r d hB (hf j) (cos_weight_continuous i)
      (cos_weight_le i)).integral_prod_left
  change gaussianG1 P m f z i j = _ - _
  simp only [gaussianG1, wedgeCoeffs, angleAverage]
  simp_rw [integral_sub (hint i j _) (hint j i _), mul_sub, mul_assoc, integral_const_mul]
  exact integral_sub (by simpa only [angles, mul_assoc, integral_const_mul] using hout i j)
    (by simpa only [angles, mul_assoc, integral_const_mul] using hout j i)

private theorem angle_scale (C A : ℝ) (D M d : ℕ) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (s : ℝ) (P : Matrix I I ℝ) (m : I → ℝ), 1 ≤ s → P.PosSemidef →
      (∀ i, P i i ≤ C) → (Fintype.card I : ℝ) ≤ A * s ^ D → ‖m‖ ≤ A * s ^ M →
      (Real.pi / 2) * (1 + 2 * ‖m‖) ^ d *
        (∫ ζ, (1 + ‖ζ‖) ^ (d + 1) ∂gaussianCoords 0 P) ≤
        K * s ^ (M * d + D * (d + 1)) := by
  obtain ⟨N, hN, hMom⟩ := gaussianCoords_polynomial_moment (d + 1)
  refine ⟨(Real.pi / 2) * (1 + 2 * A) ^ d *
    (N * (1 + A) ^ (d + 1) * (1 + Real.sqrt C) ^ (d + 1)), by positivity, ?_⟩
  intro I _ _ s P m hs hP hdiag hcard hm
  have hsm : 1 ≤ s ^ M := one_le_pow₀ hs
  have hsd : 1 ≤ s ^ D := one_le_pow₀ hs
  have hm' : 1 + 2 * ‖m‖ ≤ (1 + 2 * A) * s ^ M := by
    rw [add_mul, one_mul, mul_assoc]
    linarith only [hm, hsm]
  have hc' : 1 + (Fintype.card I : ℝ) ≤ (1 + A) * s ^ D := by
    rw [add_mul, one_mul]
    linarith only [hcard, hsd]
  calc
    _ ≤ (Real.pi / 2) * ((1 + 2 * A) * s ^ M) ^ d *
        (N * ((1 + A) * s ^ D) ^ (d + 1) * (1 + Real.sqrt C) ^ (d + 1)) := by
      refine mul_le_mul ?_ ?_ (integral_nonneg fun _ => by positivity) (by positivity)
      · gcongr
      · exact (hMom P C hP hC hdiag).trans (by gcongr)
    _ = _ := by
      rw [mul_pow, mul_pow, pow_add s, pow_mul s M d, pow_mul s D (d + 1)]
      ring

/-- Uniform finite-order polynomial jet growth for the scalar-to-vector Gaussian angle map. -/
theorem gaussianG0_growth (C A : ℝ) (D M r d : ℕ) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (s B : ℝ) (P : Matrix I I ℝ) (m : I → ℝ) (f : (I → ℝ) → ℝ),
      1 ≤ s → 0 ≤ B → P.PosSemidef →
      (∀ i, P i i ≤ C) → (Fintype.card I : ℝ) ≤ A * s ^ D → ‖m‖ ≤ A * s ^ M →
      (∀ z, JetAt r f z (B * (1 + ‖z‖) ^ d)) →
      ∀ i z, JetAt r (fun y => gaussianG0 P m f y i) z
        (K * B * s ^ (M * d + D * (d + 1)) * (1 + ‖z‖) ^ d) := by
  obtain ⟨K, hK, h⟩ := angle_scale C A D M d hC hA
  refine ⟨K, hK, ?_⟩
  intro I _ _ s B P m f hs hB hP hdiag hcard hm hf i z
  have hc : Continuous (Function.uncurry (fun (_ : ℝ) (ζ : I → ℝ) => ζ i)) :=
    (continuous_apply i).comp continuous_snd
  have hjet := angleAverage_jet_growth P m r d hB hf hc
    (fun _ ζ => (norm_le_pi_norm ζ i).trans (le_add_of_nonneg_left zero_le_one)) z
  change JetAt r (angleAverage P m (fun _ ζ => ζ i) f) z _
  refine hjet.mono ?_
  have hs' := h s P m hs hP hdiag hcard hm
  calc
    _ = ((Real.pi / 2) * (1 + 2 * ‖m‖) ^ d *
        (∫ ζ, (1 + ‖ζ‖) ^ (d + 1) ∂gaussianCoords 0 P)) * (B * (1 + ‖z‖) ^ d) := by ring
    _ ≤ (K * s ^ (M * d + D * (d + 1))) * (B * (1 + ‖z‖) ^ d) :=
      mul_le_mul_of_nonneg_right hs' (by positivity)
    _ = _ := by ring

/-- Uniform finite-order polynomial jet growth for the vector-to-wedge Gaussian angle map. -/
theorem gaussianG1_growth (C A : ℝ) (D M r d : ℕ) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ {I : Type*} [Fintype I] [DecidableEq I]
      (s B : ℝ) (P : Matrix I I ℝ) (m : I → ℝ) (f : (I → ℝ) → I → ℝ),
      1 ≤ s → 0 ≤ B → P.PosSemidef →
      (∀ i, P i i ≤ C) → (Fintype.card I : ℝ) ≤ A * s ^ D → ‖m‖ ≤ A * s ^ M →
      (∀ j z, JetAt r (fun y => f y j) z (B * (1 + ‖z‖) ^ d)) →
      ∀ i j z, JetAt r (fun y => gaussianG1 P m f y i j) z
        (K * B * s ^ (M * d + D * (d + 1)) * (1 + ‖z‖) ^ d) := by
  obtain ⟨K, hK, h⟩ := angle_scale C A D M d hC hA
  refine ⟨2 * K, by positivity, ?_⟩
  intro I _ _ s B P m f hs hB hP hdiag hcard hm hf i j z
  have hbound (a b : I) := angleAverage_jet_growth P m r d hB (hf b)
    (cos_weight_continuous a) (cos_weight_le a) z
  rw [wedge_eq_angle_sub P m r d hB hf]
  have hs' := h s P m hs hP hdiag hcard hm
  refine ((hbound i j).sub (hbound j i)).mono ?_
  calc
    _ = ((Real.pi / 2) * (1 + 2 * ‖m‖) ^ d *
        (∫ ζ, (1 + ‖ζ‖) ^ (d + 1) ∂gaussianCoords 0 P)) *
        (2 * B * (1 + ‖z‖) ^ d) := by ring
    _ ≤ (K * s ^ (M * d + D * (d + 1))) * (2 * B * (1 + ‖z‖) ^ d) :=
      mul_le_mul_of_nonneg_right hs' (by positivity)
    _ = _ := by ring

end

end SigmaModel.Tools
