module

public import Phi44.Defs.S7b.ConditionalLaw
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Smoothness of the conditional means used in the prediction step at paper line 2668. -/

namespace Phi44.Proofs

open Filter MeasureTheory
open scoped ContDiff Topology Matrix

private theorem weightedIntegral_contDiff {X Y : Type} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (L : X → (Y →L[ℝ] ℝ)) (hL : Continuous L) {B : ℝ} (hB : 0 ≤ B)
    (hLn : ∀ x, ‖L x‖ ≤ B * ‖x‖)
    (hExp : ∀ a : ℝ, Integrable (fun x : X => Real.exp (a * ‖x‖)) μ)
    (F : X → ℝ) (hF : Continuous F)
    (hf : ∃ K a : ℝ, 0 ≤ K ∧ ∀ x, ‖F x‖ ≤ K * Real.exp (a * ‖x‖)) :
    ContDiff ℝ ∞ (fun y : Y => ∫ x, Real.exp (L x y) * F x ∂μ) := by
  let G (F : X → ℝ) (y : Y) (x : X) := Real.exp (L x y) * F x
  let G' (F : X → ℝ) (y : Y) (x : X) := (Real.exp (L x y) * F x) • L x
  have hn {F : X → ℝ} {K a : ℝ} (hK : 0 ≤ K)
      (hF : ∀ x, ‖F x‖ ≤ K * Real.exp (a * ‖x‖)) {R : ℝ} {y : Y}
      (hy : ‖y‖ ≤ R) (x : X) :
      ‖G F y x‖ + ‖G' F y x‖ ≤ (K * (1 + B)) * Real.exp ((B * R + a + 1) * ‖x‖) := by
    have hl : L x y ≤ B * R * ‖x‖ := by
      calc
        _ ≤ ‖L x y‖ := le_abs_self _
        _ ≤ ‖L x‖ * ‖y‖ := (L x).le_opNorm y
        _ ≤ (B * ‖x‖) * R := mul_le_mul (hLn x) hy (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hG : ‖G F y x‖ ≤ K * Real.exp ((B * R + a) * ‖x‖) := by
      simp only [G, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc
        _ ≤ Real.exp (B * R * ‖x‖) * (K * Real.exp (a * ‖x‖)) :=
          mul_le_mul (Real.exp_le_exp.mpr hl) (hF x) (norm_nonneg _) (by positivity)
        _ = _ := by rw [← mul_left_comm, ← Real.exp_add, add_mul]
    have hnE : ‖x‖ ≤ Real.exp ‖x‖ :=
      (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp _)
    have hE : 1 ≤ Real.exp ‖x‖ := Real.one_le_exp (norm_nonneg _)
    have hL₁ : 1 + ‖L x‖ ≤ (1 + B) * Real.exp ‖x‖ := by
      calc
        _ ≤ 1 + B * ‖x‖ := add_le_add_right (hLn x) 1
        _ ≤ Real.exp ‖x‖ + B * Real.exp ‖x‖ := add_le_add hE (mul_le_mul_of_nonneg_left hnE hB)
        _ = _ := by ring
    calc
      _ = ‖G F y x‖ * (1 + ‖L x‖) := by rw [show G' F y x = G F y x • L x from rfl, norm_smul]; ring
      _ ≤ (K * Real.exp ((B * R + a) * ‖x‖)) * ((1 + B) * Real.exp ‖x‖) :=
        mul_le_mul hG hL₁ (by positivity) (by positivity)
      _ = _ := by
        rw [show (B * R + a + 1) * ‖x‖ = (B * R + a) * ‖x‖ + ‖x‖ by ring, Real.exp_add]
        ring
  have hDiff {F : X → ℝ} (hF : Continuous F) {K a : ℝ} (hK : 0 ≤ K)
      (hf : ∀ x, ‖F x‖ ≤ K * Real.exp (a * ‖x‖)) (y : Y) :
      HasFDerivAt (fun z => ∫ x, G F z x ∂μ) (∫ x, G' F y x ∂μ) y ∧
        Integrable (G' F y) μ := by
    have hcontL (z : Y) : Continuous (fun x => L x z) := hL.clm_apply continuous_const
    have hG (z : Y) : Continuous (G F z) := ((hcontL z).rexp).mul hF
    have hGt (z : Y) : Continuous (G' F z) := (hG z).smul hL
    have hI (z : Y) : Integrable (G F z) μ ∧ Integrable (G' F z) μ := by
      have hdom := (hExp (B * ‖z‖ + a + 1)).const_mul (K * (1 + B))
      refine ⟨hdom.mono' (hG z).aestronglyMeasurable ?_,
        hdom.mono' (hGt z).aestronglyMeasurable ?_⟩
      · exact ae_of_all _ fun x => (le_add_of_nonneg_right (norm_nonneg _)).trans
          (hn hK hf le_rfl x)
      · exact ae_of_all _ fun x => (le_add_of_nonneg_left (norm_nonneg _)).trans
          (hn hK hf le_rfl x)
    refine ⟨?_, (hI y).2⟩
    let R := ‖y‖ + 1
    have hdom := (hExp (B * R + a + 1)).const_mul (K * (1 + B))
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds y (by norm_num : (0 : ℝ) < 1))
      (Eventually.of_forall fun z => (hI z).1.aestronglyMeasurable) (hI y).1 (hI y).2.aestronglyMeasurable
      _ hdom
    · refine ae_of_all _ fun x z _ => ?_
      simpa only [G, G', smul_smul, mul_comm (F x) (Real.exp (L x z))] using
        ((L x).hasFDerivAt.exp (x := z)).mul_const (F x)
    · refine ae_of_all _ fun x z hz => ?_
      have hd : ‖z - y‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
      have hzR : ‖z‖ ≤ R := by
        have h := norm_add_le (z - y) y
        rw [sub_add_cancel] at h
        dsimp only [R]
        linarith only [h, hd]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hn hK hf hzR x)
  have hc : ∀ (n : ℕ) (F : X → ℝ), Continuous F →
      (∃ K a : ℝ, 0 ≤ K ∧ ∀ x, ‖F x‖ ≤ K * Real.exp (a * ‖x‖)) →
      ContDiff ℝ n (fun y => ∫ x, G F y x ∂μ) := by
    intro n
    induction n with
    | zero =>
      rintro F hF ⟨K, a, hK, hf⟩
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun y =>
        (hDiff hF hK hf y).1.continuousAt)
    | succ n ih =>
      rintro F hF ⟨K, a, hK, hf⟩
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
      refine ⟨fun y => (hDiff hF hK hf y).1.differentiableAt, by simp, fun v => ?_⟩
      have he : (fun y => fderiv ℝ (fun z => ∫ x, G F z x ∂μ) y v) =
          fun y => ∫ x, G (fun x => F x * L x v) y x ∂μ := by
        funext y
        obtain ⟨hd, hi⟩ := hDiff hF hK hf y
        rw [hd.fderiv, ContinuousLinearMap.integral_apply hi]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          simp only [G', G, smul_apply, smul_eq_mul, mul_assoc]
      rw [he]
      apply ih _ (hF.mul (hL.clm_apply continuous_const))
      refine ⟨K * B * ‖v‖, a + 1, by positivity, fun x => ?_⟩
      have hx : ‖x‖ ≤ Real.exp ‖x‖ :=
        (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans (Real.add_one_le_exp _)
      calc
        _ ≤ (K * Real.exp (a * ‖x‖)) * ((B * ‖x‖) * ‖v‖) := by
          rw [Pi.mul_apply, norm_mul]
          exact mul_le_mul (hf x) ((L x).le_opNorm v |>.trans
            (mul_le_mul_of_nonneg_right (hLn x) (norm_nonneg _))) (norm_nonneg _) (by positivity)
        _ ≤ (K * Real.exp (a * ‖x‖)) * ((B * Real.exp ‖x‖) * ‖v‖) := by gcongr
        _ = _ := by rw [add_mul, one_mul, Real.exp_add]; ring
  exact contDiff_infty.mpr fun n => hc n F hF hf

private theorem expTilt_integrable {X Y : Type} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (μ : Measure X)
    (L : X → Y →L[ℝ] ℝ) (hL : Continuous L) {B : ℝ}
    (hLn : ∀ x, ‖L x‖ ≤ B * ‖x‖)
    (hExp : ∀ a : ℝ, Integrable (fun x : X => Real.exp (a * ‖x‖)) μ) (y : Y) :
    Integrable (fun x => Real.exp (L x y)) μ := by
  refine (hExp (B * ‖y‖)).mono' ((hL.clm_apply continuous_const).rexp.aestronglyMeasurable) ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ‖L x y‖ := le_abs_self _
    _ ≤ ‖L x‖ * ‖y‖ := (L x).le_opNorm y
    _ ≤ (B * ‖x‖) * ‖y‖ := mul_le_mul_of_nonneg_right (hLn x) (norm_nonneg _)
    _ = _ := by ring

/-- Under exponential moments a normalized linear tilt has smooth
expectations of continuous observables of at most exponential growth. -/
public theorem exports_exponential_tilt_mean_contDiff {X Y : Type} [NormedAddCommGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [NeZero μ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (L : X → (Y →L[ℝ] ℝ)) (hL : Continuous L) {B : ℝ} (hB : 0 ≤ B)
    (hLn : ∀ x, ‖L x‖ ≤ B * ‖x‖)
    (hExp : ∀ a : ℝ, Integrable (fun x : X => Real.exp (a * ‖x‖)) μ)
    (F : X → ℝ) (hF : Continuous F)
    (hf : ∃ K a : ℝ, 0 ≤ K ∧ ∀ x, ‖F x‖ ≤ K * Real.exp (a * ‖x‖)) :
    ContDiff ℝ ∞ (fun y : Y => ∫ x, F x ∂μ.tilted (fun x => L x y)) := by
  let A (y : Y) := ∫ x, Real.exp (L x y) * F x ∂μ
  let Z (y : Y) := ∫ x, Real.exp (L x y) ∂μ
  have hA : ContDiff ℝ ∞ A := weightedIntegral_contDiff L hL hB hLn hExp F hF hf
  have hZ : ContDiff ℝ ∞ Z := by
    have h := weightedIntegral_contDiff L hL hB hLn hExp (fun _ => 1) continuous_const
      ⟨1, 0, by norm_num, fun x => by simp⟩
    simpa only [Z, mul_one] using h
  have he : (fun y : Y => ∫ x, F x ∂μ.tilted (fun x => L x y)) = fun y => A y / Z y := by
    funext y
    rw [integral_tilted]
    simp only [A, Z, div_eq_inv_mul, smul_eq_mul, mul_assoc, integral_const_mul]
  rw [he]
  exact hA.div hZ (fun y => (integral_exp_pos (expTilt_integrable μ L hL hLn hExp y)).ne')

private theorem tilted_add_const {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : X → ℝ) (c : ℝ) :
    μ.tilted (fun x => F x + c) = μ.tilted F := by
  unfold Measure.tilted
  congr 1
  funext x
  have h : (∫ x, Real.exp (F x + c) ∂μ) = Real.exp c * ∫ x, Real.exp (F x) ∂μ := by
    simp_rw [Real.exp_add, mul_comm (Real.exp (F _)) (Real.exp c), integral_const_mul]
  rw [h, Real.exp_add, mul_comm (Real.exp (F x)), mul_div_mul_left _ _ (Real.exp_pos c).ne']

private noncomputable def blockPairing (b N : ℕ) [NeZero b] [NeZero N] :
    TorusField (b * N) →L[ℝ] TorusField N →L[ℝ] ℝ :=
  ∑ x, (ContinuousLinearMap.proj x).smulRight
    (∑ y, blockAvg b N y x • ContinuousLinearMap.proj y)

private theorem blockPairing_apply {b N : ℕ} [NeZero b] [NeZero N]
    (x : TorusField (b * N)) (y : TorusField N) :
    blockPairing b N x y = ∑ z, (blockAvg b N *ᵥ x) z * y z := by
  simp only [blockPairing, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by ring

/-- Smoothness in the observed field follows from the exponential moments
of the posterior at zero and the linear form of the observation tilt. -/
public theorem exports_conditional_mean_contDiff {b N : ℕ} [NeZero b] [NeZero N]
    {H : TorusField (b * N) → ℝ} (hD : HasGibbsDensity (conditionalPotential b H 0))
    (hExp : ∀ a : ℝ, Integrable (fun x => Real.exp (a * ‖x‖)) (conditionalLaw b H 0))
    (F : TorusField (b * N) → ℝ) (hF : Continuous F)
    (hf : ∃ K a : ℝ, 0 ≤ K ∧ ∀ x, ‖F x‖ ≤ K * Real.exp (a * ‖x‖)) :
    ContDiff ℝ ∞ (fun y : TorusField N => ∫ x, F x ∂conditionalLaw b H y) := by
  let μ := conditionalLaw b H 0
  let L := blockPairing b N
  let : IsProbabilityMeasure μ := hD.isProbabilityMeasure
  have htilt (y : TorusField N) : conditionalLaw b H y = μ.tilted (fun x => L x y) := by
    change (volume : Measure (TorusField (b * N))).tilted (fun x => -conditionalPotential b H y x) =
      ((volume : Measure (TorusField (b * N))).tilted (fun x => -conditionalPotential b H 0 x)).tilted
        (fun x => L x y)
    rw [tilted_tilted hD.1]
    have he : (fun x => -conditionalPotential b H y x) =
        fun x => ((fun z => -conditionalPotential b H 0 z) + (fun z => L z y)) x +
          (-(1 / 2) * ∑ i, y i ^ 2) := by
      funext x
      simp only [conditionalPotential, Pi.zero_apply, sub_zero, Pi.add_apply, L, blockPairing_apply]
      simp_rw [sub_sq, mul_assoc (2 : ℝ)]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [he, tilted_add_const]
  simp_rw [htilt]
  exact exports_exponential_tilt_mean_contDiff L L.continuous (norm_nonneg L)
    L.le_opNorm hExp F hF hf

end Phi44.Proofs
