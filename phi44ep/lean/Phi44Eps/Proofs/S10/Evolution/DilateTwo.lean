module

public import Phi44Eps.Defs.S10.SignedConfigurations
public import Phi44Eps.Proofs.S10.Evolution.Kernel
public import Phi44Eps.Proofs.S10.Evolution.Jets
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.Weights
import Phi44Eps.Proofs.S10.Evolution.DilateOne
import Phi44Eps.Proofs.S10.Evolution.Local
import Phi44Eps.Proofs.S10.Evolution.Scaling
import Phi44Eps.Proofs.S10.Evolution.TaylorWeight
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The contraction by a dilation, for `s = 2` (paper, e.fix.dilation, lines 3639–3647)

The first test is localised at a point `c`, and the Taylor polynomial of order one at `c` is subtracted from the second one. The difference grows linearly, and its product with the first test is
integrable because `‖μ‖₁ < ∞`.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

variable {ψ : Space → ℝ} {P u : ℝ} {a : Fin 2 → Space} {q : Fin 2 → Space → ℝ}

public theorem norm_sub_le_weight {m : ℕ} (z : Fin m → Space) (i j : Fin m) : ‖z i - z j‖ ≤ (1 + configDiam z) ^ 400 := by
  have h1 : 1 ≤ 1 + configDiam z := le_add_of_nonneg_right (configDiam_nonneg z)
  exact ((dist_le_configDiam z i j).trans (le_add_of_nonneg_left zero_le_one)).trans (le_self_pow₀ h1 (by decide))

/-- The weight is integrable if `‖μ‖₁ < ∞`. -/
public theorem integrable_weight {m : ℕ} (μ : SignedMeasure (Fin m → Space)) (h : configNormOne μ.variation < ⊤) :
    Integrable (fun z => (1 + configDiam z) ^ 400) μ.variation := by
  refine ⟨((continuous_const.add continuous_configDiam).pow 400).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => pow_nonneg (add_nonneg zero_le_one (configDiam_nonneg z)) _)]
  exact h

/-- The first test localised at `c`, and the second one minus its Taylor polynomial. -/
private def taylorTests (ψ : Space → ℝ) (u : ℝ) (c : Space) (q : Fin 2 → Space → ℝ) : Fin 2 → Space → ℝ :=
  ![fun y => q 0 (u • y) * ψ (y - c), fun y => q 1 (u • y) - taylorOne u c (q 1) y]

private theorem continuous_first (hψ : IsLocProfile ψ P) (hq : ∀ i, IsUnitTest (a i) (q i)) (u : ℝ) (c : Space) : Continuous fun y => q 0 (u • y) * ψ (y - c) :=
  ((hq 0).contDiff.continuous.comp (continuous_const_smul u)).mul (hψ.contDiff.continuous.comp (by fun_prop))

private theorem compact_first (hψ : IsLocProfile ψ P) (u : ℝ) (c : Space) : HasCompactSupport fun y => q 0 (u • y) * ψ (y - c) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c 1) fun y hy => ?_
  by_contra h
  refine hy ?_
  dsimp only
  rw [hψ.eq_zero _ (lt_of_not_ge fun hle => h (mem_closedBall_iff_norm.2 hle)), mul_zero]

private theorem integral_moment (μ : SignedMeasure (Fin 2 → Space)) (h1 : configNormOne μ.variation < ⊤) (hμ : ∀ k : Fin 3, ∫ᵛ z, (z 1 - z 0) k ∂•μ = 0)
    (L : Space →L[ℝ] ℝ) : ∫ᵛ z, L (z 1 - z 0) ∂•μ = 0 := by
  have hL (v : Space) : L v = ∑ k, L (EuclideanSpace.single k 1) • v k := by
    have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
    conv_lhs => rw [← h, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hi (k : Fin 3) : μ.Integrable fun z : Fin 2 → Space => L (EuclideanSpace.single k 1) • (z 1 - z 0) k := by
    have h2 : Integrable (fun z : Fin 2 → Space => (z 1 - z 0) k) μ.variation :=
      (integrable_weight μ h1).mono' (by fun_prop) (Filter.Eventually.of_forall fun z => (PiLp.norm_apply_le _ k).trans (norm_sub_le_weight z 1 0))
    simpa [VectorMeasure.Integrable] using h2.const_mul (L (EuclideanSpace.single k 1))
  rw [show (fun z : Fin 2 → Space => L (z 1 - z 0)) = fun z => ∑ k, L (EuclideanSpace.single k 1) • (z 1 - z 0) k from funext fun z => hL _,
    VectorMeasure.integral_finsetSum _ fun k _ => hi k]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [VectorMeasure.integral_fun_smul, hμ k, smul_zero]

/-- The form does not change if the Taylor polynomial is subtracted (line 3640). -/
private theorem form_taylor (μ : SignedMeasure (Fin 2 → Space)) (h1 : configNormOne μ.variation < ⊤) (h0 : μ Set.univ = 0) (hμ : ∀ k : Fin 3, ∫ᵛ z, (z 1 - z 0) k ∂•μ = 0)
    (hψ : IsLocProfile ψ P) (hq : ∀ i, IsUnitTest (a i) (q i)) (c : Space)
    (hQ : IsTuple (pointTests ψ 0 c fun i y => q i (u • y)) 0 (2 + P)) :
    configForm μ (pointTests ψ 0 c fun i y => q i (u • y)) = configForm μ (taylorTests ψ u c q) := by
  have := isFiniteMeasure_variation μ
  let g : Space → ℝ := fun y => q 0 (u • y) * ψ (y - c)
  have hg : Continuous g := continuous_first hψ hq u c
  have hgc : HasCompactSupport g := compact_first hψ u c
  let L : Space →L[ℝ] ℝ := u • fderiv ℝ (q 1) (u • c)
  have hT (y v : Space) : taylorOne u c (q 1) (y + v) = taylorOne u c (q 1) y + L v := by
    simp only [taylorOne, L, FunLike.coe_smul, Pi.smul_apply, ← map_smul]
    rw [add_assoc, ← map_add, ← smul_add]
    congr 4
    abel
  have hTc : Continuous (taylorOne u c (q 1)) := (contDiff_taylorOne u c (q 1)).continuous
  have hd (z : Fin 2 → Space) : tupleInt (taylorTests ψ u c q) z =
      tupleInt (pointTests ψ 0 c fun i y => q i (u • y)) z - ((∫ y, g y * taylorOne u c (q 1) y) + L (z 1 - z 0) * ∫ y, g y) := by
    have e1 : (∫ y, g y * taylorOne u c (q 1) y) + L (z 1 - z 0) * ∫ y, g y = ∫ y, g (y + z 0) * taylorOne u c (q 1) (y + z 1) := by
      have e2 : ∫ y, g (y + z 0) * taylorOne u c (q 1) (y + z 1) = ∫ y, g y * taylorOne u c (q 1) (y + (z 1 - z 0)) := by
        rw [← integral_add_right_eq_self (fun y => g y * taylorOne u c (q 1) (y + (z 1 - z 0))) (z 0)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        congr 2
        abel
      rw [e2]
      simp only [hT, mul_add]
      have i1 : Integrable fun y => g y * taylorOne u c (q 1) y := (hg.mul hTc).integrable_of_hasCompactSupport hgc.mul_right
      have i2 : Integrable fun y => g y * L (z 1 - z 0) := (hg.integrable_of_hasCompactSupport hgc).mul_const _
      rw [integral_add i1 i2, integral_mul_const]
      congr 1
      exact mul_comm _ _
    have hi : Integrable fun y => g (y + z 0) * taylorOne u c (q 1) (y + z 1) :=
      ((hg.comp (by fun_prop)).mul (hTc.comp (by fun_prop))).integrable_of_hasCompactSupport (hgc.comp_homeomorph (Homeomorph.addRight (z 0))).mul_right
    rw [e1]
    unfold tupleInt
    rw [← integral_sub (hQ.integrable_point z) hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [taylorTests, pointTests, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, one_ne_zero, ite_false, g]
    ring
  have hiQ : μ.Integrable (tupleInt (pointTests ψ 0 c fun i y => q i (u • y))) := by
    simpa [VectorMeasure.Integrable] using hQ.integrable_tupleInt μ.variation
  have hiL : Integrable (fun z : Fin 2 → Space => L (z 1 - z 0)) μ.variation := by
    refine ((integrable_weight μ h1).const_mul ‖L‖).mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_sub_le_weight z 1 0) (norm_nonneg _))
  have hiL' : μ.Integrable fun z : Fin 2 → Space => (∫ y, g y) • L (z 1 - z 0) := by
    simpa [VectorMeasure.Integrable] using hiL.const_mul (∫ y, g y)
  have hiC : μ.Integrable fun _ : Fin 2 → Space => ∫ y, g y * taylorOne u c (q 1) y := by
    simp [VectorMeasure.Integrable]
  rw [configForm_eq, configForm_eq]
  simp only [hd, mul_comm (L _), ← smul_eq_mul (∫ y, g y)]
  rw [VectorMeasure.integral_fun_sub hiQ (hiC.fun_add hiL'), VectorMeasure.integral_fun_add hiC hiL', VectorMeasure.integral_const, h0, VectorMeasure.integral_fun_smul,
    integral_moment μ h1 hμ L]
  simp

/-- The first test keeps the translation bounded, and the second one grows linearly in the distance of the two points. -/
private theorem integrable_taylor (μ : SignedMeasure (Fin 2 → Space)) (h1 : configNormOne μ.variation < ⊤) (hψ : IsLocProfile ψ P) (hq : ∀ i, IsUnitTest (a i) (q i)) (u : ℝ)
    (c : Space) : Integrable (fun p : (Fin 2 → Space) × Space => ∏ i, taylorTests ψ u c q i (p.2 + p.1 i)) (μ.variation.prod volume) := by
  have := isFiniteMeasure_variation μ
  let g : Space → ℝ := fun y => q 0 (u • y) * ψ (y - c)
  let r : Space → ℝ := fun y => q 1 (u • y) - taylorOne u c (q 1) y
  have hg : Continuous g := continuous_first hψ hq u c
  have hgc : HasCompactSupport g := compact_first hψ u c
  have hr : Continuous r := ((hq 1).contDiff.continuous.comp (continuous_const_smul u)).sub (contDiff_taylorOne u c (q 1)).continuous
  have hc : Continuous fun p : (Fin 2 → Space) × Space => g (p.2 + p.1 0) * r (p.2 + p.1 1) := (hg.comp (by fun_prop)).mul (hr.comp (by fun_prop))
  have e : (fun p : (Fin 2 → Space) × Space => ∏ i, taylorTests ψ u c q i (p.2 + p.1 i)) = fun p => g (p.2 + p.1 0) * r (p.2 + p.1 1) := by
    funext p
    rw [Fin.prod_univ_two]
    rfl
  let K : ℝ := ‖fderiv ℝ (q 1) (u • c)‖ * |u|
  have hK : 0 ≤ K := by positivity
  have hrb (y : Space) : |r y| ≤ 2 + K * ‖y - c‖ := by
    have h2 : |fderiv ℝ (q 1) (u • c) (u • (y - c))| ≤ K * ‖y - c‖ := by
      refine ((fderiv ℝ (q 1) (u • c)).le_opNorm _).trans_eq ?_
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    have h3 := abs_sub (q 1 (u • y)) (taylorOne u c (q 1) y)
    have h4 := abs_add_le (q 1 (u • c)) (fderiv ℝ (q 1) (u • c) (u • (y - c)))
    simp only [r]
    simp only [taylorOne] at h3 ⊢
    linarith only [h2, h3, h4, unitTest_abs_le (hq 1) (u • y), unitTest_abs_le (hq 1) (u • c)]
  have hpt (z : Fin 2 → Space) (y : Space) : ‖g (y + z 0) * r (y + z 1)‖ ≤ |g (y + z 0)| * (2 + K + K * ‖z 1 - z 0‖) := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases h : ‖y + z 0 - c‖ ≤ 1
    · refine mul_le_mul_of_nonneg_left ((hrb _).trans ?_) (abs_nonneg _)
      have h2 := norm_sub_le_norm_sub_add_norm_sub (y + z 1) (y + z 0) c
      rw [add_sub_add_left_eq_sub] at h2
      have h3 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h _)) hK
      linarith only [h3]
    · have h0 : g (y + z 0) = 0 := by simp only [g]; rw [hψ.eq_zero _ (lt_of_not_ge h), mul_zero]
      rw [h0, abs_zero, zero_mul, zero_mul]
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  rw [e, integrable_prod_iff hc.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
  · exact (((hgi.comp_add_right (z 0)).abs).mul_const _).mono' (hc.comp (Continuous.prodMk_right z)).aestronglyMeasurable (Filter.Eventually.of_forall (hpt z))
  · have hb : Integrable (fun z : Fin 2 → Space => (∫ y, |g y|) * (2 + K + K * (1 + configDiam z) ^ 400)) μ.variation :=
      ((integrable_const _).add ((integrable_weight μ h1).const_mul K)).const_mul _
    refine hb.mono' hc.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h2 := integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _) (((hgi.comp_add_right (z 0)).abs).mul_const _) (Filter.Eventually.of_forall (hpt z))
    refine h2.trans ?_
    rw [integral_mul_const, integral_add_right_eq_self (fun y => |g y|) (z 0)]
    refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => abs_nonneg _)
    exact add_le_add_right (mul_le_mul_of_nonneg_left (norm_sub_le_weight z 1 0) hK) _

private theorem isTuple_point (hψ : IsLocProfile ψ P) (hq : ∀ i, IsUnitTest (a i) (q i)) (u : ℝ) (c : Space) :
    IsTuple (pointTests ψ 0 c fun i y => q i (u • y)) 0 (2 + P) := by
  have hP := hψ.pos
  have e0 : pointTests ψ 0 c (fun i y => q i (u • y)) 0 = fun y => q 0 (u • y) * ψ (y - c) := by funext y; simp [pointTests]
  have e1 : pointTests ψ 0 c (fun i y => q i (u • y)) 1 = fun y => q 1 (u • y) := by funext y; simp [pointTests]
  refine ⟨?_, by linarith only [hP], ?_, ?_⟩
  · rw [Fin.forall_fin_two, e0, e1]
    exact ⟨continuous_first hψ hq u c, (hq 1).contDiff.continuous.comp (continuous_const_smul u)⟩
  · rw [Fin.forall_fin_two, e0, e1]
    refine ⟨fun z => ?_, fun z => ?_⟩
    · rw [abs_mul]
      have := mul_le_mul (unitTest_abs_le (hq 0) (u • z)) (hψ.jet (z - c)).abs_le (abs_nonneg _) zero_le_one
      linarith only [this]
    · linarith only [unitTest_abs_le (hq 1) (u • z), hP]
  · rw [e0]
    exact (continuous_first hψ hq u c).integrable_of_hasCompactSupport (compact_first hψ u c)

/-- The case `s = 2` (lines 3639–3647). -/
public theorem dilate_two : ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ (μ : SignedMeasure (Fin 2 → Space)) (u : ℝ), 0 < u → u ≤ 1 → μ Set.univ = 0 → configNormOne μ.variation < ⊤ →
    (∀ k : Fin 3, ∫ᵛ z, (z 1 - z 0) k ∂•μ = 0) → configNorm (μ.map fun z i => u • z i) ≤ D * ENNReal.ofReal (u ^ 2) * configNorm μ := by
  obtain ⟨ψ, P, hψ⟩ := exists_locProfile
  have hP := hψ.pos
  have hcap := cap_pos
  let A : ℝ := 4 * P * (36 * P) * (4 * P) * (99 * cap)
  have hA : 0 ≤ A := by positivity
  refine ⟨ballVol * ENNReal.ofReal A * closeVol ^ 2, ENNReal.mul_ne_top (ENNReal.mul_ne_top ballVol_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top closeVol_ne_top),
    fun μ u hu hu1 h0 h1 hμ => ?_⟩
  have hm : 1 ≤ 2 := by norm_num
  have hS := measurable_testSup hm μ
  refine (configNorm_dilate_le hm 0 μ _ hu (ENNReal.mul_ne_top ballVol_ne_top (ENNReal.ofReal_ne_top (r := A * u ^ 2))) fun a q hq => ?_).trans_eq ?_
  · rw [configForm_dilate hm μ hu hq, enorm_mul, Real.enorm_of_nonneg (pow_nonneg hu.le 3)]
    refine mul_le_mul_right ?_ _
    let G : (Fin 2 → Space) → ℝ≥0∞ := fun b => ENNReal.ofReal (A * u ^ 2) * dilationKernel u 0 b a * testSup μ b
    have hG : Measurable G := ((measurable_dilationKernel u 0 a).const_mul _).mul hS
    have h2 (c : Space) : ‖configForm μ (pointTests ψ 0 c fun i y => q i (u • y))‖ₑ ≤ ∫⁻ b : Fin 2 → Space, ENNReal.ofReal (flag (‖b 0 - c‖ ≤ 2)) * G b := by
      rw [form_taylor μ h1 h0 hμ hψ hq c (isTuple_point hψ hq u c)]
      have hs (i : Fin 2) := contDiff_scaled (hq i).contDiff u
      have hc : ContDiff ℝ 2 fun y => ψ (y - c) := hψ.contDiff.comp (contDiff_id.sub contDiff_const)
      have hr : ContDiff ℝ 2 fun y => q 1 (u • y) - taylorOne u c (q 1) y := (hs 1).sub (contDiff_taylorOne u c (q 1))
      let w : Fin 2 → Space → ℝ := ![fun b => 4 * (4 * (9 * flag (‖u • b - a 0‖ ≤ 2)) * (P * flag (‖b - c‖ ≤ 2))) * P, fun b => 4 * taylorBound u (a 1) b c * P]
      have hw : ∀ i, IsLoc ψ (w i) (taylorTests ψ u c q i) := by
        rw [Fin.forall_fin_two]
        exact ⟨isLoc_of_hasJet hψ ((hs 0).mul hc) fun b z hz => (hasJet_scaled (hq 0) hu.le hu1 hz).mul (hs 0) hc (hasJet_profile hψ c hz),
          isLoc_of_hasJet hψ hr fun b z hz => hasJet_taylor (hq 1) hu.le hu1 c hz⟩
      have ht : ∀ i, Continuous (taylorTests ψ u c q i) := by
        rw [Fin.forall_fin_two]
        exact ⟨continuous_first hψ hq u c, hr.continuous⟩
      refine (localize_of_integrable μ hψ ht (integrable_taylor μ h1 hψ hq u c) hw).trans (lintegral_mono fun b => ?_)
      have h3 := prod_two_le hu hu1 hP b a c
      dsimp only [G]
      rw [← mul_assoc, Fin.prod_univ_two]
      exact mul_le_mul_left h3 _
    refine (localize_point μ hψ (isTuple_scaled hq hu 0)).trans ((lintegral_mono h2).trans_eq ?_)
    rw [lintegral_centre 0 hG, mul_assoc ballVol, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact lintegral_congr fun b => mul_assoc _ _ _
  · rw [ENNReal.ofReal_mul hA]
    ring

end Phi44Eps.Proofs.KernelEvolution
