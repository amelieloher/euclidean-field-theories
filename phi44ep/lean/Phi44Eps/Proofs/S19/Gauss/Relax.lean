module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-!
# Fourth moments of a damped linear equation

Paper `paper/phi44eps.tex`, Step 2 of the proof of Lemma 19.6 (lines 8395–8415). The difference `e` of the two stationary solutions solves `e' = -e + (1-𝒮) e - n`. The paper writes it as an integral over the whole
past. Here one unit of time is enough: `|e(t)|⁴ ≤ e⁻¹ |e(t-1)|⁴ + ∫ e^{-(t-a)} |(1-𝒮) e(a) - n(a)|⁴ da` for every path, so the suprema `N` over the time of the norms in `L⁴` satisfy `N ≤ (1-𝒮) N + M`, that is,
`N ≤ 𝒮⁻¹ M`, where `M` bounds the norms of `n`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.GaussReduction

/-! ### One path -/

private theorem quartic_young (y g : ℝ) : y ^ 4 + 4 * y ^ 3 * (-y + g) ≤ g ^ 4 := by
  have h : g ^ 4 - (y ^ 4 + 4 * y ^ 3 * (-y + g)) = (g - y) ^ 2 * ((g + y) ^ 2 + 2 * y ^ 2) := by ring
  have h1 : 0 ≤ (g - y) ^ 2 * ((g + y) ^ 2 + 2 * y ^ 2) := by positivity
  linarith

private theorem hasDerivAt_neg_sub (t a : ℝ) : HasDerivAt (fun a : ℝ => -(t - a)) 1 a := by
  simp only [neg_sub]
  exact (hasDerivAt_id a).sub_const t

/-- The fourth power of a solution of `y' = -y + g`. -/
theorem pow_four_le {y g : ℝ → ℝ} (hy : Continuous y) (hg : Continuous g) {s t : ℝ} (hst : s ≤ t) (h : ∀ a, s ≤ a → y a = y s + ∫ b in s..a, (-y b + g b)) :
    y t ^ 4 ≤ Real.exp (-(t - s)) * y s ^ 4 + ∫ a in s..t, Real.exp (-(t - a)) * g a ^ 4 := by
  have hc : Continuous fun b => -y b + g b := hy.neg.add hg
  let Y : ℝ → ℝ := fun a => y s + ∫ b in s..a, (-y b + g b)
  have hY (a : ℝ) : HasDerivAt Y (-y a + g a) a := (hc.integral_hasStrictDerivAt s a).hasDerivAt.const_add _
  have hYc : Continuous Y := continuous_iff_continuousAt.2 fun a => (hY a).continuousAt
  have hφ (a : ℝ) : HasDerivAt (fun a => Real.exp (-(t - a)) * Y a ^ 4) (Real.exp (-(t - a)) * Y a ^ 4 + Real.exp (-(t - a)) * (4 * Y a ^ 3 * (-y a + g a))) a := by
    have h1 : HasDerivAt (fun a : ℝ => Real.exp (-(t - a))) (Real.exp (-(t - a))) a := by
      have h2 : HasDerivAt (fun a : ℝ => -(t - a)) 1 a := hasDerivAt_neg_sub t a
      simpa using h2.exp
    have h3 : HasDerivAt (fun a => Y a ^ 4) (4 * Y a ^ 3 * (-y a + g a)) a := ((hY a).fun_pow 4).congr_deriv (by norm_num)
    exact h1.mul h3
  have hce : Continuous fun a : ℝ => Real.exp (-(t - a)) := by fun_prop
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t) (fun a _ => hφ a)
    (((hce.mul (hYc.pow 4)).add (hce.mul ((continuous_const.mul (hYc.pow 3)).mul hc))).intervalIntegrable _ _)
  have h5 : ∫ a in s..t, (Real.exp (-(t - a)) * Y a ^ 4 + Real.exp (-(t - a)) * (4 * Y a ^ 3 * (-y a + g a))) ≤ ∫ a in s..t, Real.exp (-(t - a)) * g a ^ 4 := by
    refine intervalIntegral.integral_mono_on hst (((hce.mul (hYc.pow 4)).add (hce.mul ((continuous_const.mul (hYc.pow 3)).mul hc))).intervalIntegrable _ _)
      ((hce.mul (hg.pow 4)).intervalIntegrable _ _) fun a ha => ?_
    have e : Y a = y a := (h a ha.1).symm
    rw [e, ← mul_add]
    exact mul_le_mul_of_nonneg_left (quartic_young _ _) (Real.exp_pos _).le
  have e1 : Y t = y t := (h t hst).symm
  have e2 : Y s = y s := (h s le_rfl).symm
  rw [h4, e1, e2, sub_self, neg_zero, Real.exp_zero, one_mul] at h5
  linarith

/-! ### The norm in `L⁴` -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem eLpNorm_four_le_iff {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) {K : ℝ} (hK : 0 ≤ K) : eLpNorm f 4 P ≤ ENNReal.ofReal K ↔ ∫⁻ ω, ENNReal.ofReal (f ω ^ 4) ∂P ≤ ENNReal.ofReal (K ^ 4) := by
  have e (ω : Ω) : ENNReal.ofReal (f ω ^ 4) = ‖f ω‖ₑ ^ (4 : ℝ) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.norm_eq_abs]
    congr 1
    norm_cast
    exact ((by decide : Even 4).pow_abs _).symm
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf, h4, one_div, ENNReal.rpow_inv_le_iff (by norm_num), lintegral_congr e, ENNReal.ofReal_rpow_of_nonneg hK (by norm_num)]
  norm_cast

/-- One unit of time. -/
private theorem lintegral_step [IsProbabilityMeasure P] {y g : ℝ → Ω → ℝ} (hy : ∀ ω, Continuous fun t => y t ω) (hg : ∀ ω, Continuous fun t => g t ω) (mg : ∀ t, Measurable (g t))
    (my : ∀ t, Measurable (y t)) (h : ∀ ω s t, s ≤ t → y t ω = y s ω + ∫ b in s..t, (-y b ω + g b ω)) {A G : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G)
    (h1 : ∀ t, ∫⁻ ω, ENNReal.ofReal (y t ω ^ 4) ∂P ≤ ENNReal.ofReal A) (h2 : ∀ t, ∫⁻ ω, ENNReal.ofReal (g t ω ^ 4) ∂P ≤ ENNReal.ofReal G) (t : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (y t ω ^ 4) ∂P ≤ ENNReal.ofReal (Real.exp (-1) * A + (1 - Real.exp (-1)) * G) := by
  have hst : t - 1 ≤ t := by linarith
  have hce : Continuous fun a : ℝ => Real.exp (-(t - a)) := by fun_prop
  have mu : Measurable (Function.uncurry fun (ω : Ω) (a : ℝ) => ENNReal.ofReal (Real.exp (-(t - a)) * g a ω ^ 4)) := by
    have h3 : Measurable (Function.uncurry g) := measurable_uncurry_of_continuous_of_measurable hg mg
    exact ((hce.measurable.comp measurable_snd).mul ((h3.comp measurable_swap).pow_const 4)).ennreal_ofReal
  have hp (ω : Ω) : ENNReal.ofReal (y t ω ^ 4) ≤ ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal (y (t - 1) ω ^ 4) + ∫⁻ a in Ioc (t - 1) t, ENNReal.ofReal (Real.exp (-(t - a)) * g a ω ^ 4) := by
    have h3 := pow_four_le (hy ω) (hg ω) hst fun a ha => h ω (t - 1) a ha
    rw [sub_sub_cancel] at h3
    have h4 (a : ℝ) : 0 ≤ Real.exp (-(t - a)) * g a ω ^ 4 := by positivity
    have hi : IntegrableOn (fun a => Real.exp (-(t - a)) * g a ω ^ 4) (Ioc (t - 1) t) :=
      ((hce.mul ((hg ω).pow 4)).intervalIntegrable (μ := volume) (t - 1) t).1
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h4), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity) (integral_nonneg h4),
      ← intervalIntegral.integral_of_le hst]
    exact ENNReal.ofReal_le_ofReal h3
  have hexp : ∫⁻ a in Ioc (t - 1) t, ENNReal.ofReal (Real.exp (-(t - a))) = ENNReal.ofReal (1 - Real.exp (-1)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hce.intervalIntegrable (μ := volume) (t - 1) t).1) (ae_of_all _ fun a => (Real.exp_pos _).le), ← intervalIntegral.integral_of_le hst]
    congr 1
    have hd (a : ℝ) : HasDerivAt (fun a : ℝ => Real.exp (-(t - a))) (Real.exp (-(t - a))) a := by
      have h2 : HasDerivAt (fun a : ℝ => -(t - a)) 1 a := hasDerivAt_neg_sub t a
      simpa using h2.exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hd a) (hce.intervalIntegrable _ _)]
    simp
  have he1 : 0 ≤ 1 - Real.exp (-1) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by norm_num))
  calc ∫⁻ ω, ENNReal.ofReal (y t ω ^ 4) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal (y (t - 1) ω ^ 4) + ∫⁻ a in Ioc (t - 1) t, ENNReal.ofReal (Real.exp (-(t - a)) * g a ω ^ 4)) ∂P := lintegral_mono hp
    _ = ENNReal.ofReal (Real.exp (-1)) * ∫⁻ ω, ENNReal.ofReal (y (t - 1) ω ^ 4) ∂P + ∫⁻ a in Ioc (t - 1) t, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(t - a)) * g a ω ^ 4) ∂P := by
        rw [lintegral_add_left (((my _).pow_const 4).ennreal_ofReal.const_mul _), lintegral_const_mul _ ((my _).pow_const 4).ennreal_ofReal, lintegral_lintegral_swap mu.aemeasurable]
    _ ≤ ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal A + ∫⁻ a in Ioc (t - 1) t, ENNReal.ofReal (Real.exp (-(t - a))) * ENNReal.ofReal G := by
        refine add_le_add (mul_le_mul_right (h1 _) _) (lintegral_mono fun a => ?_)
        simp only [ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [lintegral_const_mul _ ((mg a).pow_const 4).ennreal_ofReal]
        exact mul_le_mul_right (h2 a) _
    _ = _ := by
        rw [lintegral_mul_const _ hce.measurable.ennreal_ofReal, hexp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul he1, ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hA) (mul_nonneg he1 hG)]

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The norms in `L⁴` of the solution of `e' = -e + Q e - n`**, for a matrix `Q` with nonnegative entries and `(1-Q)⁻¹ ≥ 0`, if they are bounded in time. -/
theorem eLpNorm_relax [IsProbabilityMeasure P] {Q : Matrix X X ℝ} (hQ : ∀ x y, 0 ≤ Q x y) (hdet : IsUnit (1 - Q).det) (hinv : ∀ x y, 0 ≤ (1 - Q)⁻¹ x y) {e n : ℝ → Ω → X → ℝ}
    (he : ∀ t, Measurable (e t)) (hn : ∀ t, Measurable (n t)) (hc : ∀ᵐ ω ∂P, (Continuous fun t => e t ω) ∧ (Continuous fun t => n t ω) ∧
      ∀ s t, s ≤ t → ∀ x, e t ω x = e s ω x + ∫ a in s..t, (-e a ω x + ((Q *ᵥ e a ω) x - n a ω x)))
    {K M : X → ℝ} (hK : ∀ t x, eLpNorm (fun ω => e t ω x) 4 P ≤ ENNReal.ofReal (K x)) (hM0 : ∀ x, 0 ≤ M x) (hM : ∀ t x, eLpNorm (fun ω => n t ω x) 4 P ≤ ENNReal.ofReal (M x)) (t : ℝ) (x : X) :
    eLpNorm (fun ω => e t ω x) 4 P ≤ ENNReal.ofReal (((1 - Q)⁻¹ *ᵥ M) x) := by
  have me (t : ℝ) (x : X) : Measurable fun ω => e t ω x := (measurable_pi_apply x).comp (he t)
  have mn (t : ℝ) (x : X) : Measurable fun ω => n t ω x := (measurable_pi_apply x).comp (hn t)
  -- the suprema over the time
  let N : X → ℝ := fun x => (⨆ t, eLpNorm (fun ω => e t ω x) 4 P).toReal
  have hNt (x : X) : ⨆ t, eLpNorm (fun ω => e t ω x) 4 P = ENNReal.ofReal (N x) := (ENNReal.ofReal_toReal ((iSup_le fun t => hK t x).trans_lt ENNReal.ofReal_lt_top).ne).symm
  have hN0 (x : X) : 0 ≤ N x := ENNReal.toReal_nonneg
  have hN (t : ℝ) (x : X) : eLpNorm (fun ω => e t ω x) 4 P ≤ ENNReal.ofReal (N x) := (le_iSup (fun t => eLpNorm (fun ω => e t ω x) 4 P) t).trans_eq (hNt x)
  let G : X → ℝ := fun x => (Q *ᵥ N) x + M x
  have hG0 (x : X) : 0 ≤ G x := add_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hQ x y) (hN0 y)) (hM0 x)
  have mQ (a : ℝ) (x : X) : Measurable fun ω => (Q *ᵥ e a ω) x := Finset.measurable_sum _ fun y _ => (me a y).const_mul _
  have hG (a : ℝ) (x : X) : eLpNorm (fun ω => (Q *ᵥ e a ω) x - n a ω x) 4 P ≤ ENNReal.ofReal (G x) := by
    have h1 : eLpNorm (fun ω => (Q *ᵥ e a ω) x) 4 P ≤ ENNReal.ofReal ((Q *ᵥ N) x) := by
      have h2 : (fun ω => (Q *ᵥ e a ω) x) = ∑ y, fun ω => Q x y * e a ω y := by
        funext ω
        rw [Finset.sum_apply]
        rfl
      rw [h2]
      refine (eLpNorm_sum_le (by norm_num)).trans ?_
      change _ ≤ ENNReal.ofReal (∑ y, Q x y * N y)
      rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (hQ x y) (hN0 y)]
      refine Finset.sum_le_sum fun y _ => ?_
      have h3 := eLpNorm_const_smul (Q x y) (fun ω => e a ω y) 4 P
      have h4 : ‖Q x y‖ₑ = ENNReal.ofReal (Q x y) := Real.enorm_of_nonneg (hQ x y)
      rw [h4] at h3
      rw [ENNReal.ofReal_mul (hQ x y)]
      exact h3.trans_le (mul_le_mul_right (hN a y) _)
    change _ ≤ ENNReal.ofReal ((Q *ᵥ N) x + M x)
    have h5 : 0 ≤ (Q *ᵥ N) x := Finset.sum_nonneg fun y _ => mul_nonneg (hQ x y) (hN0 y)
    rw [ENNReal.ofReal_add h5 (hM0 x)]
    exact (eLpNorm_sub_le (by norm_num)).trans (add_le_add h1 (hM a x))
  -- a version for which all paths are continuous
  obtain ⟨T, hT, mT, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  let S := Tᶜ
  have mS : MeasurableSet S := mT.compl
  have hS0 : ∀ᵐ ω ∂P, ω ∈ S := compl_mem_ae_iff.2 hT0
  have hS {ω : Ω} (hω : ω ∈ S) : (Continuous fun t => e t ω) ∧ (Continuous fun t => n t ω) ∧
      ∀ s t, s ≤ t → ∀ x, e t ω x = e s ω x + ∫ a in s..t, (-e a ω x + ((Q *ᵥ e a ω) x - n a ω x)) := by_contra fun h => hω (hT h)
  have key (x : X) : N x ≤ G x := by
    classical
    let y : ℝ → Ω → ℝ := fun t ω => if ω ∈ S then e t ω x else 0
    let g : ℝ → Ω → ℝ := fun t ω => if ω ∈ S then (Q *ᵥ e t ω) x - n t ω x else 0
    have ey (t : ℝ) : y t =ᵐ[P] fun ω => e t ω x := by filter_upwards [hS0] with ω hω using ite_eq_left hω
    have eg (t : ℝ) : g t =ᵐ[P] fun ω => (Q *ᵥ e t ω) x - n t ω x := by filter_upwards [hS0] with ω hω using ite_eq_left hω
    have cy (ω : Ω) : Continuous fun t => y t ω := by
      by_cases hω : ω ∈ S
      · simp only [y, hω, ite_true]
        exact (continuous_apply x).comp (hS hω).1
      · simp only [y, hω, ite_false]
        exact continuous_const
    have cg (ω : Ω) : Continuous fun t => g t ω := by
      by_cases hω : ω ∈ S
      · simp only [g, hω, ite_true]
        exact ((continuous_apply x).comp (continuous_const.matrix_mulVec (hS hω).1)).sub ((continuous_apply x).comp (hS hω).2.1)
      · simp only [g, hω, ite_false]
        exact continuous_const
    have heq (ω : Ω) (s t : ℝ) (hst : s ≤ t) : y t ω = y s ω + ∫ b in s..t, (-y b ω + g b ω) := by
      by_cases hω : ω ∈ S
      · simp only [y, g, hω, ite_true]
        exact (hS hω).2.2 s t hst x
      · simp [y, g, hω]
    have my (t : ℝ) : Measurable (y t) := Measurable.ite mS (me t x) measurable_const
    have mg (t : ℝ) : Measurable (g t) := Measurable.ite mS ((mQ t x).sub (mn t x)) measurable_const
    have h1 (t : ℝ) := lintegral_step (P := P) cy cg mg my heq
      (pow_nonneg (hN0 x) 4) (pow_nonneg (hG0 x) 4) (fun t => (eLpNorm_four_le_iff (my t).aestronglyMeasurable (hN0 x)).1 ((eLpNorm_congr_ae (ey t)).trans_le (hN t x)))
      (fun t => (eLpNorm_four_le_iff (mg t).aestronglyMeasurable (hG0 x)).1 ((eLpNorm_congr_ae (eg t)).trans_le (hG t x))) t
    set q := Real.exp (-1) with hq
    have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have hq0 : 0 < q := Real.exp_pos _
    set A := q * N x ^ 4 + (1 - q) * G x ^ 4 with hA
    have hA0 : 0 ≤ A := add_nonneg (mul_nonneg hq0.le (pow_nonneg (hN0 x) 4)) (mul_nonneg (by linarith) (pow_nonneg (hG0 x) 4))
    have hroot : (A ^ (1 / 4 : ℝ)) ^ 4 = A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0]
      norm_num
    have h2 : ENNReal.ofReal (N x) ≤ ENNReal.ofReal (A ^ (1 / 4 : ℝ)) := by
      rw [← hNt]
      refine iSup_le fun t => ?_
      rw [← eLpNorm_congr_ae (ey t), eLpNorm_four_le_iff (my t).aestronglyMeasurable (Real.rpow_nonneg hA0 _), hroot]
      exact h1 t
    have h3 : N x ^ 4 ≤ A := by
      rw [← hroot]
      exact pow_le_pow_left₀ (hN0 x) ((ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hA0 _)).1 h2) 4
    have h4 : N x ^ 4 ≤ G x ^ 4 := by
      rw [hA] at h3
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (hG0 x) h4
  -- the inequality `(1 - Q) N ≤ M`
  have h5 (x : X) : ((1 - Q) *ᵥ N) x ≤ M x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    linarith [key x]
  have h6 : N x ≤ ((1 - Q)⁻¹ *ᵥ M) x := by
    calc N x = ((1 - Q)⁻¹ *ᵥ ((1 - Q) *ᵥ N)) x := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h5 y) (hinv x y)
  exact (hN t x).trans (ENNReal.ofReal_le_ofReal h6)

end Phi44Eps.Proofs.GaussReduction
