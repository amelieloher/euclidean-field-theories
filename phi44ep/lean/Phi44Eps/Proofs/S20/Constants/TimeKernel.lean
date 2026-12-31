module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The integrals over the levels (Lemma 20.12)

Paper `paper/phi44eps.tex`, lines 9166 and 9177–9180. The density of `𝓘₂` in `(t,t')` is, up to errors, a constant times `timeKer ε (t'-t)`. This function is even, it decays like `e^{-|u|}`, and without the factor `e^{εu}` (the paper's
`(r_t/r_{t'})^ε`) it has the primitive `(1 + e^{-αu})^{3-6/α}`, so its integral is one up to `O(ε)`. The restriction of `t'` to `[0,L]` costs `e^{-t} + e^{-(L-t)}`.
-/

public section

open MeasureTheory Set intervalIntegral

namespace Phi44Eps.Proofs.LowerConst

/-- `(6 - 3α) e^{(ε-α)u} (1 + e^{-αu})^{2-6/α}`. -/
@[expose] noncomputable def timeKer (ε u : ℝ) : ℝ :=
  (6 - 3 * alphaExp ε) * Real.exp ((ε - alphaExp ε) * u) * (1 + Real.exp (-(alphaExp ε * u))) ^ (2 - 6 / alphaExp ε)

private theorem alpha_facts {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 5) : 3 / 2 ≤ alphaExp ε ∧ alphaExp ε ≤ 8 / 5 ∧ 4 * alphaExp ε - 6 = 2 * ε := by
  unfold alphaExp; refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem continuous_timeKer (ε : ℝ) : Continuous (timeKer ε) := by
  have h : Continuous fun u => (1 + Real.exp (-(alphaExp ε * u))) ^ (2 - 6 / alphaExp ε) :=
    (by fun_prop : Continuous fun u => 1 + Real.exp (-(alphaExp ε * u))).rpow_const fun u => Or.inl (by positivity)
  exact (by fun_prop : Continuous fun u => (6 - 3 * alphaExp ε) * Real.exp ((ε - alphaExp ε) * u)).mul h

section

variable {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 5)
include hε hε1

theorem timeKer_neg (u : ℝ) : timeKer ε (-u) = timeKer ε u := by
  obtain ⟨a1, a2, a3⟩ := alpha_facts hε hε1
  have h0 : (0 : ℝ) < 1 + Real.exp (-(alphaExp ε * u)) := by positivity
  have h1 : 1 + Real.exp (-(alphaExp ε * -u)) = Real.exp (alphaExp ε * u) * (1 + Real.exp (-(alphaExp ε * u))) := by
    rw [mul_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, mul_neg, neg_neg, add_comm]
  have h2 : alphaExp ε * u * (2 - 6 / alphaExp ε) = (2 * alphaExp ε - 6) * u := by field_simp
  rw [timeKer, h1, Real.mul_rpow (Real.exp_pos _).le h0.le, ← Real.exp_mul, h2, mul_assoc, ← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add, timeKer, mul_assoc]
  congr 3
  linear_combination u * a3

theorem timeKer_nonneg (u : ℝ) : 0 ≤ timeKer ε u := by
  obtain ⟨a1, a2, a3⟩ := alpha_facts hε hε1
  unfold timeKer
  have : 0 ≤ 6 - 3 * alphaExp ε := by linarith
  positivity

private theorem timeKer_le_of_nonneg {u : ℝ} (hu : 0 ≤ u) : timeKer ε u ≤ 3 / 2 * Real.exp (-u) := by
  obtain ⟨a1, a2, a3⟩ := alpha_facts hε hε1
  have h1 : (1 + Real.exp (-(alphaExp ε * u))) ^ (2 - 6 / alphaExp ε) ≤ 1 := by
    refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.exp_pos (-(alphaExp ε * u))]) ?_
    have : 2 ≤ 6 / alphaExp ε := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have h2 : Real.exp ((ε - alphaExp ε) * u) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by nlinarith)
  calc timeKer ε u ≤ (6 - 3 * alphaExp ε) * Real.exp ((ε - alphaExp ε) * u) * 1 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) (Real.exp_pos _).le)
    _ ≤ 3 / 2 * Real.exp (-u) := by rw [mul_one]; exact mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by norm_num)

theorem timeKer_le (u : ℝ) : timeKer ε u ≤ 3 / 2 * Real.exp (-|u|) := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]; exact timeKer_le_of_nonneg hε hε1 h
  · rw [abs_of_nonpos h, ← timeKer_neg hε hε1]; exact timeKer_le_of_nonneg hε hε1 (by linarith)

/-- The factor `e^{εu}` costs `O(ε)`. -/
private theorem abs_timeKer_sub_le (u : ℝ) : |timeKer ε u - Real.exp (-(ε * u)) * timeKer ε u| ≤ 5 * ε * Real.exp (-(1 / 2 * |u|)) := by
  have h1 := timeKer_le hε hε1 u
  have h0 := timeKer_nonneg hε hε1 u
  have h2 : |1 - Real.exp (-(ε * u))| ≤ ε * |u| * Real.exp (ε * |u|) := by
    have key (x : ℝ) : |1 - Real.exp x| ≤ |x| * Real.exp |x| := by
      rcases le_total 0 x with hx | hx
      · have e1 := Real.one_sub_le_exp_neg x
        have e2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [abs_of_nonneg hx, abs_sub_comm, abs_of_nonneg (by linarith [Real.one_le_exp hx])]
        nlinarith [Real.exp_pos x]
      · have e1 := Real.add_one_le_exp x
        rw [abs_of_nonpos hx, abs_of_nonneg (by linarith [Real.exp_le_one_iff.2 hx])]
        have e2 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
        nlinarith
    have := key (-(ε * u))
    rwa [abs_neg, abs_mul, abs_of_pos hε] at this
  have h3 : |u| ≤ 10 / 3 * Real.exp (3 / 10 * |u|) := by linarith [Real.add_one_le_exp (3 / 10 * |u|)]
  have hu := abs_nonneg u
  rw [show timeKer ε u - Real.exp (-(ε * u)) * timeKer ε u = (1 - Real.exp (-(ε * u))) * timeKer ε u by ring, abs_mul, abs_of_nonneg h0]
  calc _ ≤ ε * |u| * Real.exp (ε * |u|) * (3 / 2 * Real.exp (-|u|)) := mul_le_mul h2 h1 h0 (by positivity)
    _ ≤ ε * (10 / 3 * Real.exp (3 / 10 * |u|)) * Real.exp (1 / 5 * |u|) * (3 / 2 * Real.exp (-|u|)) := by gcongr
    _ = 5 * ε * (Real.exp (3 / 10 * |u|) * Real.exp (1 / 5 * |u|) * Real.exp (-|u|)) := by ring
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

end

/-- `∫₀ᴸ e^{-a|t'-t|} dt' ≤ 2/a`. -/
theorem integral_exp_abs_le {a t L : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (htL : t ≤ L) : ∫ t' in (0 : ℝ)..L, Real.exp (-(a * |t' - t|)) ≤ 2 / a := by
  have hc : Continuous fun t' => Real.exp (-(a * |t' - t|)) := by fun_prop
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t L)]
  have e1 : ∫ t' in (0 : ℝ)..t, Real.exp (-(a * |t' - t|)) = a⁻¹ * Real.exp (a * (t - t)) - a⁻¹ * Real.exp (a * (0 - t)) := by
    rw [integral_congr (g := fun t' => Real.exp (a * (t' - t))) fun t' h => by
      rw [uIcc_of_le ht] at h
      simp only [abs_of_nonpos (sub_nonpos.2 h.2)]; congr 1; ring]
    refine integral_eq_sub_of_hasDerivAt (f := fun t' => a⁻¹ * Real.exp (a * (t' - t))) (fun x _ => ?_) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    refine (((((hasDerivAt_id x).sub_const t).const_mul a).exp).const_mul a⁻¹).congr_deriv ?_
    simp only [id]; field_simp
  have e2 : ∫ t' in t..L, Real.exp (-(a * |t' - t|)) = -a⁻¹ * Real.exp (-(a * (L - t))) - -a⁻¹ * Real.exp (-(a * (t - t))) := by
    rw [integral_congr (g := fun t' => Real.exp (-(a * (t' - t)))) fun t' h => by
      rw [uIcc_of_le htL] at h
      simp only [abs_of_nonneg (sub_nonneg.2 h.1)]]
    refine integral_eq_sub_of_hasDerivAt (f := fun t' => -a⁻¹ * Real.exp (-(a * (t' - t)))) (fun x _ => ?_) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    refine ((((((hasDerivAt_id x).sub_const t).const_mul a).neg).exp).const_mul (-a⁻¹)).congr_deriv ?_
    change -a⁻¹ * (Real.exp (-(a * (x - t))) * -(a * 1)) = Real.exp (-(a * (x - t)))
    field_simp
  rw [e1, e2, sub_self, mul_zero, neg_zero, Real.exp_zero]
  have h1 : 0 ≤ a⁻¹ * Real.exp (a * (0 - t)) := by positivity
  have h2 : 0 ≤ a⁻¹ * Real.exp (-(a * (L - t))) := by positivity
  have h3 : 2 / a = a⁻¹ + a⁻¹ := by ring
  linarith

/-- The integral of the kernel over `t'`. -/
theorem abs_integral_timeKer_sub_le {ε t L : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 5) (ht : 0 ≤ t) (htL : t ≤ L) :
    |(∫ t' in (0 : ℝ)..L, timeKer ε (t' - t)) - 1| ≤ 20 * ε + Real.exp (-t) + Real.exp (-(L - t)) := by
  obtain ⟨a1, a2, a3⟩ := alpha_facts hε hε1
  set α := alphaExp ε with hα
  have hα0 : 0 < α := by linarith
  have b1 : 3 - 6 / α ≤ 0 := by
    have : 3 ≤ 6 / α := by rw [le_div_iff₀ hα0]; linarith
    linarith
  have b2 : -1 ≤ 3 - 6 / α := by
    have : 6 / α ≤ 4 := by rw [div_le_iff₀ hα0]; linarith
    linarith
  let G : ℝ → ℝ := fun u => (1 + Real.exp (-(α * u))) ^ (3 - 6 / α)
  have hG (u : ℝ) : HasDerivAt G (Real.exp (-(ε * u)) * timeKer ε u) u := by
    have h1 : HasDerivAt (fun u => 1 + Real.exp (-(α * u))) (Real.exp (-(α * u)) * -(α * 1)) u := (((hasDerivAt_id u).const_mul α).neg.exp).const_add 1
    refine (h1.rpow_const (Or.inl (by positivity))).congr_deriv ?_
    have h2 : Real.exp (-(ε * u)) * Real.exp ((ε - α) * u) = Real.exp (-(α * u)) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : α * (3 - 6 / α) = -(6 - 3 * α) := by field_simp; ring
    rw [timeKer, ← hα, show 3 - 6 / α - 1 = 2 - 6 / α by ring]
    linear_combination -(Real.exp (-(α * u)) * (1 + Real.exp (-(α * u))) ^ (2 - 6 / α)) * h3 -
      (6 - 3 * α) * (1 + Real.exp (-(α * u))) ^ (2 - 6 / α) * h2
  have hk := continuous_timeKer ε
  have c1 : Continuous fun t' => timeKer ε (t' - t) := hk.comp (by fun_prop)
  have c2 : Continuous fun t' => Real.exp (-(ε * (t' - t))) * timeKer ε (t' - t) := (by fun_prop : Continuous fun t' => Real.exp (-(ε * (t' - t)))).mul c1
  have hI : ∫ t' in (0 : ℝ)..L, Real.exp (-(ε * (t' - t))) * timeKer ε (t' - t) = G (L - t) - G (0 - t) :=
    integral_eq_sub_of_hasDerivAt (f := fun t' => G (t' - t)) (fun x _ => (hG (x - t)).comp_sub_const x t) (c2.intervalIntegrable _ _)
  have g1 : G (L - t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.exp_pos (-(α * (L - t)))]) b1
  have g2 : 1 - Real.exp (-(L - t)) ≤ G (L - t) := by
    have h1 : Real.exp (-(α * (L - t))) ≤ Real.exp (-(L - t)) := Real.exp_le_exp.2 (by nlinarith)
    have h2 : 0 < Real.exp (-(α * (L - t))) := Real.exp_pos _
    have h3 : (1 + Real.exp (-(α * (L - t)))) ^ (-1 : ℝ) ≤ G (L - t) := Real.rpow_le_rpow_of_exponent_le (by linarith) b2
    have h4 : 1 - Real.exp (-(α * (L - t))) ≤ (1 + Real.exp (-(α * (L - t)))) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← one_div, le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  have g3 : 0 ≤ G (0 - t) := by positivity
  have g4 : G (0 - t) ≤ Real.exp (-t) := by
    have h1 : G (0 - t) ≤ Real.exp (α * t) ^ (3 - 6 / α) := by
      refine Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) ?_ b1
      rw [show -(α * (0 - t)) = α * t by ring]; linarith
    refine h1.trans ?_
    rw [← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have h2 : α * t * (3 - 6 / α) = -(6 - 3 * α) * t := by field_simp; ring
    rw [h2]; nlinarith
  have hd : |(∫ t' in (0 : ℝ)..L, timeKer ε (t' - t)) - ∫ t' in (0 : ℝ)..L, Real.exp (-(ε * (t' - t))) * timeKer ε (t' - t)| ≤ 20 * ε := by
    rw [← integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (g := fun t' => 5 * ε * Real.exp (-(1 / 2 * |t' - t|))) (ht.trans htL)
      (.of_forall fun x _ => abs_timeKer_sub_le hε hε1 (x - t)) ((by fun_prop : Continuous _).intervalIntegrable _ _)).trans ?_
    rw [intervalIntegral.integral_const_mul]
    have := mul_le_mul_of_nonneg_left (integral_exp_abs_le (a := 1 / 2) (by norm_num) ht htL) (show 0 ≤ 5 * ε by positivity)
    linarith
  rw [hI] at hd
  have := abs_le.1 hd
  rw [abs_le]
  constructor <;> linarith [Real.exp_pos (-t), Real.exp_pos (-(L - t))]

private theorem integral_add₃ {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) (L : ℝ) :
    ∫ t in (0 : ℝ)..L, (f t + g t + h t) = (∫ t in (0 : ℝ)..L, f t) + (∫ t in (0 : ℝ)..L, g t) + ∫ t in (0 : ℝ)..L, h t := by
  have e := intervalIntegral.integral_add ((hf.add hg).intervalIntegrable (μ := volume) 0 L) (hh.intervalIntegrable (μ := volume) 0 L)
  have e' := intervalIntegral.integral_add (hf.intervalIntegrable (μ := volume) 0 L) (hg.intervalIntegrable (μ := volume) 0 L)
  simp only [Pi.add_apply] at e
  rw [e, e']

/-- Integration over the first level. -/
theorem abs_integral_sub_le {F : ℝ → ℝ} {L Λ a b c : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b) (hc : 0 ≤ c) (hF : IntervalIntegrable F volume 0 L)
    (h : ∀ t ∈ Icc 0 L, |F t - Λ| ≤ a + b * Real.exp (-(1 / 2 * t)) + c * Real.exp (-(L - t))) : |(∫ t in (0 : ℝ)..L, F t) - Λ * L| ≤ a * L + 2 * b + c := by
  have e0 : ∫ _t in (0 : ℝ)..L, Λ = Λ * L := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [← e0, ← integral_sub hF intervalIntegrable_const, ← Real.norm_eq_abs]
  have i1 : Continuous fun t : ℝ => b * Real.exp (-(1 / 2 * t)) := by fun_prop
  have i2 : Continuous fun t : ℝ => c * Real.exp (-(L - t)) := by fun_prop
  have i0 : Continuous fun _ : ℝ => a := continuous_const
  refine (norm_integral_le_of_norm_le (g := fun t => a + b * Real.exp (-(1 / 2 * t)) + c * Real.exp (-(L - t))) hL
    (.of_forall fun x hx => h x ⟨hx.1.le, hx.2⟩) (((i0.add i1).add i2).intervalIntegrable _ _)).trans ?_
  refine (integral_add₃ i0 i1 i2 L).trans_le ?_
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul, mul_comm L a]
  have e1 : ∫ t in (0 : ℝ)..L, Real.exp (-(1 / 2 * t)) = -2 * Real.exp (-(1 / 2 * L)) - -2 * Real.exp (-(1 / 2 * 0)) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun t => -2 * Real.exp (-(1 / 2 * t))) (fun x _ => ?_) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    refine ((((hasDerivAt_id x).const_mul (1 / 2)).neg.exp).const_mul (-2)).congr_deriv ?_
    change -2 * (Real.exp (-(1 / 2 * x)) * -(1 / 2 * 1)) = Real.exp (-(1 / 2 * x))
    ring
  have e2 : ∫ t in (0 : ℝ)..L, Real.exp (-(L - t)) = Real.exp (-(L - L)) - Real.exp (-(L - 0)) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun t => Real.exp (-(L - t))) (fun x _ => ?_) ((by fun_prop : Continuous _).intervalIntegrable _ _)
    refine (((hasDerivAt_id x).const_sub L).neg.exp).congr_deriv ?_
    change Real.exp (-(L - x)) * - -1 = Real.exp (-(L - x))
    ring
  have k1 : ∫ t in (0 : ℝ)..L, Real.exp (-(1 / 2 * t)) ≤ 2 := by
    rw [e1, mul_zero, neg_zero, Real.exp_zero]; linarith [Real.exp_pos (-(1 / 2 * L))]
  have k2 : ∫ t in (0 : ℝ)..L, Real.exp (-(L - t)) ≤ 1 := by
    rw [e2, sub_self, neg_zero, Real.exp_zero]; linarith [Real.exp_pos (-(L - 0))]
  have := mul_le_mul_of_nonneg_left k1 hb
  have := mul_le_mul_of_nonneg_left k2 hc
  linarith

/-- Integration over both levels. -/
theorem abs_double_integral_sub_le {ε L Λ P Q η : ℝ} {H : ℝ × ℝ → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 5) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hH : Continuous H) (h : ∀ t ∈ Icc 0 L, ∀ t' ∈ Icc 0 L,
      |H (t, t') - Λ * timeKer ε (t' - t)| ≤ P * Real.exp (-(1 / 4 * |t' - t|)) + Q * (Real.exp (-(1 / 2 * t)) * Real.exp (-(1 / 2 * t'))) + η) :
    |(∫ t in (0 : ℝ)..L, ∫ t' in (0 : ℝ)..L, H (t, t')) - Λ * L| ≤ (8 * P + η * L + 20 * Λ * ε) * L + 2 * (2 * Q + Λ) + Λ := by
  have hF : Continuous fun t => ∫ t' in (0 : ℝ)..L, H (t, t') := continuous_parametric_intervalIntegral_of_continuous' (f := fun t t' => H (t, t')) hH 0 L
  refine abs_integral_sub_le hL (by positivity) hΛ (hF.intervalIntegrable _ _) fun t ht => ?_
  have c1 : Continuous fun t' => H (t, t') := hH.comp (by fun_prop)
  have c2 : Continuous fun t' => Λ * timeKer ε (t' - t) := continuous_const.mul ((continuous_timeKer ε).comp (by fun_prop))
  have j1 : Continuous fun t' : ℝ => P * Real.exp (-(1 / 4 * |t' - t|)) := by fun_prop
  have j2 : Continuous fun t' : ℝ => Q * (Real.exp (-(1 / 2 * t)) * Real.exp (-(1 / 2 * t'))) := by fun_prop
  have j3 : Continuous fun _ : ℝ => η := continuous_const
  have hd : |(∫ t' in (0 : ℝ)..L, H (t, t')) - ∫ t' in (0 : ℝ)..L, Λ * timeKer ε (t' - t)| ≤ 8 * P + 2 * Q * Real.exp (-(1 / 2 * t)) + η * L := by
    rw [← integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hL (.of_forall fun x hx => h t ht x ⟨hx.1.le, hx.2⟩) (((j1.add j2).add j3).intervalIntegrable _ _)).trans ?_
    refine (integral_add₃ j1 j2 j3 L).trans_le ?_
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, sub_zero, smul_eq_mul, mul_comm L η]
    have k1 := mul_le_mul_of_nonneg_left (integral_exp_abs_le (a := 1 / 4) (by norm_num) ht.1 ht.2) hP
    have k2 := abs_integral_sub_le (F := fun t => Real.exp (-(1 / 2 * t))) (L := L) (Λ := 0) (a := 0) (b := 1) (c := 0) hL zero_le_one le_rfl
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(1 / 2 * t))).intervalIntegrable _ _) fun x _ => by
        rw [sub_zero, abs_of_pos (Real.exp_pos _)]; linarith
    have k3 : ∫ t' in (0 : ℝ)..L, Real.exp (-(1 / 2 * t')) ≤ 2 := by linarith [le_abs_self ((∫ t' in (0 : ℝ)..L, Real.exp (-(1 / 2 * t'))) - 0 * L)]
    have k4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k3 (Real.exp_pos (-(1 / 2 * t))).le) hQ
    linarith
  have hk := mul_le_mul_of_nonneg_left (abs_integral_timeKer_sub_le hε hε1 ht.1 ht.2) hΛ
  rw [intervalIntegral.integral_const_mul] at hd
  have e1 : Real.exp (-t) ≤ Real.exp (-(1 / 2 * t)) := Real.exp_le_exp.2 (by linarith [ht.1])
  have e2 := mul_le_mul_of_nonneg_left e1 hΛ
  set I := ∫ t' in (0 : ℝ)..L, timeKer ε (t' - t)
  have e3 : |Λ * I - Λ| ≤ Λ * (20 * ε + Real.exp (-t) + Real.exp (-(L - t))) := by
    rw [show Λ * I - Λ = Λ * (I - 1) by ring, abs_mul, abs_of_nonneg hΛ]; exact hk
  have e4 := abs_sub_le (∫ t' in (0 : ℝ)..L, H (t, t')) (Λ * I) Λ
  linarith

end Phi44Eps.Proofs.LowerConst
