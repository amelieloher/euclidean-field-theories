module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The supremum of a smoothed field

Paper `paper/phi44eps.tex`, lines 3064–3074: the amplitude of `K_{r/2} f` for a random field `f` with exponential moments. The paper bounds the supremum by the values of `f` on a mesh of size `r`. Here no mesh is needed: if
`|L(x)| ≤ b (1 + ρ(x)/r)⁻ᴹ`, then Hölder's inequality with the weights `|L(z-w)|` gives
`(|∑_w L(z-w) f(w)| / (1 + ρ'(z)/r))ᴹ ≤ ‖L‖₁ᴹ⁻¹ b ∑_w (1 + ρ'(w)/r)⁻ᴹ |f(w)|ᴹ`, and the right side does not depend on `z` (`lintegral_iSup_conv_le`). Hölder's inequality for sums is the generalisation to all powers of a lemma
of `S9/LatticeChain/Growth.lean`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ObsSize

private theorem sum_pow_le {ι : Type*} (n : ℕ) (B : Finset ι) (w a : ι → ℝ≥0∞) : (∑ i ∈ B, w i * a i) ^ (n + 1) ≤ (∑ i ∈ B, w i) ^ n * ∑ i ∈ B, w i * a i ^ (n + 1) := by
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h := ENNReal.inner_le_weight_mul_Lp_of_nonneg B (p := ((n + 1 : ℕ) : ℝ)) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) w a
  have h1 := pow_le_pow_left₀ zero_le h (n + 1)
  refine h1.trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have e1 : (1 - (((n + 1 : ℕ) : ℝ))⁻¹) * ((n + 1 : ℕ) : ℝ) = (n : ℝ) := by
    rw [sub_mul, inv_mul_cancel₀ hn.ne']
    push_cast
    ring
  rw [e1, inv_mul_cancel₀ hn.ne', ENNReal.rpow_one, ENNReal.rpow_natCast]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.rpow_natCast]

/-- Hölder's inequality for a weighted sum. -/
theorem tsum_pow_le {ι : Type*} (n : ℕ) (w a : ι → ℝ≥0∞) : (∑' i, w i * a i) ^ (n + 1) ≤ (∑' i, w i) ^ n * ∑' i, w i * a i ^ (n + 1) := by
  have h1 : Tendsto (fun B : Finset ι => (∑ i ∈ B, w i * a i) ^ (n + 1)) atTop (𝓝 ((∑' i, w i * a i) ^ (n + 1))) :=
    (ENNReal.continuous_pow (n + 1)).continuousAt.tendsto.comp ENNReal.summable.hasSum
  refine le_of_tendsto' h1 fun B => (sum_pow_le n B w a).trans ?_
  gcongr <;> exact ENNReal.sum_le_tsum B

/-- The moments of a variable with two exponential moments. -/
theorem lintegral_abs_pow_le {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → ℝ} {c : ℝ} (h1 : Integrable (fun ω => Real.exp (f ω)) ν) (h2 : Integrable (fun ω => Real.exp (-f ω)) ν)
    (h1' : ∫ ω, Real.exp (f ω) ∂ν ≤ c) (h2' : ∫ ω, Real.exp (-f ω) ∂ν ≤ c) (M : ℕ) : ∫⁻ ω, ENNReal.ofReal |f ω| ^ M ∂ν ≤ ENNReal.ofReal (2 * M.factorial * c) := by
  have h0 (ω : Ω) : |f ω| ^ M ≤ M.factorial * (Real.exp (f ω) + Real.exp (-f ω)) := by
    have h3 := Real.pow_div_factorial_le_exp |f ω| (abs_nonneg _) M
    rw [div_le_iff₀ (by positivity)] at h3
    refine h3.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases abs_cases (f ω) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · linarith [Real.exp_pos (-f ω)]
    · linarith [Real.exp_pos (f ω)]
  have hi : Integrable (fun ω => M.factorial * (Real.exp (f ω) + Real.exp (-f ω))) ν := (h1.add h2).const_mul _
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (M.factorial * (Real.exp (f ω) + Real.exp (-f ω))) ∂ν := lintegral_mono fun ω => by
        rw [← ENNReal.ofReal_pow (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (h0 ω)
    _ = ENNReal.ofReal (∫ ω, M.factorial * (Real.exp (f ω) + Real.exp (-f ω)) ∂ν) := (ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, integral_add h1 h2]
        nlinarith [(by positivity : (0 : ℝ) < M.factorial)]

/-- **The supremum of a smoothed field.** -/
theorem lintegral_iSup_conv_le {X : Type} [AddCommGroup X] [Countable X] (M : ℕ) (hM : 6 ≤ M) {ρ ρ' : X → ℝ} (hρ : ∀ x, 0 ≤ ρ x) (hρ' : ∀ x, 0 ≤ ρ' x) (htri : ∀ z w, ρ' w ≤ ρ (z - w) + ρ' z) {r b S J : ℝ} (hr : 0 < r)
    (hb : 0 ≤ b) {L : X → ℝ} (hL : ∀ x, |L x| ≤ b * ((1 + ρ x / r) ^ M)⁻¹) (hS : ∑' x, ENNReal.ofReal |L x| ≤ ENNReal.ofReal S)
    (hJ : ∑' w, ENNReal.ofReal ((1 + ρ' w / r) ^ 6)⁻¹ ≤ ENNReal.ofReal J) {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ω → X → ℝ} (hf : Measurable f) {E : ℝ≥0∞}
    (hE : ∀ w, ∫⁻ ω, ENNReal.ofReal |f ω w| ^ M ∂ν ≤ E) :
    ∫⁻ ω, (⨆ z, ENNReal.ofReal (|∑' w, L (z - w) * f ω w| / (1 + ρ' z / r))) ^ M ∂ν ≤ ENNReal.ofReal S ^ (M - 1) * (ENNReal.ofReal b * (ENNReal.ofReal J * E)) := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  have hw (z : X) : 0 < 1 + ρ' z / r := by have := div_nonneg (hρ' z) hr.le; linarith
  have hv (x : X) : 0 < 1 + ρ x / r := by have := div_nonneg (hρ x) hr.le; linarith
  have hw1 (z : X) : 1 ≤ 1 + ρ' z / r := by have := div_nonneg (hρ' z) hr.le; linarith
  have key (ω : Ω) (z : X) : ENNReal.ofReal (|∑' w, L (z - w) * f ω w| / (1 + ρ' z / r)) ^ (n + 1) ≤
      ENNReal.ofReal S ^ n * (ENNReal.ofReal b * ∑' w, ENNReal.ofReal ((1 + ρ' w / r) ^ 6)⁻¹ * ENNReal.ofReal |f ω w| ^ (n + 1)) := by
    have h1 : ENNReal.ofReal |∑' w, L (z - w) * f ω w| ≤ ∑' w, ENNReal.ofReal |L (z - w)| * ENNReal.ofReal |f ω w| := by
      have h2 := enorm_tsum_le_tsum_enorm (f := fun w => L (z - w) * f ω w)
      simpa only [Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)] using h2
    have h2 : ∑' w, ENNReal.ofReal |L (z - w)| ≤ ENNReal.ofReal S := ((Equiv.subLeft z).tsum_eq fun x => ENNReal.ofReal |L x|).trans_le hS
    have h3 (w : X) : ENNReal.ofReal ((1 + ρ' z / r) ^ (n + 1))⁻¹ * ENNReal.ofReal |L (z - w)| ≤ ENNReal.ofReal b * ENNReal.ofReal ((1 + ρ' w / r) ^ 6)⁻¹ := by
      rw [← ENNReal.ofReal_mul (by have := hw z; positivity), ← ENNReal.ofReal_mul hb]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : 1 + ρ' w / r ≤ (1 + ρ' z / r) * (1 + ρ (z - w) / r) := by
        have h5 : ρ' w / r ≤ ρ (z - w) / r + ρ' z / r := by rw [← add_div]; exact div_le_div_of_nonneg_right (htri z w) hr.le
        nlinarith [mul_nonneg (div_nonneg (hρ' z) hr.le) (div_nonneg (hρ (z - w)) hr.le)]
      have h6 : ((1 + ρ' z / r) ^ (n + 1))⁻¹ * ((1 + ρ (z - w) / r) ^ (n + 1))⁻¹ ≤ ((1 + ρ' w / r) ^ 6)⁻¹ := by
        rw [← mul_inv, ← mul_pow]
        refine inv_anti₀ (pow_pos (hw w) 6) ((pow_le_pow_right₀ (hw1 w) hM).trans (pow_le_pow_left₀ (hw w).le h4 _))
      have h7 := mul_le_mul_of_nonneg_left (hL (z - w)) (inv_pos.2 (pow_pos (hw z) (n + 1))).le
      have h8 := mul_le_mul_of_nonneg_left h6 hb
      linarith
    calc _ = ENNReal.ofReal ((1 + ρ' z / r) ^ (n + 1))⁻¹ * ENNReal.ofReal |∑' w, L (z - w) * f ω w| ^ (n + 1) := by
          rw [← ENNReal.ofReal_pow (div_nonneg (abs_nonneg _) (hw z).le), ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (inv_pos.2 (pow_pos (hw z) _)).le, div_pow, div_eq_inv_mul]
      _ ≤ ENNReal.ofReal ((1 + ρ' z / r) ^ (n + 1))⁻¹ * (ENNReal.ofReal S ^ n * ∑' w, ENNReal.ofReal |L (z - w)| * ENNReal.ofReal |f ω w| ^ (n + 1)) := by
          refine mul_le_mul_right ((pow_le_pow_left₀ zero_le h1 _).trans ((tsum_pow_le n _ _).trans (mul_le_mul_left (pow_le_pow_left₀ zero_le h2 _) _))) _
      _ = ENNReal.ofReal S ^ n * ∑' w, ENNReal.ofReal ((1 + ρ' z / r) ^ (n + 1))⁻¹ * ENNReal.ofReal |L (z - w)| * ENNReal.ofReal |f ω w| ^ (n + 1) := by
          rw [mul_left_comm, ← ENNReal.tsum_mul_left]
          simp only [mul_assoc]
      _ ≤ _ := by
          refine mul_le_mul_right ?_ _
          rw [← ENNReal.tsum_mul_left]
          refine ENNReal.tsum_le_tsum fun w => ?_
          rw [← mul_assoc]
          exact mul_le_mul_left (h3 w) _
  have hm (w : X) : Measurable fun ω => ENNReal.ofReal |f ω w| ^ (n + 1) :=
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((measurable_pi_apply w).comp hf))).pow_const _
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal S ^ n * (ENNReal.ofReal b * ∑' w, ENNReal.ofReal ((1 + ρ' w / r) ^ 6)⁻¹ * ENNReal.ofReal |f ω w| ^ (n + 1)) ∂ν := by
        refine lintegral_mono fun ω => ?_
        rw [ENNReal.iSup_pow]
        exact iSup_le (key ω)
    _ = ENNReal.ofReal S ^ n * (ENNReal.ofReal b * ∑' w, ENNReal.ofReal ((1 + ρ' w / r) ^ 6)⁻¹ * ∫⁻ ω, ENNReal.ofReal |f ω w| ^ (n + 1) ∂ν) := by
        have h1 : Measurable fun ω => ∑' w, ENNReal.ofReal ((1 + ρ' w / r) ^ 6)⁻¹ * ENNReal.ofReal |f ω w| ^ (n + 1) := Measurable.tsum fun w => (hm w).const_mul _
        rw [lintegral_const_mul _ (h1.const_mul _), lintegral_const_mul _ h1, lintegral_tsum fun w => ((hm w).const_mul _).aemeasurable]
        simp only [lintegral_const_mul _ (hm _)]
    _ ≤ _ := by
        rw [Nat.add_sub_cancel]
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        calc _ ≤ ∑' w, ENNReal.ofReal ((1 + ρ' w / r) ^ 6)⁻¹ * E := ENNReal.tsum_le_tsum fun w => mul_le_mul_right (hE w) _
          _ ≤ _ := by
            rw [ENNReal.tsum_mul_right]
            exact mul_le_mul_left hJ _

end Phi44Eps.Proofs.ObsSize
