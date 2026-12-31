module

public import Phi44Eps.Statements.Foundations.FndA.LeeYang
import Phi44Eps.Proofs.Foundations.LogLaplace.Derivative
import Phi44Eps.Proofs.Foundations.LogLaplace.Series
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The cumulants of a law with a product formula

Proof of `NewmanProductCumulants.Stmt` (e.ferro.LYcum, paper line 839): comparison of the power series at zero of `log E[e^{tX}]` and of `vt²/2 + ∑_j log(1 + u_j t²)`.
-/

open Finset MeasureTheory
open scoped ContDiff

namespace Phi44Eps.Proofs

namespace LogLaplace

variable {ν : Measure ℝ} {v : ℝ} {u : ℕ → ℝ}

private theorem integrable_exp_mul (h : IsNewmanProduct ν v u) (t : ℝ) : Integrable (fun s => Real.exp (t * s)) ν := by
  refine (h.expMoments |t|).mono' (by fun_prop) (.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← abs_mul]
  exact Real.exp_le_exp.mpr (le_abs_self _)

/-- The derivatives at zero of `log E[e^{tX}]` are the cumulants. -/
private theorem iteratedDeriv_log (h : IsNewmanProduct ν v u) (n : ℕ) (hn : 1 ≤ n) :
    iteratedDeriv n (fun t => Real.log (∫ s, Real.exp (t * s) ∂ν)) 0 = jointCumulant ν fun (_ : Fin n) s => s := by
  have := h.isProbabilityMeasure
  obtain ⟨hK, hD⟩ := jointCumulantDerivative ℝ ν Unit (fun _ s => s) (fun _ => aemeasurable_id')
    (fun t => by simpa using integrable_exp_mul h (t ()))
  have hd := (hD n hn (fun _ => ()) 0).2
  have ht : (ν.tilted fun s => ∑ k : Unit, (0 : Unit → ℝ) k * s) = ν := by
    simp only [Pi.zero_apply, zero_mul, sum_const_zero, tilted_const]
  rw [ht] at hd
  rw [← hd]
  let g : ℝ →L[ℝ] (Unit → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have he : (fun t => Real.log (∫ s, Real.exp (t * s) ∂ν)) = logLaplace ν (fun (_ : Unit) s => s) ∘ g := by
    funext t
    simp [logLaplace, g]
  rw [iteratedDeriv_eq_iteratedFDeriv, he, g.iteratedFDeriv_comp_right hK 0 (by exact_mod_cast le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  congr 1

/-- The logarithm of the product formula at a real argument. -/
private theorem log_eq (h : IsNewmanProduct ν v u) (t : ℝ) :
    Real.log (∫ s, Real.exp (t * s) ∂ν) = v / 2 * t ^ 2 + ∑' j, Real.log (1 + u j * t ^ 2) := by
  have hpos (j : ℕ) : 0 < 1 + u j * t ^ 2 := add_pos_of_pos_of_nonneg one_pos (mul_nonneg (h.nonneg_seq j) (sq_nonneg t))
  have hs : Summable fun j => Real.log (1 + u j * t ^ 2) := Real.summable_log_one_add_of_summable (h.summable.mul_right _)
  have hm : ((∏' j, (1 + u j * t ^ 2) : ℝ) : ℂ) = ∏' j, ((1 + u j * t ^ 2 : ℝ) : ℂ) :=
    (Real.multipliable_one_add_of_summable (h.summable.mul_right _)).map_tprod Complex.ofRealHom Complex.continuous_ofReal
  have hc : ((∫ s, Real.exp (t * s) ∂ν : ℝ) : ℂ) = ((Real.exp (v * t ^ 2 / 2) * ∏' j, (1 + u j * t ^ 2) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    rw [Complex.ofReal_mul, hm]
    push_cast
    exact (h.transform t).2
  rw [Complex.ofReal_inj.mp hc, ← Real.rexp_tsum_eq_tprod hpos hs, ← Real.exp_add, Real.log_exp]
  ring

/-- The coefficient of `t^{2(k+1)}` in the power series of `log E[e^{tX}]`. -/
private noncomputable def coefficient (v : ℝ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  (if k = 0 then v / 2 else 0) + (-1) ^ k * (∑' j, u j ^ (k + 1)) / (k + 1)

private theorem index_injective : Function.Injective fun k : ℕ => 2 * (k + 1) := fun a b h => by
  simp only at h
  omega

private theorem cumulant_eq (h : IsNewmanProduct ν v u) (n : ℕ) (hn : 1 ≤ n) :
    jointCumulant ν (fun (_ : Fin n) s => s) = n.factorial * Function.extend (fun k : ℕ => 2 * (k + 1)) (coefficient v u) 0 n := by
  have hP : 0 ≤ ∑' j, u j := tsum_nonneg h.nonneg_seq
  have hr : 0 < 1 / (1 + ∑' j, u j) := by positivity
  rw [← iteratedDeriv_log h n hn]
  refine iteratedDeriv_of_hasSum hr (fun t ht => ?_) n
  rw [lt_div_iff₀ (by positivity)] at ht
  have hx1 : (∑' j, u j) * t ^ 2 < 1 := by
    have h0 := abs_nonneg t
    have h1 : |t| ≤ 1 := by nlinarith only [ht, h0, mul_nonneg h0 hP]
    rw [← sq_abs]
    nlinarith only [ht, h0, h1, mul_nonneg (mul_nonneg h0 hP) (sub_nonneg.mpr h1)]
  rw [log_eq h]
  have h1 : HasSum (fun k : ℕ => if k = 0 then v / 2 * t ^ 2 else 0) (v / 2 * t ^ 2) := hasSum_ite_eq 0 _
  have h2 := h1.add (hasSum_tsum_log h.nonneg_seq h.summable (sq_nonneg t) hx1)
  rw [← hasSum_extend_zero index_injective] at h2
  refine h2.congr_fun fun m => ?_
  by_cases hm : ∃ k : ℕ, 2 * (k + 1) = m
  · obtain ⟨k, rfl⟩ := hm
    rw [index_injective.extend_apply, index_injective.extend_apply, coefficient, pow_mul]
    by_cases hk : k = 0
    · subst hk
      simp
      ring
    · simp only [hk, ite_false]
      ring
  · rw [Function.extend_apply' _ _ _ hm, Function.extend_apply' _ _ _ hm, Pi.zero_apply, zero_mul]

private theorem cumulant_even (h : IsNewmanProduct ν v u) (k : ℕ) :
    jointCumulant ν (fun (_ : Fin (2 * (k + 1))) s => s) = (2 * (k + 1)).factorial * coefficient v u k := by
  rw [cumulant_eq h _ (by omega)]
  congr 1
  exact index_injective.extend_apply _ _ k

private theorem cumulant_odd (h : IsNewmanProduct ν v u) (n : ℕ) : jointCumulant ν (fun (_ : Fin (2 * n + 1)) s => s) = 0 := by
  rw [cumulant_eq h _ (by omega), Function.extend_apply' _ _ _ (by rintro ⟨k, hk⟩; omega), Pi.zero_apply, mul_zero]

/-- `∑_j u_j^{k+2} ≤ (∑_j u_j²)^{(k+2)/2}`. -/
private theorem tsum_pow_le (hu : ∀ j, 0 ≤ u j) (hs : Summable u) (k : ℕ) :
    ∑' j, u j ^ (k + 2) ≤ (∑' j, u j ^ 2) ^ (((k + 2 : ℕ) : ℝ) / 2) := by
  have h2 : Summable fun j => u j ^ 2 := summable_pow_succ hu hs 1
  have hp : 0 ≤ ∑' j, u j ^ 2 := tsum_nonneg fun j => sq_nonneg _
  have hle (j : ℕ) : u j ≤ √(∑' j, u j ^ 2) := Real.le_sqrt_of_sq_le (h2.le_tsum j fun i _ => sq_nonneg _)
  calc
    _ ≤ ∑' j, √(∑' j, u j ^ 2) ^ k * u j ^ 2 := by
      refine (summable_pow_succ hu hs (k + 1)).tsum_le_tsum (fun j => ?_) (h2.mul_left _)
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu j) (hle j) k) (sq_nonneg _)
    _ = √(∑' j, u j ^ 2) ^ (k + 2) := by
      rw [tsum_mul_left, pow_add, Real.sq_sqrt hp]
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hp]
      congr 1
      ring

end LogLaplace

open LogLaplace

/-- The cumulants of a law with the product formula of Newman. -/
public theorem newmanProductCumulants : NewmanProductCumulants.Stmt := by
  intro ν v u h
  have hodd := cumulant_odd h
  refine ⟨?_, hodd, fun n hn => ?_⟩
  · have h1 := hodd 0
    rw [jointCumulant_fin_one] at h1
    have h2 := cumulant_even h 0
    rw [show (fun (_ : Fin (2 * (0 + 1))) (s : ℝ) => s) = fun (_ : Fin 2) s => s from rfl, jointCumulant_fin_two] at h2
    simp only [h1, mul_zero, sub_zero, coefficient] at h2
    simp only [sq, h2]
    simp [Nat.factorial]
    ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h4 : -jointCumulant ν (fun (_ : Fin 4) s => s) / 12 = ∑' j, u j ^ 2 := by
      have h4 := cumulant_even h 1
      rw [show (fun (_ : Fin (2 * (1 + 1))) (s : ℝ) => s) = fun (_ : Fin 4) s => s from rfl] at h4
      rw [h4]
      simp [Nat.factorial, coefficient]
      ring
    refine ⟨summable_pow_succ h.nonneg_seq h.summable (k + 1), ?_, ?_⟩
    · have hf : ((2 * (k + 2)).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hs : (-1 : ℝ) ^ (k + 1) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; simp
      have hc := cumulant_even h (k + 1)
      change jointCumulant ν (fun (_ : Fin (2 * (k + 2))) s => s) = (2 * (k + 2)).factorial * _ at hc
      rw [hc, coefficient, ite_eq_right (Nat.succ_ne_zero k), zero_add, Nat.add_succ_sub_one, mul_left_comm,
        mul_div_cancel_left₀ _ hf, ← mul_div_assoc, ← mul_assoc, hs, one_mul]
      push_cast
      ring_nf
    · rw [h4]
      exact div_le_div_of_nonneg_right (tsum_pow_le h.nonneg_seq h.summable k) (Nat.cast_nonneg _)

end Phi44Eps.Proofs
