module

public import KPZ.Defs.Semigroup
import KPZ.Proofs.Foundations.FormBound.Action
import KPZ.Proofs.Foundations.FeynmanKac.Measurability
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Iterating a short-time kernel estimate

Composition propagates a bound with exponent `2 * (Λ + δ) * s` from all
sufficiently small steps to every positive time. Taking `δ → 0` then recovers
the exponent in Step 3 of the proof of Lemma 8.4.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.Foundations.FormBound

private theorem measurable_action {n : ℕ} {V : (Fin n → Plane) → ℝ}
    (hV : Measurable V) (α : Fin n → Plane) (s : ℝ)
    {g : (Fin n → Plane) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun x => ∫⁻ y, feynmanKacKernel V α s x y * g y) := by
  have hk := (feynmanKacMeasurability n V hV :
    Measurable (fun p : (ℝ × (Fin n → Plane)) × ((Fin n → Plane) × (Fin n → Plane)) =>
      feynmanKacKernel V p.1.2 p.1.1 p.2.1 p.2.2)).comp
      (measurable_prodMk_left (x := (s, α)))
  exact (hk.mul (hg.comp measurable_snd)).lintegral_prod_right'

/-- The semigroup law extends an exponential norm bound from short times. -/
public theorem kernel_bound_of_small_times {n : ℕ} {V : (Fin n → Plane) → ℝ}
    (hV : Measurable V) {K : ℝ} (hK : ∀ x, |V x| ≤ K)
    (α : Fin n → Plane) (Λ : ℝ)
    (hsmall : ∀ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ s, 0 < s → s < r →
      ∀ g : (Fin n → Plane) → ℝ≥0∞, Measurable g →
      ∫⁻ x, (∫⁻ y, feynmanKacKernel V α s x y * g y) ^ 2 ≤
        ENNReal.ofReal (Real.exp (2 * (Λ + δ) * s)) * ∫⁻ y, g y ^ 2)
    {t : ℝ} (ht : 0 < t) {g : (Fin n → Plane) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, (∫⁻ y, feynmanKacKernel V α t x y * g y) ^ 2 ≤
      ENNReal.ofReal (Real.exp (2 * Λ * t)) * ∫⁻ y, g y ^ 2 := by
  have bound (δ : ℝ) (hδ : 0 < δ) :
      ∫⁻ x, (∫⁻ y, feynmanKacKernel V α t x y * g y) ^ 2 ≤
        ENNReal.ofReal (Real.exp (2 * (Λ + δ) * t)) * ∫⁻ y, g y ^ 2 := by
    obtain ⟨r, hr, hstep⟩ := hsmall δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (t / r)
    have hNpos : 0 < (N : ℝ) := (div_pos ht hr).trans hN
    let s := t / (N : ℝ)
    have hs : 0 < s := div_pos ht hNpos
    have hsr : s < r := (div_lt_iff₀ hNpos).2 (by
      have hh := (div_lt_iff₀ hr).1 hN
      rwa [mul_comm] at hh)
    have hi (m : ℕ) :
        ∫⁻ x, (∫⁻ y, feynmanKacKernel V α ((m + 1 : ℝ) * s) x y * g y) ^ 2 ≤
          ENNReal.ofReal (Real.exp (2 * (Λ + δ) * ((m + 1 : ℝ) * s))) *
            ∫⁻ y, g y ^ 2 := by
      induction m with
      | zero => simpa only [Nat.cast_zero, zero_add, one_mul] using hstep s hs hsr g hg
      | succ m ih =>
        let u := ((m : ℝ) + 1) * s
        have hu : 0 < u := by dsimp [u]; positivity
        have htime : ((m.succ : ℝ) + 1) * s = s + u := by
          rw [Nat.cast_succ]
          dsimp only [u]
          ring
        rw [htime]
        simp_rw [kernel_action_add hV hK α hs hu hg]
        refine (hstep s hs hsr _ (measurable_action hV α u hg)).trans ?_
        refine (mul_le_mul' le_rfl ih).trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 3
        ring
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by exact_mod_cast hNpos.ne')
    have he : ((m : ℝ) + 1) * s = t := by
      dsimp only [s]
      rw [← Nat.cast_succ, mul_div_cancel₀ _ hNpos.ne']
    simpa only [he] using hi m
  have hlim : Tendsto (fun j : ℕ => (1 : ℝ) / (j + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : Tendsto (fun j : ℕ =>
      ENNReal.ofReal (Real.exp (2 * (Λ + 1 / (j + 1)) * t))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (2 * Λ * t)))) := by
    simpa only [add_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((((hlim.const_add Λ).const_mul 2).mul_const t).rexp)
  by_cases hf : (∫⁻ y, g y ^ 2) = ⊤
  · rw [hf, ENNReal.mul_top (by positivity)]
    exact le_top
  · exact ge_of_tendsto (ENNReal.Tendsto.mul_const hc (Or.inr hf))
      (Eventually.of_forall fun j : ℕ => bound (1 / ((j : ℝ) + 1)) (by positivity))

end KPZ.Foundations.FormBound
