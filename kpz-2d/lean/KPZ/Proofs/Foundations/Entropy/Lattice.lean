module

public import KPZ.Statements.Sec09a.Information
import KPZ.Proofs.Foundations.Entropy.Discrete
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Entropy of a point of `ℤ²`

Proves `KPZ.entropyLatticeLe` (`KPZ.EntropyLatticeLe.Stmt`, Section 9.1): with
`τ = 1 + E|Z|²`, `r = √τ` and the weights `e^{-(|z₀| + |z₁|)/r}` (a product of two-sided geometric
series, with sum at most `16 τ`), Gibbs' inequality (`Discrete.lean`) gives
`Ent(Z) ≤ E(|Z₀| + |Z₁|)/r + log (16 τ) ≤ 3/2 + log 16 + log τ`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.Foundations.Entropy

/-- The two-sided geometric series. -/
private lemma geom_int {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable (fun n : ℤ => q ^ n.natAbs) ∧
      ∑' n : ℤ, q ^ n.natAbs = (1 + q) / (1 - q) := by
  have hs1 : Summable fun n : ℕ => q ^ n := summable_geometric_of_lt_one h0 h1
  have hs2 : Summable fun n : ℕ => q ^ (n + 1) := (summable_nat_add_iff 1).2 hs1
  have e1 : (fun n : ℕ => q ^ (n : ℤ).natAbs) = fun n : ℕ => q ^ n := by
    funext n; simp
  have e2 : (fun n : ℕ => q ^ (-((n : ℤ) + 1)).natAbs) = fun n : ℕ => q ^ (n + 1) := by
    funext n
    have : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [this]
  have h1' : Summable fun n : ℕ => q ^ (n : ℤ).natAbs := by rw [e1]; exact hs1
  have h2' : Summable fun n : ℕ => q ^ (-((n : ℤ) + 1)).natAbs := by rw [e2]; exact hs2
  refine ⟨Summable.of_nat_of_neg_add_one h1' h2', ?_⟩
  rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => q ^ n.natAbs) h1' h2']
  have e3 : ∑' n : ℕ, q ^ (n : ℤ).natAbs = (1 - q)⁻¹ := by
    rw [e1]; exact tsum_geometric_of_lt_one h0 h1
  have e4 : ∑' n : ℕ, q ^ (-((n : ℤ) + 1)).natAbs = q * (1 - q)⁻¹ := by
    rw [e2]
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
  rw [e3, e4]
  have : 1 - q ≠ 0 := by linarith
  field_simp

private lemma exp_neg_abs_div (r : ℝ) (n : ℤ) :
    Real.exp (-|(n : ℝ)| / r) = Real.exp (-1 / r) ^ n.natAbs := by
  rw [← Real.exp_nat_mul]
  congr 1
  have : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [this]; ring

/-- The weights `e^{-(|z₀| + |z₁|)/r}` on `ℤ²` are summable, with sum at most `16 r²`. -/
private lemma weights_summable {r : ℝ} (hr : 1 ≤ r) :
    Summable (fun a : Fin 2 → ℤ => Real.exp (-((|(a 0 : ℝ)| + |(a 1 : ℝ)|) / r))) ∧
      ∑' a : Fin 2 → ℤ, Real.exp (-((|(a 0 : ℝ)| + |(a 1 : ℝ)|) / r)) ≤ 16 * r ^ 2 := by
  set q : ℝ := Real.exp (-1 / r) with hq
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]  -- exp x < 1 ↔ x < 0
    have : 0 < 1 / r := by positivity
    rw [neg_div]; linarith
  obtain ⟨hs, hsum⟩ := geom_int hq0.le hq1
  set G : ℤ → ℝ := fun n => q ^ n.natAbs with hG
  have hG0 : 0 ≤ G := fun n => (pow_pos hq0 _).le
  have hGn : Summable fun n => ‖G n‖ := by
    refine hs.congr fun n => ?_
    simp [hG, Real.norm_of_nonneg (pow_pos hq0 _).le]
  have e : ∀ n : ℤ, Real.exp (-|(n : ℝ)| / r) = G n := fun n => exp_neg_abs_div r n
  have hfun : ∀ a : Fin 2 → ℤ, Real.exp (-((|(a 0 : ℝ)| + |(a 1 : ℝ)|) / r)) =
      (fun z : ℤ × ℤ => G z.1 * G z.2) (piFinTwoEquiv (fun _ : Fin 2 => ℤ) a) := fun a => by
    simp only [piFinTwoEquiv_apply]
    rw [show -((|(a 0 : ℝ)| + |(a 1 : ℝ)|) / r) = -|(a 0 : ℝ)| / r + -|(a 1 : ℝ)| / r by ring,
      Real.exp_add, e, e]
  have hsum2 : Summable fun z : ℤ × ℤ => G z.1 * G z.2 := Summable.mul_of_nonneg hs hs hG0 hG0
  refine ⟨?_, ?_⟩
  · have := (Equiv.summable_iff (piFinTwoEquiv (fun _ : Fin 2 => ℤ))).2 hsum2
    exact this.congr fun a => (hfun a).symm
  · simp_rw [hfun]
    rw [Equiv.tsum_eq (piFinTwoEquiv (fun _ : Fin 2 => ℤ)) (fun z : ℤ × ℤ => G z.1 * G z.2),
      ← tsum_mul_tsum_of_summable_norm hGn hGn]
    have hS : ∑' n : ℤ, G n = (1 + q) / (1 - q) := hsum
    rw [hS]
    -- (1 + q) / (1 - q) ≤ 4 r
    have h1q : 0 < 1 - q := by linarith
    have hexp : 1 / r + 1 ≤ Real.exp (1 / r) := by linarith [Real.add_one_le_exp (1 / r)]
    have hqe : q * Real.exp (1 / r) = 1 := by
      rw [hq, ← Real.exp_add]; simp [neg_div]
    have hq2 : q * (1 + r) ≤ r := by
      have := mul_le_mul_of_nonneg_left hexp hq0.le
      rw [hqe] at this
      have h3 : q * (1 / r + 1) * r = q * (1 + r) := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right this hr0.le]
    have hS4 : (1 + q) / (1 - q) ≤ 4 * r := by
      rw [div_le_iff₀ h1q]
      nlinarith
    have hS0 : 0 ≤ (1 + q) / (1 - q) := by positivity
    nlinarith

end KPZ.Foundations.Entropy

namespace KPZ

open Foundations.Entropy in
/-- **Entropy of a point of `ℤ²`**, Section 9.1. -/
theorem entropyLatticeLe : EntropyLatticeLe.Stmt := by
  refine ⟨3 / 2 + Real.log 16, ?_⟩
  intro Ω _ μ _ Z hZ hint
  set I : ℝ := ∫ ω, ∑ j, ((Z ω j : ℝ)) ^ 2 ∂μ with hI
  have hI0 : 0 ≤ I := integral_nonneg fun ω => Finset.sum_nonneg fun j _ => sq_nonneg _
  set τ : ℝ := 1 + I with hτ
  have hτ1 : 1 ≤ τ := by linarith
  have hτ0 : 0 < τ := by linarith
  set r : ℝ := Real.sqrt τ with hr
  have hr2 : r ^ 2 = τ := Real.sq_sqrt hτ0.le
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 hτ1
  have hr0 : 0 < r := by linarith
  have hν : IsProbabilityMeasure (μ.map Z) := inferInstance
  set ν : Measure (Fin 2 → ℤ) := μ.map Z with hνdef
  set f : (Fin 2 → ℤ) → ℝ := fun a => (|(a 0 : ℝ)| + |(a 1 : ℝ)|) / r with hf
  have hf0 : ∀ a, 0 ≤ f a := fun a => by positivity
  have hfm : Measurable f := measurable_of_countable f
  -- pointwise bound by `(|a|²/τ + 2)/2`
  have hbd : ∀ a : Fin 2 → ℤ, f a ≤ ((∑ j, ((a j : ℝ)) ^ 2) / τ + 2) / 2 := fun a => by
    have key : ∀ x : ℝ, |x| / r ≤ (x ^ 2 / τ + 1) / 2 := fun x => by
      have h1 : (|x| / r) ^ 2 = x ^ 2 / τ := by rw [div_pow, sq_abs, hr2]
      nlinarith [sq_nonneg (|x| / r - 1)]
    have h0 := key (a 0)
    have h1 := key (a 1)
    have h2 : (|(a 0 : ℝ)| + |(a 1 : ℝ)|) / r = |(a 0 : ℝ)| / r + |(a 1 : ℝ)| / r := add_div _ _ _
    have h3 : ((a 0 : ℝ) ^ 2 + (a 1 : ℝ) ^ 2) / τ = (a 0 : ℝ) ^ 2 / τ + (a 1 : ℝ) ^ 2 / τ :=
      add_div _ _ _
    simp only [hf, Fin.sum_univ_two]
    linarith
  have hBint : Integrable (fun ω => ((∑ j, ((Z ω j : ℝ)) ^ 2) / τ + 2) / 2) μ :=
    ((hint.div_const τ).add (integrable_const 2)).div_const 2
  have hfZ : Integrable (fun ω => f (Z ω)) μ :=
    hBint.mono' (hfm.comp hZ).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hf0 _)]; exact hbd _)
  have hfν : Integrable f ν :=
    (integrable_map_measure hfm.aestronglyMeasurable hZ.aemeasurable).2 hfZ
  have hfint : ∫ a, f a ∂ν ≤ 3 / 2 := by
    rw [hνdef, integral_map hZ.aemeasurable hfm.aestronglyMeasurable]
    have h1 := integral_mono hfZ hBint fun ω => hbd (Z ω)
    have h2 : ∫ ω, ((∑ j, ((Z ω j : ℝ)) ^ 2) / τ + 2) / 2 ∂μ = (I / τ + 2) / 2 := by
      rw [integral_div, integral_add (hint.div_const τ) (integrable_const 2), integral_div]
      simp [hI]
    have h3 : I / τ ≤ 1 := by rw [div_le_one hτ0]; linarith
    linarith
  obtain ⟨hWs, hWle⟩ := weights_summable hr1
  have hWs' : Summable fun a => Real.exp (-f a) := hWs
  have hent := tsum_ofReal_negMulLog_le ν f hf0 hfν hWs'
  have hWpos : 0 < ∑' a, Real.exp (-f a) := by
    obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure ν
    exact hWs'.tsum_pos (fun a => (Real.exp_pos _).le) a₀ (Real.exp_pos _)
  have hlog : Real.log (∑' a, Real.exp (-f a)) ≤ Real.log 16 + Real.log τ := by
    rw [← Real.log_mul (by norm_num) hτ0.ne']
    exact Real.log_le_log hWpos (by rw [← hr2]; exact hWle)
  have hentropy : discreteEntropy μ Z =
      ∑' a, ENNReal.ofReal (Real.negMulLog (ν.real {a})) := by
    unfold discreteEntropy
    refine tsum_congr fun a => ?_
    rw [hνdef, map_measureReal_apply hZ (measurableSet_singleton a)]
  rw [hentropy]
  refine hent.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith

end KPZ
