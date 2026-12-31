module

public import SigmaModel.Proofs.Spin.Prediction.NormalizeTelescope
public import SigmaModel.Proofs.Cost.Budget.SeriesTools

/-!
# Summable descendant error budgets
L3621–L3627. The polynomial growth of the normalized amplitude is
summed against the geometric decay from ancestor counting.
-/

public section

namespace SigmaModel.SpinMeanProof

open SpinPredictionBounds
open scoped BigOperators

/-- The scale comparisons along a prefix ending at j. -/
structure MeanScales (n L j : ℕ) (b B : ℕ → ℝ) : Prop where
  terminal : 1 ≤ B j
  lower : ∀ i ≤ j, B j + stiffGamma n L * (j - i : ℕ) ≤ B i
  upper : ∀ i ≤ j, B i - B j ≤ 2 * stiffGamma n L * (j - i : ℕ)
  noise : ∀ i ≤ j, 1 < b i
  compare : ∀ i ≤ j, B i / 2 ≤ b i ∧ b i / 2 ≤ B i

theorem MeanScales.b_pos {n L j : ℕ} {b B : ℕ → ℝ}
    (s : MeanScales n L j b B) {i : ℕ} (hi : i ≤ j) : 0 < b i :=
  zero_lt_one.trans (s.noise i hi)

theorem MeanScales.B_large {n L j : ℕ} {b B : ℕ → ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (s : MeanScales n L j b B) {i : ℕ} (hi : i ≤ j) :
    B j ≤ B i := by
  linarith only [s.lower i hi, mul_nonneg (gamma_pos hn hL).le
    (Nat.cast_nonneg (α := ℝ) (j-i))]

theorem MeanScales.noise_le {n L j : ℕ} {b B : ℕ → ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L) (s : MeanScales n L j b B) {i : ℕ} (hi : i ≤ j) :
    spinNoise (b i) ≤ 2 * spinNoise (b j) := by
  have h : b j ≤ 4 * b i := by
    linarith [s.compare i hi, s.compare j le_rfl, s.B_large hn hL hi]
  apply (sq_le_sq₀ (noise_pos (s.b_pos hi)).le
    (mul_nonneg (by norm_num) (noise_pos (s.b_pos le_rfl)).le)).mp
  rw [mul_pow, noise_sq (s.b_pos hi), noise_sq (s.b_pos le_rfl)]
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (s.b_pos hi) (s.b_pos le_rfl)]
  nlinarith

theorem MeanScales.noise_terminal {n L j : ℕ} {b B : ℕ → ℝ}
    (s : MeanScales n L j b B) :
    0 < spinNoise (b j) ∧ spinNoise (b j) ≤ 1 ∧ (B j)⁻¹ ≤ 2 * spinNoise (b j)^2 := by
  have hb := s.b_pos le_rfl
  refine ⟨noise_pos hb, ?_, ?_⟩
  · unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (s.noise j le_rfl).le)
  · rw [noise_sq hb, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (by linarith [s.terminal]) hb]
    linarith [s.compare j le_rfl]

theorem MeanScales.ofRemaining {n L j : ℕ} {β M₀ : ℝ} {b B : ℕ → ℝ}
    (hn : 3 ≤ n) (hL : 2 ≤ L)
    (h : ∀ i ≤ j, IsRemaining n β ((L : ℝ)^i) (B i) ∧ |b i - B i| ≤ M₀)
    (hM₀ : 0 ≤ M₀) (hBj : 2*M₀+4 ≤ B j) : MeanScales n L j b B := by
  have hb₁ : 1 ≤ B j := by linarith
  have hanti i (hi : i ≤ j) := remaining_anti hn hL (h i hi).1 (h j le_rfl).1 hi
  have hsp i (hi : i ≤ j) := remaining_spacing hn hL (h i hi).1 (h j le_rfl).1 hi hb₁
  have hcomp i (hi : i ≤ j) := log_comparison hM₀ (hBj.trans (hanti i hi)) (h i hi).2
  exact ⟨hb₁, fun i hi => by linarith [(hsp i hi).1],
    fun i hi => (hsp i hi).2, fun i hi => (hcomp i hi).1,
    fun i hi => ⟨(hcomp i hi).2.2.2.1, (hcomp i hi).2.2.1⟩⟩

private theorem geo_ratio {L m h : ℕ} (hL : 2 ≤ L) (hm : m ≤ h) :
    Real.sqrt ((L : ℝ)^m / (L : ℝ)^h) = (Real.sqrt L)⁻¹ ^ (h-m) := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have he : (L : ℝ)^h = (L : ℝ)^m * (L : ℝ)^(h-m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  rw [he, div_mul_eq_div_div, div_self (by positivity), one_div, Real.sqrt_inv, inv_pow]
  congr 1
  induction (h-m) with
  | zero => simp
  | succ t ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

/-- Uniform bound for the geometric sum including the future projection factor. -/
theorem geometric_sum {n L l : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L) :
    ∃ G : ℝ, 0 < G ∧ ∀ (b B : ℕ → ℝ) (k h : ℕ), MeanScales n L (k+h) b B →
      (∑ m ∈ Finset.range h, (1 + (h-m : ℕ) : ℝ) *
        (B (k+m) / B (k+h)) ^ spinNu n l *
        Real.sqrt ((L : ℝ)^m / (L : ℝ)^h)) ≤ G := by
  let ρ := (Real.sqrt L)⁻¹
  let c := 2 * stiffGamma n L
  let ν := spinNu n l
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ < 1 := inv_lt_one_of_one_lt₀ (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast
      (show 1 < L by omega)))
  have hc : 0 ≤ c := by dsimp [c]; linarith [gamma_pos hn hL]
  have hν : 0 ≤ ν := spinNu_nonneg hn
  let f (t : ℕ) := ρ^t * (1 + (t : ℝ))^(ν+1)
  have hf : Summable f := by
    have hs := CostBudget.summable_geometric_affine_rpow hρ hρ₁ (c := 1)
      (a := ν+1) zero_le_one (by positivity)
    refine hs.of_nonneg_of_le (fun _ => by positivity) fun t => ?_
    dsimp [f]
    gcongr
    linarith
  let G := 1 + (1+c)^ν * ∑' t, f t
  refine ⟨G, by dsimp [G]; positivity, ?_⟩
  intro b B k h s
  have hB : 0 < B (k+h) := by linarith [s.terminal]
  calc
    _ ≤ ∑ m ∈ Finset.range h, (1+c)^ν * f (h-m) := by
      apply Finset.sum_le_sum
      intro m hm
      have hm' := (Finset.mem_range.mp hm).le
      have hs := s.upper (k+m) (by omega)
      rw [show k+h-(k+m) = h-m by omega] at hs
      have hratio : B (k+m) / B (k+h) ≤ (1+c) * (1 + (h-m : ℕ)) := by
        apply (div_le_iff₀ hB).mpr
        have ht : 0 ≤ ((h-m : ℕ) : ℝ) := by positivity
        dsimp [c]
        nlinarith [s.terminal, mul_nonneg hc ht,
          mul_nonneg (sub_nonneg.mpr s.terminal) (mul_nonneg hc ht)]
      have hr : (B (k+m) / B (k+h))^ν ≤
          (1+c)^ν * (1 + (h-m : ℕ))^ν := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by
          exact div_nonneg (hB.le.trans (s.B_large hn hL (by omega))) hB.le) hratio hν
      rw [geo_ratio hL hm']
      calc
        _ ≤ (1 + (h-m : ℕ) : ℝ) * ((1+c)^ν * (1 + (h-m : ℕ))^ν) * ρ^(h-m) := by
          gcongr
        _ = _ := by
          dsimp [f]
          rw [Real.rpow_add (by positivity), Real.rpow_one]
          ring
    _ ≤ ∑ m ∈ Finset.range (h+1), (1+c)^ν * f (h-m) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ => by positivity
    _ = (1+c)^ν * ∑ m ∈ Finset.range (h+1), f m := by
      rw [← Finset.mul_sum]
      congr 1
      simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect f (h+1)
    _ ≤ G := by
      have hs := hf.sum_le_tsum (Finset.range (h+1)) (fun _ _ => by positivity)
      dsimp [G]
      linarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (1+c)^ν)]

end SigmaModel.SpinMeanProof
