module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Chaining continuous paths on dyadic grids

As in the proof of Lemma 8.3, sum the bounds on the increments from a grid point to its parent.
Use every fourth dyadic grid, so the mesh is `16⁻ⁿ` and the threshold fractions are powers of
`1/2`.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.SampledPath

@[expose] public noncomputable def gridTime (n k : ℕ) : ℝ := k / (16 : ℝ) ^ n

private theorem gridTime_succ_le (n k : ℕ) :
    gridTime n (k / 16) ≤ gridTime (n + 1) k := by
  have hn := Nat.div_mul_le_self k 16
  have he : (((k / 16 : ℕ) : ℝ) * 16) ≤ (k : ℝ) := by exact_mod_cast hn
  unfold gridTime
  rw [pow_succ, mul_comm, ← div_div, div_le_div_iff_of_pos_right (by positivity)]
  exact (le_div_iff₀ (by norm_num)).2 he

public theorem gridTime_edges (n : ℕ) (k : Fin (16 ^ (n + 1) + 1)) :
    0 ≤ gridTime n (k.val / 16) ∧ gridTime n (k.val / 16) ≤ gridTime (n + 1) k.val ∧
    gridTime (n + 1) k.val ≤ 1 ∧
    gridTime (n + 1) k.val - gridTime n (k.val / 16) ≤ (1 / 16 : ℝ) ^ n := by
  refine ⟨by unfold gridTime; positivity, gridTime_succ_le .., ?_, ?_⟩
  · have hk : k.val ≤ 16 ^ (n + 1) := Nat.le_of_lt_succ k.isLt
    exact (div_le_one (by positivity)).2 (by exact_mod_cast hk)
  · have hk := Nat.mod_add_div k.val 16
    have hm := Nat.mod_lt k.val (by norm_num : 0 < 16)
    have hkr : (k.val % 16 : ℕ) + (16 : ℝ) * (k.val / 16 : ℕ) = k.val := by exact_mod_cast hk
    have hmr : ((k.val % 16 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast hm.le
    simp only [gridTime]
    rw [show (16 : ℝ) ^ (n + 1) = 16 * 16 ^ n from pow_succ' _ _,
      ← div_div, div_sub_div_same, div_pow, one_pow, div_le_div_iff_of_pos_right (by positivity)]
    linarith

private theorem grid_approx (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => gridTime n ⌊θ * (16 : ℝ) ^ n⌋₊) atTop (𝓝 θ) := by
  have hpow : Tendsto (fun n : ℕ => (1 / 16 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using tendsto_const_nhds.sub hpow) tendsto_const_nhds ?_ ?_
  · intro n
    have h := Nat.lt_floor_add_one (θ * (16 : ℝ) ^ n)
    change θ - (1 / 16 : ℝ) ^ n ≤ (⌊θ * (16 : ℝ) ^ n⌋₊ : ℝ) / 16 ^ n
    rw [div_pow, one_pow, sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
    exact h.le
  · intro n
    exact (div_le_iff₀ (by positivity)).2 (Nat.floor_le (mul_nonneg hθ.1 (by positivity)))

private theorem grid_parent (θ : ℝ) (n : ℕ) :
    ⌊θ * (16 : ℝ) ^ (n + 1)⌋₊ / 16 = ⌊θ * (16 : ℝ) ^ n⌋₊ := by
  rw [← Nat.floor_div_natCast, pow_succ, ← mul_assoc]
  norm_num only [Nat.cast_ofNat]
  rw [mul_div_cancel_right₀ _ (by norm_num)]

private theorem grid_bound {f : ℝ → ℝ} (hf : Continuous f) (h₀ : f 0 = 0) (h₁ : f 1 = 0)
    {b : ℝ} (hb : 0 ≤ b)
    (hgrid : ∀ (n : ℕ) (k : Fin (16 ^ (n + 1) + 1)),
      |f (gridTime (n + 1) k.val) - f (gridTime n (k.val / 16))| ≤ b * (1 / 2) ^ n)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : |f θ| ≤ 2 * b := by
  let k := fun n : ℕ => ⌊θ * (16 : ℝ) ^ n⌋₊
  have hk (n : ℕ) : k n ≤ 16 ^ n := by
    refine Nat.floor_le_of_le ?_
    exact_mod_cast (mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ 16 ^ n) hθ.2)
  have he (n : ℕ) : |f (gridTime n (k n))| ≤ 2 * b * (1 - (1 / 2) ^ n) := by
    induction n with
    | zero =>
      have hz : k 0 = 0 ∨ k 0 = 1 := by have H := hk 0; simp only [pow_zero] at H; omega
      rcases hz with hh | hh <;> simp [gridTime, hh, h₀, h₁]
    | succ n ih =>
      have hd := hgrid n ⟨k (n + 1), Nat.lt_succ_of_le (hk (n + 1))⟩
      change |f (gridTime (n + 1) (k (n + 1))) - f (gridTime n (k (n + 1) / 16))| ≤ _ at hd
      have hpar : k (n + 1) / 16 = k n := grid_parent θ n
      rw [hpar] at hd
      calc
        _ ≤ |f (gridTime (n + 1) (k (n + 1))) - f (gridTime n (k n))| +
            |f (gridTime n (k n))| := by
            simpa only [sub_add_cancel] using abs_add_le
              (f (gridTime (n + 1) (k (n + 1))) - f (gridTime n (k n))) (f (gridTime n (k n)))
        _ ≤ b * (1 / 2) ^ n + 2 * b * (1 - (1 / 2) ^ n) := add_le_add hd ih
        _ = _ := by rw [pow_succ]; ring
  have hlimit := (hf.continuousAt.tendsto.comp (grid_approx θ hθ)).abs
  apply le_of_tendsto hlimit
  exact Eventually.of_forall fun n => (he n).trans
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))

private theorem level_bound {C d z : ℝ} (hC : 0 ≤ C) (hB : 32 ≤ d * z ^ 2)
    (n : ℕ) :
    ((16 ^ (n + 1) + 1 : ℕ) : ℝ) * (C * Real.exp (-(d * (z * 2 ^ n) ^ 2))) ≤
      (17 * C * Real.exp (-(d * z ^ 2))) * (1 / 2) ^ n := by
  have hcount : ((16 ^ (n + 1) + 1 : ℕ) : ℝ) ≤ 17 * (16 : ℝ) ^ n := by
    push_cast
    rw [pow_succ]
    have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16) (n := n)
    linarith
  have hg : 1 + (n : ℝ) ≤ (4 : ℝ) ^ n := by
    have h := one_add_mul_le_pow (a := (3 : ℝ)) (by norm_num) n
    norm_num at h
    linarith
  have hexp : Real.exp (-(d * (z * 2 ^ n) ^ 2)) ≤
      Real.exp (-(d * z ^ 2)) * (1 / 32) ^ n := by
    have he : Real.exp (- (d * z ^ 2)) ≤ (1 / 32 : ℝ) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (d * z ^ 2)])
    calc
      _ ≤ Real.exp (-(d * z ^ 2 * (1 + (n : ℝ)))) := by
        apply Real.exp_le_exp.mpr
        rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
          ← mul_assoc]
        exact neg_le_neg (mul_le_mul_of_nonneg_left hg (by linarith))
      _ = Real.exp (-(d * z ^ 2)) * Real.exp (-(d * z ^ 2)) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ (17 * 16 ^ n) * (C * (Real.exp (-(d * z ^ 2)) * (1 / 32) ^ n)) := by gcongr
    _ = _ := by
      rw [show (1 / 2 : ℝ) ^ n = 16 ^ n * (1 / 32) ^ n by rw [← mul_pow]; norm_num]
      ring

public theorem sampledPath_chain {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {f : E → ℝ → ℝ} (hf : ∀ p, Continuous (f p)) (hends : ∀ᵐ p ∂μ, f p 0 = 0 ∧ f p 1 = 0)
    {C d z S : ℝ} (hC : 0 ≤ C) (hB : 32 ≤ d * z ^ 2) (hz : 0 ≤ z) (hS : 0 ≤ S)
    (hgrid : ∀ (n : ℕ) (k : Fin (16 ^ (n + 1) + 1)),
      μ {p | z * S / 4 * (1 / 2) ^ n <
        |f p (gridTime (n + 1) k.val) - f p (gridTime n (k.val / 16))|} ≤
        ENNReal.ofReal (C * Real.exp (-(d * (z * 2 ^ n) ^ 2)))) :
    μ {p | ∃ θ ∈ Set.Icc (0 : ℝ) 1, z * S / 2 < |f p θ|} ≤
      ENNReal.ofReal (34 * C * Real.exp (-(d * z ^ 2))) := by
  let D := fun (n : ℕ) (k : Fin (16 ^ (n + 1) + 1)) =>
    {p | z * S / 4 * (1 / 2) ^ n <
      |f p (gridTime (n + 1) k.val) - f p (gridTime n (k.val / 16))|}
  let N := {p | ¬ (f p 0 = 0 ∧ f p 1 = 0)}
  have hN : μ N = 0 := ae_iff.1 hends
  have hsub : {p | ∃ θ ∈ Set.Icc (0 : ℝ) 1, z * S / 2 < |f p θ|} ⊆
      N ∪ ⋃ n, ⋃ k, D n k := by
    rintro p ⟨θ, hθ, hp⟩
    by_contra hn
    simp only [Set.mem_union, Set.mem_iUnion, N, D, Set.mem_ofPred_eq, not_or, not_not,
      not_exists, not_lt] at hn
    have h := grid_bound (hf p) hn.1.1 hn.1.2 (by positivity : 0 ≤ z * S / 4) hn.2 θ hθ
    linarith
  calc
    _ ≤ μ (N ∪ ⋃ n, ⋃ k, D n k) := measure_mono hsub
    _ ≤ ∑' n, μ (⋃ k, D n k) := by
      simpa only [hN, zero_add] using
        (measure_union_le N (⋃ n, ⋃ k, D n k)).trans (add_le_add_right (measure_iUnion_le (μ := μ) _) _)
    _ ≤ ∑' n, ENNReal.ofReal ((17 * C * Real.exp (-(d * z ^ 2))) * (1 / 2) ^ n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      refine (measure_iUnion_fintype_le μ _).trans ?_
      refine (Finset.sum_le_sum (fun k _ => hgrid n k)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (level_bound hC hB n)
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (summable_geometric_two.mul_left _),
        tsum_mul_left, tsum_geometric_two]
      congr 1
      ring

end KPZ.SampledPath
