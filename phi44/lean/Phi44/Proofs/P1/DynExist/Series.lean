module

public import Phi44.Statements.Foundations.P1b.Walk
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The weights of the finite-speed estimate (e.iterate) on `ℤ⁴`

`expTail t n = ∑_{k ≥ n} (8t)^k/k!` is bounded by `2^{-n} ∑_k (16t)^k/k!`, so `y ↦ expTail t |x − y|₁` is summable on
`ℤ⁴` and its tails vanish.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Phi44.Proofs.DynExist

/-- `∑_k (16 t)^k / k!` (a finite number: it is `exp(16 t)`). -/
noncomputable def expSeries16 (t : ℝ) : ℝ := ∑' k : ℕ, (16 * t) ^ k / (k.factorial : ℝ)

theorem summable_expSeries16 (t : ℝ) : Summable fun k : ℕ => (16 * t) ^ k / (k.factorial : ℝ) :=
  Real.summable_pow_div_factorial _

theorem expTail_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 0 ≤ expTail t n :=
  tsum_nonneg fun k => by split_ifs <;> positivity

theorem summable_expTail_terms {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Summable fun k : ℕ => if n ≤ k then (8 * t) ^ k / (k.factorial : ℝ) else 0 := by
  refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
    (summable_expSeries16 t)
  split_ifs
  · have : (8 * t) ^ k ≤ (16 * t) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
    gcongr
  · positivity

/-- `expTail t n ≤ 2^{-n} ∑_k (16 t)^k/k!`. -/
theorem expTail_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : expTail t n ≤ (1 / 2 : ℝ) ^ n * expSeries16 t := by
  unfold expTail expSeries16
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) (summable_expTail_terms ht n)
    ((summable_expSeries16 t).mul_left _)
  split_ifs with h
  · have h2 : (8 * t) ^ k ≤ (1 / 2 : ℝ) ^ k * (16 * t) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
    have h3 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    calc (8 * t) ^ k / (k.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ k * (16 * t) ^ k / (k.factorial : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) ^ k * ((16 * t) ^ k / (k.factorial : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ n * ((16 * t) ^ k / (k.factorial : ℝ)) := by gcongr
  · positivity

private theorem summable_prod_pi {g : ℤ → ℝ} (hg : Summable g) (hg0 : ∀ m, 0 ≤ g m) :
    ∀ n : ℕ, Summable fun z : Fin n → ℤ => ∏ k, g (z k) := by
  intro n
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    have := (hg.mul_of_nonneg ih hg0 (fun z => Finset.prod_nonneg fun k _ => hg0 _))
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).summable_iff]
    convert this using 1
    funext p
    simp [Fin.prod_univ_succ, Fin.consEquiv]

private theorem summable_half_abs : Summable fun m : ℤ => (1 / 2 : ℝ) ^ m.natAbs := by
  have h1 : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact Summable.of_nat_of_neg (f := fun m : ℤ => (1 / 2 : ℝ) ^ m.natAbs) (by simpa using h1) (by simpa using h1)

/-- `y ↦ 2^{-|x-y|_1}` is summable on `ℤ⁴`. -/
theorem summable_half_pow_siteDist (x : Site) : Summable fun y : Site => (1 / 2 : ℝ) ^ siteDistOne x y := by
  have h := summable_prod_pi summable_half_abs (fun m => by positivity) 4
  have e : (fun y : Site => (1 / 2 : ℝ) ^ siteDistOne x y) =
      (fun z : Site => ∏ k, (1 / 2 : ℝ) ^ (z k).natAbs) ∘ (fun y => y - x) := by
    funext y
    simp only [siteDistOne, Function.comp_apply, Pi.sub_apply, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Int.natAbs_neg, neg_sub]
  rw [e]
  exact (Equiv.subRight x).summable_iff.mpr h

/-- The weights `y ↦ ∑_{k ≥ |x-y|_1} (8t)^k/k!` are summable on `ℤ⁴`. -/
theorem summable_expTail_site {t : ℝ} (ht : 0 ≤ t) (x : Site) : Summable fun y : Site => expTail t (siteDistOne x y) :=
  Summable.of_nonneg_of_le (fun _ => expTail_nonneg ht _) (fun _ => expTail_le ht _)
    ((summable_half_pow_siteDist x).mul_right _)

/-- The tails of the weights vanish: `∑_{|x-y|_1 ≥ r} expTail → 0` as `r → ∞`. -/
theorem tendsto_expTail_tail {t : ℝ} (ht : 0 ≤ t) (x : Site) :
    Tendsto (fun r : ℕ => ∑' y : Site, if r ≤ siteDistOne x y then expTail t (siteDistOne x y) else 0) atTop (𝓝 0) := by
  have := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℕ))
    (f := fun (r : ℕ) (y : Site) => if r ≤ siteDistOne x y then expTail t (siteDistOne x y) else 0)
    (g := fun _ => (0 : ℝ)) (bound := fun y : Site => expTail t (siteDistOne x y))
    (summable_expTail_site ht x)
    (fun y => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (siteDistOne x y)] with r hr
      simp [not_le.mpr hr])
    (Filter.Eventually.of_forall fun r y => by
      split_ifs
      · rw [Real.norm_of_nonneg (expTail_nonneg ht _)]
      · simpa using expTail_nonneg ht _)
  simpa using this

end Phi44.Proofs.DynExist
