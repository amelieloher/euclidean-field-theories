module

public import SigmaModel.Proofs.Spin.Grouped.Lp

/-!
# Summing the averaged centered remainders
L5253–L5261. The reference error and the weak-divergence error are
summed with their respective scalar coefficients.
-/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory SpinPredictionBounds SpinGrouped
open scoped ENNReal NNReal

private theorem lp_scale_abs {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} {p : ℝ≥0} {f : Ω → E} {A : ℝ}
    (a : ℝ) (hf : SpinLpLe μ p f A) : SpinLpLe μ p (a • f) (|a| * A) := by
  refine ⟨hf.1.const_smul _,?_⟩
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs,
    ENNReal.ofReal_mul (abs_nonneg a)]
  exact mul_le_mul_right hf.2 _

/-- Telescope the centered predictions and restore their reference means in one calculation. -/
theorem radial_telescope {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure Ω) (p : ℝ≥0) (hp : 1 ≤ p)
    (h : ℕ) (U X W : Ω → E) (R V : ℕ → Ω → E) (a v e t : ℕ → ℝ)
    (δ₀ δend δstart : ℝ) (hδ₀ : 0 ≤ δ₀) (hδend : 0 ≤ δend) (hδstart : 0 ≤ δstart)
    (he : ∀ m < h, 0 ≤ e m) (ht : ∀ m ≤ h, 0 ≤ t m)
    (hred : SpinLpLe μ p (U-W) δ₀)
    (hstart : SpinLpLe μ p (W - a 0 • V 0 - R 0) δstart)
    (hnext : ∀ m < h, SpinLpLe μ p (R m - a (m+1) • V (m+1) - R (m+1)) (e m))
    (hend : SpinLpLe μ p (R h) δend)
    (href : ∀ m ≤ h, SpinLpLe μ p (V m - v m • X) (t m)) :
    let α := ∑ m ∈ Finset.range (h+1), a m * v m
    SpinLpLe μ p (U - α • X)
      (δ₀ + δstart + ∑ m ∈ Finset.range h, e m + δend +
        ∑ m ∈ Finset.range (h+1), |a m| * t m) := by
  let E₀ := U-W
  let E₁ := W - a 0 • V 0 - R 0
  let F := fun m => R m - a (m+1) • V (m+1) - R (m+1)
  let H := fun m => a m • (V m - v m • X)
  have hsum (h : ℕ) : W = E₁ + (∑ m ∈ Finset.range h, F m) + R h +
      ∑ m ∈ Finset.range (h+1), a m • V m := by
    induction h with
    | zero => simp [E₁]
    | succ h ih =>
      conv_lhs => rw [ih]
      rw [Finset.sum_range_succ F h,
        Finset.sum_range_succ (fun m => a m • V m) (h+1)]
      dsimp [F]
      abel
  have hα : (∑ m ∈ Finset.range (h+1), a m * v m) • X =
      ∑ m ∈ Finset.range (h+1), a m • (v m • X) := by
    rw [Finset.sum_smul]
    simp_rw [smul_smul]
  have heq : U - (∑ m ∈ Finset.range (h+1), a m*v m) • X =
      E₀ + E₁ + (∑ m ∈ Finset.range h, F m) + R h + ∑ m ∈ Finset.range (h+1), H m := by
    dsimp only [E₀,H]
    rw [hα]
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    let Vsum := ∑ m ∈ Finset.range (h+1), a m • V m
    have hh : W = E₁ + (∑ m ∈ Finset.range h, F m) + R h + Vsum := hsum h
    have he : W - E₁ - (∑ m ∈ Finset.range h, F m) - R h = Vsum := by
      rw [hh]
      abel
    rw [show (∑ x ∈ Finset.range (h+1), a x • V x) =
      W - E₁ - (∑ m ∈ Finset.range h, F m) - R h from he.symm]
    abel
  have hF := lp_finsetSum hp (s := Finset.range h) (f := fun m q => F m q)
    (C := e) (fun m hm => he m (Finset.mem_range.mp hm))
    (fun m hm => hnext m (Finset.mem_range.mp hm))
  have hH := lp_finsetSum hp (s := Finset.range (h+1)) (f := fun m q => H m q)
    (C := fun m => |a m| * t m) (fun m hm =>
      mul_nonneg (abs_nonneg _) (ht m (by have := Finset.mem_range.mp hm; omega : m ≤ h)))
    (fun m hm => lp_scale_abs _ (href m (by have := Finset.mem_range.mp hm; omega : m ≤ h)))
  have hF' : SpinLpLe μ p (∑ m ∈ Finset.range h, F m) (∑ m ∈ Finset.range h, e m) := by
    convert hF using 1
    funext q
    simp
  have hH' : SpinLpLe μ p (∑ m ∈ Finset.range (h+1), H m)
      (∑ m ∈ Finset.range (h+1), |a m| * t m) := by
    convert hH using 1
    funext q
    simp
  have h₁ := lp_sub_triangle hp hδ₀ hδstart hred hstart
  have h₂ := lp_sub_triangle hp (by positivity : 0 ≤ δ₀+δstart)
    (Finset.sum_nonneg fun i hi => he i (Finset.mem_range.mp hi)) h₁ hF'
  have h₃ := lp_sub_triangle hp
    (add_nonneg (by positivity) (Finset.sum_nonneg fun i hi => he i (Finset.mem_range.mp hi)))
    hδend h₂ hend
  have h₄ := lp_sub_triangle hp
    (add_nonneg (add_nonneg (by positivity)
      (Finset.sum_nonneg fun i hi => he i (Finset.mem_range.mp hi))) hδend)
    (Finset.sum_nonneg fun i hi => mul_nonneg (abs_nonneg _)
      (ht i (by have := Finset.mem_range.mp hi; omega : i ≤ h))) h₃ hH'
  change SpinLpLe μ p (U - (∑ m ∈ Finset.range (h+1), a m*v m) • X) _
  rw [heq]
  exact h₄

end SigmaModel.MobRadialBounds

