module

public import SigmaModel.Statements.Lift.SquareMatrices
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
import SigmaModel.Proofs.Spin.Planar.Step
import SigmaModel.Proofs.Obs.TorusStep.Distance
import Mathlib.Tactic.Ring

/-!
# Cancellation of pairs of prediction gradients

For `LiftBandFineMatrices`, L4207–L4209. Differences of like-oriented unit edge
rows have zero mass and first moment, and successive predictions preserve both.
-/

public section

namespace SigmaModel.LiftBandFine

open ObsTorus

noncomputable section

@[expose] def gradRow (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (i m : ℕ) (x : Lattice) (μ : Fin 2) (Y : Lattice) : ℝ :=
  predChain g C i m (x + unitStep μ) Y - predChain g C i m x Y

theorem gradRow_eq_diff (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (i m : ℕ) (x : Lattice) (μ : Fin 2) (Y : Lattice) :
    gradRow g C i m x μ Y = latticeDiff [μ] (fun y => predChain g C i m y Y) x := rfl

private def weight (c : ℝ) (u : Lattice) : ℝ :=
  (1 + euclNorm u) ^ 3 * Real.exp (c * euclNorm u)

private theorem weight_nonneg (c : ℝ) (u : Lattice) : 0 ≤ weight c u := by
  unfold weight
  have := euclNorm_nonneg u
  positivity

private theorem exp_le_weight {c : ℝ} (u : Lattice) :
    Real.exp (c * euclNorm u) ≤ weight c u := by
  have h : 1 ≤ (1 + euclNorm u) ^ 3 := one_le_pow₀ (by linarith [euclNorm_nonneg u])
  simpa [weight] using mul_le_mul_of_nonneg_right h (Real.exp_nonneg (c * euclNorm u))

theorem star_rate {a c : ℝ} {z : Lattice} {f : Lattice → ℝ} {b : ℝ}
    (h : StarLe a z f b) (hc : c ≤ a) : StarLe c z f b := by
  intro S
  refine (Finset.sum_le_sum fun y _ => ?_).trans (h S)
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (euclNorm_nonneg (y - z)))
  have := euclNorm_nonneg (y - z)
  gcongr

theorem star_abs_le {c : ℝ} {z : Lattice} {f : Lattice → ℝ} {b : ℝ}
    (h : StarLe c z f b) (y : Lattice) :
    |f y| ≤ b * Real.exp (-c * euclNorm (y - z)) := by
  have h₀ := h {y}
  change ∑ v ∈ ({y} : Finset Lattice), weight c (v - z) * |f v| ≤ b at h₀
  rw [Finset.sum_singleton] at h₀
  have h₁ := (mul_le_mul_of_nonneg_right (exp_le_weight (c := c) (y - z))
    (abs_nonneg (f y))).trans h₀
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact (mul_comm _ _).le.trans h₁

private theorem star_sub {c b d : ℝ} {z : Lattice} {f q : Lattice → ℝ}
    (hf : StarLe c z f b) (hq : StarLe c z q d) :
    StarLe c z (fun y => f y - q y) (b + d) := by
  intro S
  change ∑ y ∈ S, weight c (y - z) * |f y - q y| ≤ b + d
  calc
    _ ≤ ∑ y ∈ S, (weight c (y - z) * |f y| + weight c (y - z) * |q y|) :=
      Finset.sum_le_sum fun y _ => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (abs_sub _ _) (weight_nonneg _ _)
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add (hf S) (hq S)

private theorem star_shift {c b : ℝ} (hc : 0 ≤ c) {z : Lattice}
    {f : Lattice → ℝ} (hf : StarLe c z f b) (w : Lattice) :
    StarLe c w f (weight c (z - w) * b) := by
  intro S
  change ∑ y ∈ S, weight c (y - w) * |f y| ≤ _
  have hs := mul_le_mul_of_nonneg_left (hf S) (weight_nonneg c (z - w))
  change weight c (z - w) * (∑ y ∈ S, weight c (y - z) * |f y|) ≤ _ at hs
  rw [Finset.mul_sum] at hs
  refine (Finset.sum_le_sum fun y _ => ?_).trans hs
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hn : euclNorm (y - w) ≤ euclNorm (z - w) + euclNorm (y - z) := by
    convert euclNorm_add_le (z - w) (y - z) using 2
    abel
  have h1 : 1 + euclNorm (y - w) ≤
      (1 + euclNorm (z - w)) * (1 + euclNorm (y - z)) := by
    nlinarith [mul_nonneg (euclNorm_nonneg (z - w)) (euclNorm_nonneg (y - z))]
  have he : Real.exp (c * euclNorm (y - w)) ≤
      Real.exp (c * euclNorm (z - w)) * Real.exp (c * euclNorm (y - z)) := by
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hc)
  unfold weight
  have hw := pow_le_pow_left₀ (by linarith [euclNorm_nonneg (y - w)]) h1 3
  rw [mul_pow] at hw
  calc
    _ ≤ _ := mul_le_mul hw he (Real.exp_nonneg _) (by
      have := euclNorm_nonneg (z - w)
      have := euclNorm_nonneg (y - z)
      positivity)
    _ = _ := by ring

theorem chain_abs {g : ℕ → StepGrid} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {A : ℕ → ℝ}
    (hg : ∀ a, (g a).IsRegular A) (ht : IsFreeTower g κ C) (i m : ℕ) :
    ObsFold.AbsBound (predChain g C i m) := by
  induction m with
  | zero => exact ObsFold.absBound_one
  | succ m ih => exact (ih.mul (SpinPlanar.pred_abs (hg _) (ht.cov _))).2

private theorem diff_action {g : ℕ → StepGrid} {κ : ℕ → Lattice → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {A : ℕ → ℝ}
    (hg : ∀ a, (g a).IsRegular A) (ht : IsFreeTower g κ C)
    (i m : ℕ) (x y : Lattice) (μ : Fin 2) (Y : Lattice) :
    gradRow g C i (m + 1) x μ Y - gradRow g C i (m + 1) y μ Y =
      ∑' z, (gradRow g C i m x μ z - gradRow g C i m y μ z) *
        (g (i + m)).pred (C (i + m)) z Y := by
  let p := (g (i + m)).pred (C (i + m))
  let Q := predChain g C i m
  have h (w : Lattice) : Summable (fun z => Q w z * p z Y) :=
    ((chain_abs hg ht i m).mul (SpinPlanar.pred_abs (hg _) (ht.cov _))).1 w Y |>.of_norm
  unfold gradRow
  simp only [predChain, kerMul, sub_mul]
  rw [Summable.tsum_sub ((h _).sub (h _)) ((h _).sub (h _)),
    Summable.tsum_sub (h _) (h _), Summable.tsum_sub (h _) (h _)]

private theorem unit_cancel (g : ℕ → StepGrid) (C : ℕ → Lattice → Lattice → ℝ)
    (i : ℕ) (x y z : Lattice) (μ : Fin 2) :
    HasSum (fun Y => gradRow g C i 0 x μ Y - gradRow g C i 0 y μ Y) 0 ∧
      ∀ ν : Fin 2, HasSum (fun Y => (gradRow g C i 0 x μ Y - gradRow g C i 0 y μ Y) *
        ((Y ν : ℝ) - z ν)) 0 := by
  classical
  have hm (w : Lattice) : HasSum (fun Y => gradRow g C i 0 w μ Y) 0 := by
    have hd (v : Lattice) : HasSum (fun Y => kerOne v Y) (1 : ℝ) := by
      convert hasSum_ite_eq' v (1 : ℝ) using 1
      funext Y
      by_cases h : v = Y <;> simp [kerOne, h]
    simpa only [gradRow, predChain, sub_self] using (hd (w + unitStep μ)).sub (hd w)
  refine ⟨by simpa using (hm x).sub (hm y), fun ν => ?_⟩
  let f (Y : Lattice) := (Y ν : ℝ) - z ν
  have hd (w : Lattice) :
      HasSum (fun Y => kerOne w Y * f Y) (f w) := by
    convert hasSum_ite_eq' w (f w) using 1
    funext Y
    by_cases h : w = Y <;> simp [kerOne, h]
  have hdiff (w : Lattice) :
      HasSum (fun Y => gradRow g C i 0 w μ Y * f Y) (unitStep μ ν : ℝ) := by
    have hv : f (w + unitStep μ) - f w = (unitStep μ ν : ℝ) := by
      simp only [f, Pi.add_apply, Int.cast_add]
      ring
    simpa only [gradRow, predChain, sub_mul, hv] using (hd (w + unitStep μ)).sub (hd w)
  simpa only [← sub_mul, sub_self] using (hdiff x).sub (hdiff y)

variable {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
  {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ}

section Iteration

variable {c R G : ℝ} (hc : 0 < c) (hg : (ordinaryGrid φ L).IsRegular A)
  (ht : IsFreeTower (fun _ : ℕ => ordinaryGrid φ L) κ C)
  (hgrad : ∀ i m x μ, StarLe c (ancestor (fun _ : ℕ => ordinaryGrid φ L) i x m)
    (gradRow (fun _ : ℕ => ordinaryGrid φ L) C i m x μ)
    (G / (L : ℝ) ^ m))
  (hcancel : ∀ a z f t, StarLe c z f t → HasSum f 0 →
    (∀ ν : Fin 2, HasSum (fun Y => f Y * ((Y ν : ℝ) - z ν)) 0) →
    StarLe c ((ordinaryGrid φ L).index z)
        (fun Y => ∑' w, f w * (ordinaryGrid φ L).pred (C a) w Y)
        (R * t / (L : ℝ) ^ 2) ∧
      HasSum (fun Y => ∑' w, f w * (ordinaryGrid φ L).pred (C a) w Y) 0 ∧
      ∀ ν : Fin 2,
        HasSum (fun Y => (∑' w, f w * (ordinaryGrid φ L).pred (C a) w Y) *
          ((Y ν : ℝ) - (ordinaryGrid φ L).index z ν)) 0)

include hg ht hcancel in
private theorem advance (i m : ℕ) (x y : Lattice) (μ : Fin 2) (t : ℝ)
    (hf : StarLe c (ancestor (fun _ => ordinaryGrid φ L) i x m)
      (fun Y => gradRow (fun _ => ordinaryGrid φ L) C i m x μ Y -
        gradRow (fun _ => ordinaryGrid φ L) C i m y μ Y) t)
    (h₀ : HasSum (fun Y => gradRow (fun _ => ordinaryGrid φ L) C i m x μ Y -
      gradRow (fun _ => ordinaryGrid φ L) C i m y μ Y) 0)
    (h₁ : ∀ ν : Fin 2, HasSum (fun Y => (gradRow (fun _ => ordinaryGrid φ L) C i m x μ Y -
      gradRow (fun _ => ordinaryGrid φ L) C i m y μ Y) *
      ((Y ν : ℝ) - ancestor (fun _ => ordinaryGrid φ L) i x m ν)) 0) :
    let g := fun _ => ordinaryGrid φ L
    let f := fun Y => gradRow g C i (m + 1) x μ Y - gradRow g C i (m + 1) y μ Y
    StarLe c (ancestor g i x (m + 1)) f (R * t / (L : ℝ) ^ 2) ∧ HasSum f 0 ∧
      ∀ ν : Fin 2, HasSum (fun Y => f Y * ((Y ν : ℝ) - ancestor g i x (m + 1) ν)) 0 := by
  let g := fun _ : ℕ => ordinaryGrid φ L
  let f := fun Y => gradRow g C i m x μ Y - gradRow g C i m y μ Y
  let r := fun Y => ∑' w, f w * (ordinaryGrid φ L).pred (C (i + m)) w Y
  let z := ancestor g i x (m + 1)
  have hs := hcancel (i + m) (ancestor g i x m) f t hf h₀ h₁
  change StarLe c z r _ ∧ HasSum r 0 ∧
    (∀ ν : Fin 2, HasSum (fun Y => r Y * ((Y ν : ℝ) - z ν)) 0) at hs
  have he : r = fun Y => gradRow g C i (m + 1) x μ Y - gradRow g C i (m + 1) y μ Y :=
    funext fun Y => (diff_action (g := g) (fun _ => hg) ht i m x y μ Y).symm
  rw [he] at hs
  exact hs

include hc hg ht hgrad hcancel in
private theorem pair_cancel (i m : ℕ) (x y : Lattice) (μ : Fin 2) :
    let f := fun Y => gradRow (fun _ : ℕ => ordinaryGrid φ L) C i m x μ Y -
      gradRow (fun _ : ℕ => ordinaryGrid φ L) C i m y μ Y
    HasSum f 0 ∧ ∀ ν : Fin 2,
      HasSum (fun Y => f Y * ((Y ν : ℝ) - ancestor (fun _ : ℕ => ordinaryGrid φ L) i x m ν)) 0 := by
  induction m with
  | zero => exact unit_cancel (fun _ : ℕ => ordinaryGrid φ L) C i x y x μ
  | succ m ih =>
    obtain ⟨h₀, h₁⟩ := ih
    have hx := hgrad i m x μ
    have hy := star_shift hc.le (hgrad i m y μ) (ancestor (fun _ : ℕ => ordinaryGrid φ L) i x m)
    exact (advance hg ht hcancel i m x y μ _ (star_sub hx hy) h₀ h₁).2

include hc hg ht hgrad hcancel in
theorem pair_bound (i j n : ℕ) (x y : Lattice) (μ : Fin 2)
    (hxy : ancestor (fun _ : ℕ => ordinaryGrid φ L) i x j =
      ancestor (fun _ : ℕ => ordinaryGrid φ L) i y j) :
    StarLe c (ancestor (fun _ : ℕ => ordinaryGrid φ L) i x (j + n))
      (fun Y => gradRow (fun _ : ℕ => ordinaryGrid φ L) C i (j + n) x μ Y -
        gradRow (fun _ : ℕ => ordinaryGrid φ L) C i (j + n) y μ Y)
      ((G / (L : ℝ) ^ j + G / (L : ℝ) ^ j) * (R / (L : ℝ) ^ 2) ^ n) := by
  induction n with
  | zero =>
    have hy := hgrad i j y μ
    rw [← hxy] at hy
    simpa only [Nat.add_zero, pow_zero, mul_one] using star_sub (hgrad i j x μ) hy
  | succ n ih =>
    obtain ⟨h₀, h₁⟩ := pair_cancel hc hg ht hgrad hcancel i (j + n) x y μ
    have hs := (advance hg ht hcancel i (j + n) x y μ _ ih h₀ h₁).1
    rw [show R * ((G / (L : ℝ) ^ j + G / (L : ℝ) ^ j) *
        (R / (L : ℝ) ^ 2) ^ n) / (L : ℝ) ^ 2 =
        (G / (L : ℝ) ^ j + G / (L : ℝ) ^ j) * (R / (L : ℝ) ^ 2) ^ (n + 1) by
          rw [pow_succ]; ring] at hs
    simpa only [Nat.add_succ] using hs

end Iteration

end

end SigmaModel.LiftBandFine
