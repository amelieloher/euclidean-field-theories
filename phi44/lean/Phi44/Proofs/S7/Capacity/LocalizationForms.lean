module

public import Phi44.Proofs.S7.Capacity.CutoffIMS
public import Phi44.Proofs.S7.Capacity.EnvelopeCost
public import Phi44.Proofs.S7.Coercive.Forms
import Phi44.Proofs.S7.Convex.Laplacian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Screened and weighted localization estimates

Paper line 1096. The gradient and mass terms use a product rule.
An envelope bound on a nonnegative form controls the IMS error
by the weighted square sum at half the kernel's rate.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

private theorem capacity_cutoff_sq_sum {X I : Type*} [Fintype I] (τ : I → X → ℝ)
    (hτ : ∀ i x, 0 ≤ τ i x ∧ τ i x ≤ 1) {C : ℝ}
    (hcount : ∀ x, ((univ.filter fun i => τ i x ≠ 0).card : ℝ) ≤ C) (x : X) :
    ∑ i, τ i x ^ 2 ≤ C := by
  classical
  let A := univ.filter fun i => τ i x ≠ 0
  calc
    _ = ∑ i ∈ A, τ i x ^ 2 := by
      symm
      exact sum_filter_of_ne fun i _ hi h => hi (by simp [h])
    _ ≤ ∑ _i ∈ A, (1 : ℝ) := sum_le_sum fun i _ => by
      simpa only [one_pow] using pow_le_pow_left₀ (hτ i x).1 (hτ i x).2 2
    _ ≤ _ := by simpa only [sum_const, nsmul_eq_mul, mul_one] using hcount x

/-- Screened localization works with any cutoff family of bounded overlap
and with neighbor differences of order the inverse block side. -/
public theorem capacity_screened_localization {N : ℕ} [NeZero N] {I : Type*} [Fintype I]
    (b : ℕ) (u : TorusField N) (τ : I → TorusField N) {C L : ℝ} (hC : 0 ≤ C)
    (hτ : ∀ i x, 0 ≤ τ i x ∧ τ i x ≤ 1)
    (hcount : ∀ x, ((univ.filter fun i => τ i x ≠ 0).card : ℝ) ≤ C)
    (hlip : ∀ i x k, |τ i (x + unitSite k) - τ i x| ≤ L / b) :
    ∑ i, coerciveEnergy b (fun x => τ i x * u x) ≤
      C * (3 + 16 * L ^ 2) * coerciveEnergy b u := by
  classical
  have hτaux (x : TorusSite N) (k : Fin 4) :
      ∑ i, (τ i (x + unitSite k) - τ i x) ^ 2 ≤ 2 * C * (L / b) ^ 2 := by
    let A := (univ.filter fun i => τ i (x + unitSite k) ≠ 0) ∪
      (univ.filter fun i => τ i x ≠ 0)
    have hcard : (A.card : ℝ) ≤ 2 * C := by
      have hh := card_union_le (univ.filter fun i => τ i (x + unitSite k) ≠ 0)
        (univ.filter fun i => τ i x ≠ 0)
      have hh' : (A.card : ℝ) ≤ ((univ.filter fun i => τ i (x + unitSite k) ≠ 0).card : ℝ) +
          ((univ.filter fun i => τ i x ≠ 0).card : ℝ) := by exact_mod_cast hh
      linarith only [hh', hcount (x + unitSite k), hcount x]
    calc
      _ = ∑ i ∈ A, (τ i (x + unitSite k) - τ i x) ^ 2 := by
        symm
        refine sum_subset (subset_univ A) fun i _ hi => ?_
        have hh : τ i (x + unitSite k) = 0 ∧ τ i x = 0 := by
          simpa only [A, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] using hi
        simp only [hh.1, hh.2, sub_zero, zero_pow (by decide : 2 ≠ 0)]
      _ ≤ ∑ _i ∈ A, (L / b) ^ 2 := sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlip i x k) 2
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have he (f : TorusField N) :
      coerciveEnergy b f = (∑ k : Fin 4, ∑ x, (f (x + unitSite k) - f x) ^ 2) +
        ((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2 := by
    rw [coercive_energy_eq, coerciveMass]
    unfold coerciveQ
    rw [convex_laplacian_energy]
  have hbond (x : TorusSite N) (k : Fin 4) :
      ∑ i, (τ i (x + unitSite k) * u (x + unitSite k) - τ i x * u x) ^ 2 ≤
        (2 * C) * (u (x + unitSite k) - u x) ^ 2 + (4 * C * (L / b) ^ 2) * u x ^ 2 := by
    let x' := x + unitSite k
    have hs (i : I) : (τ i x' * u x' - τ i x * u x) ^ 2 ≤
        2 * τ i x' ^ 2 * (u x' - u x) ^ 2 + 2 * (τ i x' - τ i x) ^ 2 * u x ^ 2 := by
      nlinarith only [sq_nonneg (τ i x' * (u x' - u x) - (τ i x' - τ i x) * u x)]
    refine (sum_le_sum fun i _ => hs i).trans ?_
    simp only [sum_add_distrib, ← sum_mul, ← mul_sum]
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (capacity_cutoff_sq_sum τ hτ hcount x') (by norm_num : (0 : ℝ) ≤ 2))
      (sq_nonneg (u x' - u x))
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hτaux x k) (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg (u x))
    linarith only [h1, h2]
  have hgrad :
      (∑ i, ∑ k : Fin 4, ∑ x, (τ i (x + unitSite k) * u (x + unitSite k) - τ i x * u x) ^ 2) ≤
        (2 * C) * (∑ k : Fin 4, ∑ x, (u (x + unitSite k) - u x) ^ 2) +
          (16 * C * (L / b) ^ 2) * ∑ x, u x ^ 2 := by
    rw [sum_comm]
    conv_lhs => arg 2; intro k; rw [sum_comm]
    refine (sum_le_sum fun k _ => sum_le_sum fun x _ => hbond x k).trans_eq ?_
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hmass :
      ∑ i, ((b : ℝ) ^ 2)⁻¹ * ∑ x, (τ i x * u x) ^ 2 ≤
        C * (((b : ℝ) ^ 2)⁻¹ * ∑ x, u x ^ 2) := by
    rw [← mul_sum, sum_comm]
    simp only [mul_pow, ← sum_mul]
    have hh := sum_le_sum (s := (univ : Finset (TorusSite N))) fun x _ =>
      mul_le_mul_of_nonneg_right (capacity_cutoff_sq_sum τ hτ hcount x) (sq_nonneg (u x))
    rw [← mul_sum] at hh
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
  simp_rw [he, sum_add_distrib]
  refine (add_le_add hgrad hmass).trans ?_
  have hdiv : (L / (b : ℝ)) ^ 2 = L ^ 2 * ((b : ℝ) ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
  rw [hdiv]
  have hg : 0 ≤ ∑ k : Fin 4, ∑ x, (u (x + unitSite k) - u x) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hm : 0 ≤ ((b : ℝ) ^ 2)⁻¹ * ∑ x, u x ^ 2 :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith only [mul_nonneg hC hg, mul_nonneg (mul_nonneg hC (sq_nonneg L)) hg, mul_nonneg hC hm]

/-- The nonlocal IMS error is of order the inverse squared block side
times the weighted square sum. -/
public theorem capacity_weighted_localization {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (N b : ℕ) [NeZero N] [NeZero b] {I : Type} [Fintype I]
      (u w : TorusField N) (_hw : ∀ x, 0 ≤ w x) (τ : I → TorusField N)
      (C L A : ℝ), 0 ≤ C → 0 ≤ L → 0 ≤ A →
      (∀ i x, 0 ≤ τ i x ∧ τ i x ≤ 1) →
      (∀ x, ((univ.filter fun i => τ i x ≠ 0).card : ℝ) ≤ C) →
      (∀ i x y, |τ i x - τ i y| ≤ (L / b) * torusDist x y) →
      ∀ M : Matrix (TorusSite N) (TorusSite N) ℝ, FormLE 0 M →
      (∀ x y, |M x y| ≤ A * env r w ![x, y]) →
      ∑ i, (fun x => τ i x * u x) ⬝ᵥ (M *ᵥ fun x => τ i x * u x) ≤
        (C + 1) * (u ⬝ᵥ (M *ᵥ u)) +
          (C + 2 * C ^ 2) * A * L ^ 2 * B * ((b : ℝ) ^ 2)⁻¹ * capacityR (r / 2) w u := by
  obtain ⟨B, hB, henv⟩ := capacity_envelope_bilinear (half_pos hr)
  refine ⟨(8 / r ^ 2) * B, by positivity, ?_⟩
  intro N b _ _ I _ u w hw τ C L A hC hL hA hτ hcount hlip M hM hentry
  have hR : 0 ≤ capacityR (r / 2) w u :=
    sum_nonneg fun x _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hw x) (Real.exp_pos _).le) (sq_nonneg _)
  have he := capacity_cutoff_ims M u τ hM hτ hcount (fun x y => (L / b) * torusDist x y)
    (fun _ _ => mul_nonneg (div_nonneg hL (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)) hlip
  have hcoeff : 0 ≤ C + 2 * C ^ 2 := by positivity
  have hterm (x y : TorusSite N) :
      |u x| * |M x y| * |u y| * ((L / b) * torusDist x y) ^ 2 ≤
        (A * (L / b) ^ 2 * (8 / r ^ 2)) * (|u x| * env (r / 2) w ![x, y] * |u y|) := by
    calc
      _ ≤ |u x| * (A * env r w ![x, y]) * |u y| * ((L / b) * torusDist x y) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hentry x y) (abs_nonneg _)) (abs_nonneg _))
          (sq_nonneg _)
      _ = (A * (L / b) ^ 2 * |u x| * |u y|) * (torusDist x y ^ 2 * env r w ![x, y]) := by ring
      _ ≤ (A * (L / b) ^ 2 * |u x| * |u y|) * ((8 / r ^ 2) * env (r / 2) w ![x, y]) :=
        mul_le_mul_of_nonneg_left (capacity_envelope_distance_sq hr w hw x y)
          (mul_nonneg (mul_nonneg (mul_nonneg hA (sq_nonneg _)) (abs_nonneg _)) (abs_nonneg _))
      _ = _ := by ring
  have hcost : ∑ y, ∑ x, |u x| * |M x y| * |u y| * ((L / b) * torusDist x y) ^ 2 ≤
      A * L ^ 2 * ((8 / r ^ 2) * B) * ((b : ℝ) ^ 2)⁻¹ * capacityR (r / 2) w u := by
    refine (sum_le_sum fun y _ => sum_le_sum fun x _ => hterm x y).trans ?_
    simp only [← mul_sum]
    have hb := henv N w u u hw
    rw [← pow_two, Real.sq_sqrt hR] at hb
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
    rw [div_pow, div_eq_mul_inv]
    ring
  exact he.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hcost hcoeff).trans_eq (by ring)))


end Phi44.Proofs
