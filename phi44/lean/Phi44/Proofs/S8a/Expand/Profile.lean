module

public import Phi44.Defs.S8a.StepObjects
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7.Convex.Envelope
import Phi44.Proofs.S7.Levels.Geometry
import Mathlib.Tactic.Linarith

/-! Row sums and the three-profile sum at the coarse scale, lines 1848–1852. -/

open Finset Matrix
open scoped Matrix

namespace Phi44.Proofs.Expand

variable {s N : ℕ} [NeZero s] [NeZero N]

private theorem cdist_scale (x y : TorusSite N) (i : Fin 4) :
    cdist (scaleSite s x i) (scaleSite s y i) = s * cdist (x i) (y i) := by
  let u : TorusSite N := Pi.single i (x i)
  let v : TorusSite N := Pi.single i (y i)
  have hc : torusDist1 u v = cdist (x i) (y i) := by
    unfold torusDist1
    rw [sum_eq_single i]
    · simp [u, v]
    · intro j _ hj
      simp [u, v, Pi.single_eq_of_ne hj, cdist]
    · simp
  have hf : torusDist1 (scaleSite s u) (scaleSite s v) =
      cdist (scaleSite s x i) (scaleSite s y i) := by
    unfold torusDist1
    rw [sum_eq_single i]
    · simp [scaleSite, u, v]
    · intro j _ hj
      simp [u, v, Pi.single_eq_of_ne hj, scaleSite, cdist]
    · simp
  rw [← hc, ← hf, levels_dist1_scale]

private theorem dist_scale (x y : TorusSite N) :
    torusDist (scaleSite s x) (scaleSite s y) = (s : ℝ) * torusDist x y := by
  simp only [torusDist, cdist_scale, Nat.cast_mul, mul_pow, ← mul_sum, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Nat.cast_nonneg s)]

private theorem scaled_row (c : ℝ) (hc : 0 < c) (x : TorusSite (s * N)) :
    ∑ y : TorusSite N, Real.exp (-c * torusDist x (scaleSite s y) / (s : ℝ)) ≤
      convexExpMass (c / 2) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  obtain ⟨z, _, hz⟩ := exists_min_image (univ : Finset (TorusSite N))
    (fun y => torusDist x (scaleSite s y)) univ_nonempty
  calc
    _ ≤ ∑ y : TorusSite N, Real.exp (-(c / 2) * torusDist z y) := by
      refine sum_le_sum fun y hy => Real.exp_le_exp.mpr ?_
      apply (div_le_iff₀ hs).mpr
      have hh := convex_dist_triangle (scaleSite s z) x (scaleSite s y)
      rw [torusDist_comm (scaleSite s z) x, dist_scale] at hh
      have h := hh.trans (add_le_add (hz y hy) le_rfl)
      nlinarith only [mul_le_mul_of_nonneg_left h hc.le]
    _ ≤ _ := convex_sum_exp _ (by positivity) z

@[expose] public noncomputable def fineMass (a : ℝ) : ℝ := (2 * (1 + (a / 2)⁻¹)) ^ 4

private theorem axis_mass {q : ℕ} [NeZero q] {u : ℝ} (hu : 0 < u) (x : ZMod q) :
    ∑ y, Real.exp (-u * cdist x y) ≤ 2 * (1 - Real.exp (-u))⁻¹ := by
  let f (n : ℕ) := Real.exp (-u * n)
  have hf : Summable f := by
    simpa only [f, mul_comm] using Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hu)
  have hv (g : ZMod q → ℕ) (hg : Function.Injective g) : ∑ y, f (g y) ≤ ∑' n, f n := by
    rw [← sum_image (f := f) (s := univ) (g := g) (fun _ _ _ _ h => hg h)]
    exact hf.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)
  have ha := hv (fun y => (x - y).val) (fun _ _ h => sub_right_inj.mp (ZMod.val_injective q h))
  have hb := hv (fun y => (y - x).val) (fun _ _ h => sub_left_inj.mp (ZMod.val_injective q h))
  calc
    _ ≤ ∑ y, (f (x - y).val + f (y - x).val) := by
      refine sum_le_sum fun y _ => ?_
      unfold cdist
      rcases le_total (x - y).val (y - x).val with h | h
      · rw [min_eq_left h]
        exact le_add_of_nonneg_right (Real.exp_nonneg _)
      · rw [min_eq_right h]
        exact le_add_of_nonneg_left (Real.exp_nonneg _)
    _ ≤ 2 * ∑' n, f n := by rw [sum_add_distrib, two_mul]; exact add_le_add ha hb
    _ = _ := by
      simp only [f]
      simp_rw [mul_comm (-u), Real.exp_nat_mul]
      rw [tsum_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))]

private theorem fineMass_scaled (a : ℝ) (ha : 0 < a) (x : TorusSite (s * N)) :
    (∑ y : TorusSite (s * N), Real.exp (-a * torusDist x y / (s : ℝ))) ≤
      fineMass a * (s : ℝ) ^ 4 := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast NeZero.pos s
  have he (y : TorusSite (s * N)) : -a * torusDist x y / (s : ℝ) = -(a / s) * torusDist x y := by ring
  simp only [he]
  have hm : (∑ y : TorusSite (s * N), Real.exp (-(a / (s : ℝ)) * torusDist x y)) ≤
      (2 * (1 - Real.exp (-(a / (s : ℝ) / 2)))⁻¹) ^ 4 := by
    calc
      _ ≤ ∑ y : TorusSite (s * N), Real.exp (-(a / (s : ℝ) / 2) * (torusDist1 x y : ℝ)) := by
        refine sum_le_sum fun y _ => Real.exp_le_exp.mpr ?_
        have h := mul_le_mul_of_nonneg_left (convex_dist1_le x y) (show 0 ≤ a / (s : ℝ) / 2 by positivity)
        linarith only [h]
      _ = ∏ i : Fin 4, ∑ y : ZMod (s * N), Real.exp (-(a / (s : ℝ) / 2) * cdist (x i) y) := by
        rw [Fintype.prod_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [torusDist1, Nat.cast_sum, mul_sum, Real.exp_sum]
      _ ≤ ∏ _i : Fin 4, (2 * (1 - Real.exp (-(a / (s : ℝ) / 2)))⁻¹) :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => Real.exp_nonneg _) (fun i _ => axis_mass (by positivity) (x i))
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  refine hm.trans ?_
  unfold fineMass
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by
    have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (show 0 < a / (s : ℝ) / 2 by positivity))
    positivity)
  have hu : 0 < a / (s : ℝ) / 2 := by positivity
  have h_inv (u : ℝ) (hu : 0 < u) : (1 - Real.exp (-u))⁻¹ ≤ 1 + u⁻¹ := by
    have h1 : 0 < 1 + u := by positivity
    have h2 := Real.add_one_le_exp u
    have h3 : Real.exp (-u) ≤ (1 + u)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ h1 (by linarith only [h2])
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)))]
    have h4 := mul_le_mul_of_nonneg_left (sub_le_sub_left h3 1) (show 0 ≤ 1 + u⁻¹ by positivity)
    have h5 : (1 + u⁻¹) * (1 - (1 + u)⁻¹) = 1 := by field_simp; ring
    rw [h5] at h4
    exact h4
  have heq : (a / (s : ℝ) / 2)⁻¹ = (a / 2)⁻¹ * s := by field_simp
  calc
    _ ≤ 2 * (1 + (a / (s : ℝ) / 2)⁻¹) := mul_le_mul_of_nonneg_left (h_inv _ hu) (by norm_num)
    _ ≤ _ := by rw [heq]; nlinarith only [hs1]

/-- Row and three-column bounds for a profile with the decay of Proposition 7.1. -/
public theorem profile_sums {c D : ℝ} (hc : 0 < c) (hD : 0 ≤ D)
    (J : Matrix (TorusSite (s * N)) (TorusSite N) ℝ)
    (hJ : ∀ x y, |J x y| ≤ D * (s : ℝ)⁻¹ * Real.exp (-c * torusDist x (scaleSite s y) / (s : ℝ))) :
    (∀ x, ∑ y, |J x y| ≤ D * convexExpMass (c / 2) * (s : ℝ)⁻¹) ∧
    (∀ u y z, ∑ x, (s : ℝ)⁻¹ * (|J x u| * |J x y| * |J x z|) ≤
      D ^ 3 * fineMass (c / 2) * Real.exp (-(c / 4) * (torusDist u y + torusDist u z))) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast NeZero.pos s
  constructor
  · intro x
    calc
      _ ≤ ∑ y, D * (s : ℝ)⁻¹ * Real.exp (-c * torusDist x (scaleSite s y) / (s : ℝ)) :=
        sum_le_sum fun y _ => hJ x y
      _ ≤ _ := by
        rw [← mul_sum, mul_right_comm D (convexExpMass (c / 2))]
        exact mul_le_mul_of_nonneg_left (scaled_row c hc x) (mul_nonneg hD (inv_nonneg.mpr hs.le))
  · intro u y z
    let d (x : TorusSite (s * N)) (v : TorusSite N) := torusDist x (scaleSite s v)
    let a := Real.exp (-(c / 4) * (torusDist u y + torusDist u z))
    have ha : 0 ≤ a := Real.exp_nonneg _
    have hf (x : TorusSite (s * N)) :
        Real.exp (-c * d x u / (s : ℝ)) * Real.exp (-c * d x y / (s : ℝ)) *
          Real.exp (-c * d x z / (s : ℝ)) ≤ a * Real.exp (-(c / 2) * d x u / (s : ℝ)) := by
      have hy := convex_dist_triangle (scaleSite s u) x (scaleSite s y)
      have hz := convex_dist_triangle (scaleSite s u) x (scaleSite s z)
      rw [dist_scale, torusDist_comm (scaleSite s u) x] at hy hz
      change (s : ℝ) * torusDist u y ≤ d x u + d x y at hy
      change (s : ℝ) * torusDist u z ≤ d x u + d x z at hz
      unfold a
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h : 0 ≤ d x y + d x z := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      field_simp
      linarith only [hy, hz, h]
    calc
      _ ≤ ∑ x, (D ^ 3 * (s : ℝ)⁻¹ ^ 4 * a) * Real.exp (-(c / 2) * d x u / (s : ℝ)) := by
        refine sum_le_sum fun x _ => ?_
        calc
          _ ≤ (s : ℝ)⁻¹ * ((D * (s : ℝ)⁻¹ * Real.exp (-c * d x u / s)) *
              (D * (s : ℝ)⁻¹ * Real.exp (-c * d x y / s)) *
              (D * (s : ℝ)⁻¹ * Real.exp (-c * d x z / s))) := by
            gcongr
            · exact hJ x u
            · exact hJ x y
            · exact hJ x z
          _ = (D ^ 3 * (s : ℝ)⁻¹ ^ 4) *
              (Real.exp (-c * d x u / s) * Real.exp (-c * d x y / s) *
                Real.exp (-c * d x z / s)) := by ring
          _ ≤ _ := by
            rw [mul_assoc (D ^ 3 * (s : ℝ)⁻¹ ^ 4) a]
            exact mul_le_mul_of_nonneg_left (hf x) (by positivity)
      _ = (D ^ 3 * (s : ℝ)⁻¹ ^ 4 * a) *
            ∑ x, Real.exp (-(c / 2) * torusDist (scaleSite s u) x / (s : ℝ)) := by
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by rw [show d x u = torusDist (scaleSite s u) x from torusDist_comm ..]
      _ ≤ (D ^ 3 * (s : ℝ)⁻¹ ^ 4 * a) * (fineMass (c / 2) * (s : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_left (fineMass_scaled _ (by positivity) _) (by positivity)
      _ = _ := by
        change _ = D ^ 3 * fineMass (c / 2) * a
        field_simp

end Phi44.Proofs.Expand
