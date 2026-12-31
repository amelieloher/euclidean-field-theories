module

public import Phi44.Proofs.S7.Coercive.Multiplier
public import Phi44.Proofs.S7.Coercive.Forms
import Phi44.Proofs.S7.Coercive.Scalar
import Phi44.Proofs.Foundations.S7.RefMat.BlockAverage
import Mathlib.Tactic.Linarith

/-! # The block observation and its change under a multiplier, paper lines 1001–1005. -/

open Finset Matrix Real
open scoped Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

private noncomputable def sitesOf (y : TorusSite n) : Finset (TorusSite (b * n)) :=
  univ.filter (inBlock b y)

private theorem row_norm (hb : Odd b) (y : TorusSite n) :
    ∑ x, blockAvg b n y x ^ 2 = ((b : ℝ) ^ 2)⁻¹ := by
  have h := congrArg (fun A : Matrix (TorusSite n) (TorusSite n) ℝ => A y y)
    (blockAvgMulTranspose b hb n)
  simpa only [Matrix.mul_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq,
    mul_one, pow_two] using h

private theorem eq_of_mem_blocks (hb : Odd b) {y z : TorusSite n} {x : TorusSite (b * n)}
    (hy : inBlock b y x) (hz : inBlock b z x) : y = z := by
  by_contra hn
  have h := congrArg (fun A : Matrix (TorusSite n) (TorusSite n) ℝ => A y z)
    (blockAvgMulTranspose b hb n)
  have he : (∑ u, blockAvg b n y u * blockAvg b n z u) = 0 := by
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne hn, mul_zero] using h
  have hnn (u : TorusSite (b * n)) (v : TorusSite n) : 0 ≤ blockAvg b n v u := by
    unfold blockAvg
    rw [Matrix.of_apply]
    split <;> positivity
  have hle := single_le_sum (f := fun u => blockAvg b n y u * blockAvg b n z u)
    (fun u _ => mul_nonneg (hnn u y) (hnn u z)) (mem_univ x)
  rw [he] at hle
  simp only [blockAvg, of_apply, ite_eq_left hy, ite_eq_left hz] at hle
  have hb' : (0 : ℝ) < b := by exact_mod_cast (NeZero.pos b)
  exact (not_le_of_gt (by positivity : 0 < ((b : ℝ) ^ 3)⁻¹ * ((b : ℝ) ^ 3)⁻¹)) hle

private theorem row_on_block (y : TorusSite n) (g : TorusField (b * n)) :
    (blockAvg b n *ᵥ g) y = ∑ x ∈ sitesOf (b := b) y, blockAvg b n y x * g x := by
  rw [mulVec, dotProduct, sitesOf, sum_filter]
  exact sum_congr rfl fun x _ => by by_cases h : inBlock b y x <;> simp [blockAvg, h]

/-- Cauchy–Schwarz against a row of the block average. -/
public theorem coercive_block_row_sq (hb : Odd b) (y : TorusSite n)
    (g : TorusField (b * n)) (G : TorusSite (b * n) → ℝ)
    (hG : ∀ x, inBlock b y x → g x ^ 2 ≤ G x) :
    ((blockAvg b n *ᵥ g) y) ^ 2 ≤
      ((b : ℝ) ^ 2)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), G x := by
  rw [row_on_block]
  have h := sum_mul_sq_le_sq_mul_sq (sitesOf (b := b) y) (blockAvg b n y) g
  have hnorm : (∑ x ∈ sitesOf (b := b) y, (blockAvg b n y x) ^ 2) ≤ ((b : ℝ) ^ 2)⁻¹ := by
    rw [← row_norm hb y]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  exact h.trans (mul_le_mul hnorm
    (sum_le_sum fun x hx => hG x (mem_filter.mp hx).2)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

private theorem sum_block_sq (hb : Odd b) (g : TorusSite n → TorusField (b * n))
    (G : TorusSite (b * n) → ℝ) (hG0 : ∀ x, 0 ≤ G x)
    (hG : ∀ y x, inBlock b y x → g y x ^ 2 ≤ G x) :
    ∑ y, ((blockAvg b n *ᵥ g y) y) ^ 2 ≤ ((b : ℝ) ^ 2)⁻¹ * ∑ x, G x := by
  calc
    _ ≤ ∑ y, ((b : ℝ) ^ 2)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), G x :=
      sum_le_sum fun y _ => coercive_block_row_sq hb y (g y) G (hG y)
    _ ≤ _ := by
      simp only [← mul_sum, sum_filter]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      by_cases h : ∃ y : TorusSite n, inBlock b y x
      · obtain ⟨y, hy⟩ := h
        rw [sum_eq_single y]
        · simp only [ite_eq_left hy]
          exact le_rfl
        · intro z _ hzy
          rw [ite_eq_right (fun hz => hzy (eq_of_mem_blocks hb hz hy))]
        · simp
      · simp only [not_exists] at h
        simp only [h, ite_false, sum_const_zero]
        exact hG0 x

/-- Pairing through `TᵀT` can be evaluated on the coarse torus. -/
public theorem coercive_block_pair (f g : TorusField (b * n)) :
    f ⬝ᵥ (((blockAvg b n)ᵀ * blockAvg b n) *ᵥ g) =
      ∑ y, (blockAvg b n *ᵥ f) y * (blockAvg b n *ᵥ g) y := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]

/-- The factor `1 + b/(1+d)` is controlled in the scaled counting norm by mass and Hardy. -/
public theorem coercive_base_mass (o : TorusSite (b * n)) (f : TorusField (b * n)) :
    ((b : ℝ) ^ 2)⁻¹ * ∑ x, (coerciveBase b o x * f x) ^ 2 ≤
      2 * (coerciveMass b f + coerciveHardy o f) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast (NeZero.pos b)
  simp only [coerciveMass, coerciveHardy, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  let X := 1 + torusDist x o
  have hX : 0 < X := by dsimp [X]; exact add_pos_of_pos_of_nonneg zero_lt_one (coercive_dist_nonneg x o)
  change ((b : ℝ) ^ 2)⁻¹ * ((1 + b / X) * f x) ^ 2 ≤
    2 * (((b : ℝ) ^ 2)⁻¹ * f x ^ 2 + f x ^ 2 / X ^ 2)
  have he : ((b : ℝ) ^ 2)⁻¹ * ((1 + b / X) * f x) ^ 2 = (f x / b + f x / X) ^ 2 := by
    field_simp [hb.ne', hX.ne']
  rw [he, ← div_pow, ← div_eq_inv_mul, ← div_pow]
  nlinarith only [sq_nonneg (f x / b - f x / X)]

/-- Block averaging retains half its unconjugated quadratic form, with a mass and Hardy error. -/
public theorem coercive_block_lower (hb : Odd b) {c s : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2) (o : TorusSite (b * n)) (ψ : TorusField (b * n))
    (hψ : ∀ x y, |ψ x - ψ y| ≤ c * torusDist x y / b)
    (f : TorusField (b * n)) :
    let φ := coerciveExponent b o ψ s
    (1 / 2) * (∑ y, (blockAvg b n *ᵥ f) y ^ 2) -
      16 * exp 1 ^ 2 * (c ^ 2 + s ^ 2) * (coerciveMass b f + coerciveHardy o f) ≤
        (fun x => exp (φ x) * f x) ⬝ᵥ
          (((blockAvg b n)ᵀ * blockAvg b n) *ᵥ fun x => exp (-φ x) * f x) := by
  intro φ
  have hb' : (0 : ℝ) < b := by exact_mod_cast (NeZero.pos b)
  let p (y : TorusSite n) (x : TorusSite (b * n)) := φ x - ψ (scaleSite b y)
  let g (y : TorusSite n) (x : TorusSite (b * n)) := (exp (p y x) - 1) * f x
  let g' (y : TorusSite n) (x : TorusSite (b * n)) := (exp (-p y x) - 1) * f x
  let K := 2 * exp 1 * (c + s)
  let G (x : TorusSite (b * n)) := K ^ 2 * (coerciveBase b o x * f x) ^ 2
  have herr (y : TorusSite n) (x : TorusSite (b * n)) (hx : inBlock b y x) :
      |exp (p y x) - 1| ≤ K * coerciveBase b o x ∧ |exp (-p y x) - 1| ≤ K * coerciveBase b o x := by
    have hh : |ψ x - ψ (scaleSite b y)| ≤ c := by
      refine (hψ ..).trans ((div_le_iff₀ hb').mpr ?_)
      exact mul_le_mul_of_nonneg_left (coercive_block_radius y x hx) hc
    have hp : p y x = (ψ x - ψ (scaleSite b y)) + s * log (coerciveBase b o x) := by
      dsimp [p, φ, coerciveExponent]
      ring
    rw [hp]
    exact coercive_block_err (coercive_base_ge_one b o x) hc hc1 hs hs1 hh
  have hsq (y x) (hx : inBlock b y x) : g y x ^ 2 ≤ G x := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (herr y x hx).1 2
    rw [sq_abs, mul_pow] at h
    simpa only [g, G, mul_pow, mul_assoc] using mul_le_mul_of_nonneg_right h (sq_nonneg (f x))
  have hsq' (y x) (hx : inBlock b y x) : g' y x ^ 2 ≤ G x := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (herr y x hx).2 2
    rw [sq_abs, mul_pow] at h
    simpa only [g', G, mul_pow, mul_assoc] using mul_le_mul_of_nonneg_right h (sq_nonneg (f x))
  have hG0 (x) : 0 ≤ G x := by dsimp [G]; positivity
  have hsum : ((b : ℝ) ^ 2)⁻¹ * ∑ x, G x ≤
      16 * exp 1 ^ 2 * (c ^ 2 + s ^ 2) * (coerciveMass b f + coerciveHardy o f) := by
    have h := mul_le_mul_of_nonneg_left (coercive_base_mass o f) (sq_nonneg K)
    have hnon := add_nonneg (coercive_mass_nonneg b f) (coercive_hardy_nonneg o f)
    have hh : K ^ 2 ≤ 8 * exp 1 ^ 2 * (c ^ 2 + s ^ 2) := by
      calc
        _ = 4 * exp 1 ^ 2 * (c + s) ^ 2 := by dsimp [K]; ring
        _ ≤ _ := by
          have ht : (c + s) ^ 2 ≤ 2 * (c ^ 2 + s ^ 2) :=
            by nlinarith only [sq_nonneg (c - s)]
          nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 4 * exp 1 ^ 2 by positivity)]
    calc
      _ = K ^ 2 * (((b : ℝ) ^ 2)⁻¹ * ∑ x, (coerciveBase b o x * f x) ^ 2) := by
        dsimp only [G]
        rw [← mul_sum]
        ring
      _ ≤ K ^ 2 * (2 * (coerciveMass b f + coerciveHardy o f)) := h
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hh (show 0 ≤ 2 * (coerciveMass b f + coerciveHardy o f) by positivity)
        linarith only [this]
  have he (y : TorusSite n) :
      (blockAvg b n *ᵥ fun x => exp (φ x) * f x) y =
        exp (ψ (scaleSite b y)) * ((blockAvg b n *ᵥ f) y + (blockAvg b n *ᵥ g y) y) := by
    simp only [mulVec, dotProduct, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro x _
    have hx : exp (φ x) = exp (ψ (scaleSite b y)) * exp (p y x) := by
      rw [← exp_add]
      congr 1
      dsimp [p]
      ring
    rw [hx]
    dsimp [g]
    ring
  have he' (y : TorusSite n) :
      (blockAvg b n *ᵥ fun x => exp (-φ x) * f x) y =
        exp (-ψ (scaleSite b y)) * ((blockAvg b n *ᵥ f) y + (blockAvg b n *ᵥ g' y) y) := by
    simp only [mulVec, dotProduct, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro x _
    have hx : exp (-φ x) = exp (-ψ (scaleSite b y)) * exp (-p y x) := by
      rw [← exp_add]
      congr 1
      dsimp [p]
      ring
    rw [hx]
    dsimp [g']
    ring
  rw [coercive_block_pair]
  simp_rw [he, he']
  have hprod (y : TorusSite n) :
      exp (ψ (scaleSite b y)) * exp (-ψ (scaleSite b y)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hlow :
      ∑ y, ((blockAvg b n *ᵥ f) y ^ 2 -
          ((blockAvg b n *ᵥ g y) y ^ 2 + (blockAvg b n *ᵥ g' y) y ^ 2)) / 2 ≤
        ∑ y, (exp (ψ (scaleSite b y)) * ((blockAvg b n *ᵥ f) y + (blockAvg b n *ᵥ g y) y)) *
          (exp (-ψ (scaleSite b y)) * ((blockAvg b n *ᵥ f) y + (blockAvg b n *ᵥ g' y) y)) := by
    apply sum_le_sum
    intro y _
    rw [mul_mul_mul_comm, hprod, one_mul]
    nlinarith only [sq_nonneg ((blockAvg b n *ᵥ f) y + (blockAvg b n *ᵥ g y) y +
      (blockAvg b n *ᵥ g' y) y)]
  simp only [sub_div, add_div, sum_sub_distrib, sum_add_distrib, ← sum_div] at hlow
  have h₁ := (sum_block_sq hb g G hG0 hsq).trans hsum
  have h₂ := (sum_block_sq hb g' G hG0 hsq').trans hsum
  linarith only [hlow, h₁, h₂]

end Phi44.Proofs
