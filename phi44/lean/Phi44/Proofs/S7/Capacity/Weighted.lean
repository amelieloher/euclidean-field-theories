module

public import Phi44.Statements.S7.WeightedLaplacianBound
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted square and oscillation sums

The estimates relating (R) and (P) at paper lines 1091–1102.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

private theorem capacity_dist_comm {N : ℕ} (x y : TorusSite N) :
    torusDist x y = torusDist y x := by
  simp only [torusDist, cdist, min_comm]

/-- The distance of a coordinate written using a shortest integer representative. -/
public theorem capacity_cdist_valMinAbs {N : ℕ} [NeZero N] (x y : ZMod N) :
    cdist x y = (ZMod.valMinAbs (x - y : ZMod N)).natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cdist, show y - x = -(x - y) by abel]
  by_cases h : x - y = 0
  · simp [h]
  · have : NeZero (x - y) := ⟨h⟩
    rw [ZMod.val_neg_of_ne_zero (x - y)]

/-- The triangle inequality for the Euclidean torus distance. -/
public theorem capacity_dist_triangle {N : ℕ} [NeZero N] (x y z : TorusSite N) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  let v (s t : TorusSite N) : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 fun k => cdist (s k) (t k)
  have hv (s t : TorusSite N) : ‖v s t‖ = torusDist s t := by
    simp [v, torusDist, PiLp.norm_eq_of_L2]
  rw [← hv, ← hv, ← hv]
  refine (le_trans ?_ (norm_add_le (v x y) (v y z)))
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro k _
  simp only [PiLp.add_apply, v, Real.norm_eq_abs, sq_abs]
  apply pow_le_pow_left₀ (by positivity)
  have h : cdist (x k) (z k) ≤ cdist (x k) (y k) + cdist (y k) (z k) := by
    rw [capacity_cdist_valMinAbs, capacity_cdist_valMinAbs, capacity_cdist_valMinAbs,
      show x k - z k = (x k - y k) + (y k - z k) by abel]
    exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le ..)
  exact_mod_cast h

private theorem capacity_exp_cdist {N : ℕ} [NeZero N] {a : ℝ} (ha : 0 < a) (x : ZMod N) :
    (∑ y : ZMod N, Real.exp (-a * cdist x y)) ≤ 2 * (1 - Real.exp (-a))⁻¹ := by
  let g : ℕ → ℝ := fun n => Real.exp (-a * n)
  have hg (n : ℕ) : g n = Real.exp (-a) ^ n := by
    dsimp only [g]
    rw [← Real.exp_nat_mul, mul_comm]
  have hlt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hsum : Summable g := (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).congr
    (fun n => (hg n).symm)
  have hmass (lift : ZMod N → ℕ) (hinj : Function.Injective lift) :
      ∑ y, g (lift y) ≤ (1 - Real.exp (-a))⁻¹ := by
    calc
      _ = ∑ n ∈ univ.image lift, g n := (sum_image (fun _ _ _ _ h => hinj h)).symm
      _ ≤ ∑' n, g n := hsum.sum_le_tsum _ (fun n _ => (Real.exp_pos (-a * n)).le)
      _ = _ := by simp_rw [hg]; exact tsum_geometric_of_lt_one (Real.exp_pos _).le hlt
  have h₁ := hmass (fun y => (x - y).val) (fun y z h => sub_right_inj.mp (ZMod.val_injective N h))
  have h₂ := hmass (fun y => (y - x).val) (fun y z h => sub_left_inj.mp (ZMod.val_injective N h))
  have hmin (y : ZMod N) : g (cdist x y) ≤ g (x - y).val + g (y - x).val := by
    unfold cdist
    rcases le_total (x - y).val (y - x).val with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  refine (sum_le_sum fun y _ => hmin y).trans ?_
  rw [sum_add_distrib]
  linarith only [h₁, h₂]

/-- The mass of the exponential kernel is bounded uniformly in the torus side. -/
public theorem capacity_exp_mass {r : ℝ} (hr : 0 < r) :
    ∃ K > (0 : ℝ), ∀ (N : ℕ) [NeZero N] (x : TorusSite N),
      ∑ y, Real.exp (-r * torusDist x y) ≤ K := by
  let a := r / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have he : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  refine ⟨(2 * (1 - Real.exp (-a))⁻¹) ^ 4, by positivity, ?_⟩
  intro N _ x
  calc
    _ ≤ ∑ y : TorusSite N, Real.exp (-a * ∑ k, (cdist (x k) (y k) : ℝ)) := by
      apply sum_le_sum
      intro y _
      have h (k : Fin 4) : (cdist (x k) (y k) : ℝ) ≤ torusDist x y := by
        unfold torusDist
        apply (Real.le_sqrt (by positivity) (by positivity)).mpr
        exact single_le_sum (f := fun i => (cdist (x i) (y i) : ℝ) ^ 2)
          (fun i _ => sq_nonneg _) (mem_univ k)
      have hs := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin 4))) => h k
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hs ha.le
      dsimp [a] at hh ⊢
      linarith only [hh]
    _ = ∏ k : Fin 4, ∑ y : ZMod N, Real.exp (-a * cdist (x k) y) := by
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun y _ => by rw [mul_sum, Real.exp_sum]
    _ ≤ ∏ _ : Fin 4, 2 * (1 - Real.exp (-a))⁻¹ :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun k _ => capacity_exp_cdist ha (x k))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The exponentially weighted square sum (R), with the rate as a parameter. -/
@[expose] public noncomputable def capacityR {N : ℕ} [NeZero N]
    (r : ℝ) (w u : TorusField N) : ℝ :=
  ∑ x, ∑ y, w x * Real.exp (-r * torusDist x y) * u y ^ 2

/-- The exponentially weighted oscillation sum (P), with the rate as a parameter. -/
@[expose] public noncomputable def capacityP {N : ℕ} [NeZero N]
    (r : ℝ) (w u : TorusField N) : ℝ :=
  ∑ x, ∑ y, w x * Real.exp (-r * torusDist x y) * (u x - u y) ^ 2

private theorem symmetric_kernel_form {X : Type*} [Fintype X] [DecidableEq X]
    (k : X → X → ℝ) (hk : ∀ x y, k x y = k y x) (u : X → ℝ) :
    -(u ⬝ᵥ ((Matrix.of k - Matrix.diagonal (fun x => ∑ y, k x y)) *ᵥ u)) =
      (1 / 2) * ∑ x, ∑ y, k x y * (u x - u y) ^ 2 := by
  have hswap : (∑ x, ∑ y, k x y * u y ^ 2) = ∑ x, ∑ y, k x y * u x ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hk y x]
  have hcross : (∑ x, ∑ y, u y * k y x * u x) = ∑ x, ∑ y, k x y * (u x * u y) := by
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hk y x]; ring
  have hsq (x y) : k x y * (u x - u y) ^ 2 =
      k x y * u x ^ 2 + k x y * u y ^ 2 - 2 * (k x y * (u x * u y)) := by ring
  have hdiag : u ⬝ᵥ (diagonal (fun x => ∑ y, k x y) *ᵥ u) = ∑ x, ∑ y, k x y * u x ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, sum_mul, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [Matrix.sub_mulVec, dotProduct_sub, hdiag, dot_mulVec_eq_sum_sum, Matrix.of_apply,
    hcross, hsq, sum_sub_distrib, sum_add_distrib, ← mul_sum, hswap]
  ring

/-- The weighted Laplacian energy is (P) at the same rate. -/
public theorem capacity_P_eq {N : ℕ} [NeZero N] (r : ℝ) (w u : TorusField N) :
    capacityP r w u = -(u ⬝ᵥ (weightedLaplacian r w *ᵥ u)) := by
  let k := fun (x y : TorusSite N) => (w x + w y) * Real.exp (-r * torusDist x y)
  have hk (x y) : k x y = k y x := by
    simp only [k, add_comm (w x) (w y), capacity_dist_comm x y]
  have hmat : weightedLaplacian r w = Matrix.of k - Matrix.diagonal (fun x => ∑ y, k x y) := by
    ext x y
    simp only [weightedLaplacian, Matrix.of_apply, Matrix.sub_apply, Matrix.diagonal_apply, k]
  have he : (∑ x, ∑ y, w y * Real.exp (-r * torusDist x y) * (u x - u y) ^ 2) =
      capacityP r w u := by
    rw [sum_comm, capacityP]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      rw [capacity_dist_comm y x, ← neg_sub (u x) (u y), neg_sq]
  rw [hmat, symmetric_kernel_form k hk]
  simp only [k, add_mul, sum_add_distrib, he]
  change capacityP r w u = (1 / 2) * (capacityP r w u + capacityP r w u)
  ring

/-- Cost of the square sum, given a bound on the exponential kernel row
sum. Here (u=f+z), with (z) written as (u-f). -/
public theorem capacity_R_cost_of (hΔ : BoundsAtEveryField.deltaw.Stmt) {r : ℝ} (hr : 0 < r) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ (N : ℕ) [NeZero N] (w u f : TorusField N), IsWeight w →
      capacityR r w u ≤ C₁ * (∑ x, w x * u x ^ 2) + 4 * capacityP r w f +
        C₂ * ((u - f) ⬝ᵥ (-laplacian N *ᵥ (u - f))) := by
  obtain ⟨C, hC, hΔ⟩ := hΔ r hr
  obtain ⟨K, hK₀, hK⟩ := capacity_exp_mass hr
  refine ⟨2 * K, by positivity, 4 * C, by positivity, ?_⟩
  intro N _ w u f hw
  let e := fun (x y : TorusSite N) => Real.exp (-r * torusDist x y)
  let z := u - f
  have hsplit (x y) : u y ^ 2 ≤ 2 * u x ^ 2 + 2 * (u x - u y) ^ 2 := by
    nlinarith only [sq_nonneg (2 * u x - u y)]
  have hsplit' (x y) : (u x - u y) ^ 2 ≤ 2 * (f x - f y) ^ 2 + 2 * (z x - z y) ^ 2 := by
    change _ ≤ 2 * (f x - f y) ^ 2 + 2 * ((u x - f x) - (u y - f y)) ^ 2
    nlinarith only [sq_nonneg ((f x - f y) - ((u x - f x) - (u y - f y)))]
  have hfirst : capacityR r w u ≤
      2 * (∑ x, ∑ y, w x * e x y * u x ^ 2) + 4 * capacityP r w f + 4 * capacityP r w z := by
    unfold capacityR capacityP
    simp only [e]
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    have h := mul_le_mul_of_nonneg_left (hsplit x y)
      (mul_nonneg (hw x).1 (Real.exp_pos (-r * torusDist x y)).le)
    have h' := mul_le_mul_of_nonneg_left (hsplit' x y)
      (mul_nonneg (hw x).1 (Real.exp_pos (-r * torusDist x y)).le)
    nlinarith only [h, h']
  have hrow : (∑ x, ∑ y, w x * e x y * u x ^ 2) ≤ K * ∑ x, w x * u x ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    simp only [mul_right_comm (w x) _ (u x ^ 2), ← mul_sum]
    exact (mul_le_mul_of_nonneg_left (hK N x) (mul_nonneg (hw x).1 (sq_nonneg _))).trans_eq
      (mul_comm _ _)
  have hz : capacityP r w z ≤ C * (z ⬝ᵥ (-laplacian N *ᵥ z)) := by
    rw [capacity_P_eq]
    simpa only [neg_mulVec, dotProduct_neg] using hΔ N w z hw
  refine hfirst.trans ?_
  change _ ≤ 2 * K * (∑ x, w x * u x ^ 2) + 4 * capacityP r w f +
    4 * C * (z ⬝ᵥ (-laplacian N *ᵥ z))
  linarith only [hrow, hz]

end Phi44.Proofs
