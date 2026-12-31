module

public import Phi44.Proofs.S7.Capacity.EnvelopeCost
public import Phi44.Proofs.S7.Coercive.Forms
import Phi44.Proofs.S7.Convex.Laplacian
import Phi44.Proofs.S7.Coercive.Geometry
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Assembly of localized fields

Paper lines 1110–1115. Nearby supports are handled by positivity
and bounded overlap. The terms joining distant supports carry an
extra exponential factor in the block side.
-/

open Matrix Finset
open scoped Matrix

namespace Phi44.Proofs

/-- Symmetry of the bilinear pairing for a symmetric real matrix. -/
public theorem capacity_bilinear_comm {X : Type*} [Fintype X] {P : Matrix X X ℝ}
    (hP : P.IsSymm) (u v : X → ℝ) :
    u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
  rw [← dotProduct_transpose_mulVec, hP.eq, dotProduct_comm]

/-- The arithmetic-mean version of Cauchy–Schwarz for a nonnegative form. -/
public theorem capacity_bilinear_abs_le {X : Type*} [Fintype X] {P : Matrix X X ℝ}
    (hPs : P.IsSymm) (hP : FormLE 0 P) (u v : X → ℝ) :
    |u ⬝ᵥ (P *ᵥ v)| ≤ ((u ⬝ᵥ (P *ᵥ u)) + (v ⬝ᵥ (P *ᵥ v))) / 2 := by
  apply abs_le.mpr
  have ha := hP (u + v)
  have hs := hP (u - v)
  simp only [zero_mulVec, dotProduct_zero, mulVec_add, add_dotProduct, dotProduct_add,
    capacity_bilinear_comm hPs v u] at ha
  simp only [zero_mulVec, dotProduct_zero, mulVec_sub, sub_dotProduct, dotProduct_sub,
    capacity_bilinear_comm hPs v u] at hs
  constructor <;> linarith only [ha, hs]

/-- A pointwise sum with bounded overlap has a square sum controlled by
the sum of the individual square sums. -/
public theorem capacity_overlap_square {I : Type*} [Fintype I] (v : I → ℝ) {C : ℝ}
    (hC : ((univ.filter fun i => v i ≠ 0).card : ℝ) ≤ C) :
    (∑ i, v i) ^ 2 ≤ C * ∑ i, v i ^ 2 := by
  classical
  let A := univ.filter fun i => v i ≠ 0
  have hsum : ∑ i, v i = ∑ i ∈ A, v i :=
    (sum_filter_of_ne fun i _ hi => hi).symm
  have hsq : ∑ i, v i ^ 2 = ∑ i ∈ A, v i ^ 2 :=
    (sum_subset (subset_univ A) fun i _ hi => by
      have hh : v i = 0 := by simpa [A] using hi
      simp only [hh, zero_pow (by decide : 2 ≠ 0)]).symm
  rw [hsum, hsq]
  exact (sq_sum_le_card_mul_sum_sq (s := A) (f := v)).trans
    (mul_le_mul_of_nonneg_right hC (sum_nonneg fun _ _ => sq_nonneg _))

/-- Bounded overlap controls the screened form of the sum of supported
fields, using overlap at the two endpoints of a bond. -/
public theorem capacity_screened_assembly {N : ℕ} [NeZero N] {I : Type*} [Fintype I]
    (b : ℕ) {C : ℝ} (hC : 0 ≤ C) (v : I → TorusField N)
    (hoverlap : ∀ x, ((univ.filter fun i => v i x ≠ 0).card : ℝ) ≤ C) :
    coerciveEnergy b (fun x => ∑ i, v i x) ≤ 2 * C * ∑ i, coerciveEnergy b (v i) := by
  classical
  have he (f : TorusField N) :
      coerciveEnergy b f = (∑ k : Fin 4, ∑ x, (f (x + unitSite k) - f x) ^ 2) +
        ((b : ℝ) ^ 2)⁻¹ * ∑ x, f x ^ 2 := by
    rw [coercive_energy_eq, coerciveMass]
    unfold coerciveQ
    rw [convex_laplacian_energy]
  have hb (x : TorusSite N) (k : Fin 4) :
      ((∑ i, v i (x + unitSite k)) - ∑ i, v i x) ^ 2 ≤
        2 * C * ∑ i, (v i (x + unitSite k) - v i x) ^ 2 := by
    rw [← sum_sub_distrib]
    apply capacity_overlap_square
    let A := univ.filter fun i => v i (x + unitSite k) ≠ 0
    let B := univ.filter fun i => v i x ≠ 0
    have hh : (univ.filter fun i => v i (x + unitSite k) - v i x ≠ 0) ⊆ A ∪ B := by
      intro i hi
      apply mem_union.mpr
      by_contra! h
      have ht := (mem_filter.mp hi).2
      have h₁ : v i (x + unitSite k) = 0 := by simpa [A] using h.1
      have h₂ : v i x = 0 := by simpa [B] using h.2
      exact ht (by rw [h₁, h₂, sub_zero])
    have hcard : ((univ.filter fun i => v i (x + unitSite k) - v i x ≠ 0).card : ℝ) ≤
        (A.card : ℝ) + (B.card : ℝ) := by exact_mod_cast (card_le_card hh).trans (card_union_le A B)
    linarith only [hcard, hoverlap (x + unitSite k), hoverlap x]
  have hm (x : TorusSite N) : (∑ i, v i x) ^ 2 ≤ 2 * C * ∑ i, v i x ^ 2 :=
    (capacity_overlap_square (fun i => v i x) (hoverlap x)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hC]) (sum_nonneg fun _ _ => sq_nonneg _))
  simp only [he]
  refine (add_le_add (sum_le_sum fun k _ => sum_le_sum fun x _ => hb x k)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hm x) (by positivity))).trans_eq ?_
  simp only [← mul_sum, sum_add_distrib]
  have hgrad : ∑ k : Fin 4, ∑ x, ∑ i, (v i (x + unitSite k) - v i x) ^ 2 =
      ∑ i, ∑ k : Fin 4, ∑ x, (v i (x + unitSite k) - v i x) ^ 2 := by
    conv_lhs => arg 2; intro k; rw [sum_comm]
    rw [sum_comm]
  rw [hgrad, sum_comm (f := fun x i => v i x ^ 2)]
  ring

/-- The weighted square sum of a field assembled with bounded overlap
is controlled by the individual weighted square sums. -/
public theorem capacity_R_assembly {N : ℕ} [NeZero N] {I : Type*} [Fintype I]
    (r : ℝ) (w : TorusField N) (hw : ∀ x, 0 ≤ w x) (v : I → TorusField N) {C : ℝ}
    (hoverlap : ∀ x, ((univ.filter fun i => v i x ≠ 0).card : ℝ) ≤ C) :
    capacityR r w (fun x => ∑ i, v i x) ≤ C * ∑ i, capacityR r w (v i) := by
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (capacity_overlap_square (fun i => v i y) (hoverlap y))
      (mul_nonneg (hw x) (Real.exp_pos (-r * torusDist x y)).le)).trans_eq ?_
  unfold capacityR
  simp only [mul_sum]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    intro x
    rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun i _ => by ring

private theorem capacity_sum_exchange {I X : Type*} [Fintype I] [Fintype X]
    (F : I → I → X → X → ℝ) :
    (∑ i, ∑ j, ∑ y, ∑ x, F i j y x) = ∑ y, ∑ x, ∑ j, ∑ i, F i j y x := by
  conv_lhs => arg 2; intro i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  conv_lhs => arg 2; intro j; rw [sum_comm]
  rw [sum_comm]

/-- Assembly of the compensated matrix form. The support family
comes with a symmetric neighborhood relation and a uniform bound
on the number of neighboring supports. -/
public theorem capacity_form_assembly {r : ℝ} (hr : 0 < r) :
    ∃ B > (0 : ℝ), ∀ (N : ℕ) [NeZero N] {I : Type} [Fintype I]
      (P : Matrix (TorusSite N) (TorusSite N) ℝ) (w : TorusField N),
      P.IsSymm → FormLE 0 P → (∀ x, 0 ≤ w x) → ∀ A ≥ (0 : ℝ),
      (∀ x y, |P x y| ≤ A * env r w ![x, y]) →
      ∀ (v : I → TorusField N) (near : I → I → Prop) [DecidableRel near] (L C d : ℝ),
      (∀ i j, near i j ↔ near j i) →
      (∀ i, ((univ.filter (near i)).card : ℝ) ≤ L) →
      (∀ x, ((univ.filter fun i => v i x ≠ 0).card : ℝ) ≤ C) →
      (∀ i j x y, ¬ near i j → v i x ≠ 0 → v j y ≠ 0 → d ≤ torusDist x y) →
      (fun x => ∑ i, v i x) ⬝ᵥ (P *ᵥ fun x => ∑ i, v i x) ≤
        L * ∑ i, v i ⬝ᵥ (P *ᵥ v i) +
        A * B * C * Real.exp (-(r / 2) * d) * ∑ i, capacityR (r / 2) w (v i) := by
  obtain ⟨B, hB, henv⟩ := capacity_envelope_bilinear (half_pos hr)
  refine ⟨B, hB, ?_⟩
  intro N _ I _ P w hs hP hw A hA hPe v near _ L C d hsym hn ho hsep
  classical
  let Q (i : I) := v i ⬝ᵥ (P *ᵥ v i)
  let F (i j : I) := v i ⬝ᵥ (P *ᵥ v j)
  let U (x : TorusSite N) := ∑ i, |v i x|
  have hQ (i : I) : 0 ≤ Q i := by
    simpa only [Q, zero_mulVec, dotProduct_zero] using hP (v i)
  have hnear : ∑ i, ∑ j ∈ univ.filter (near i), F i j ≤ L * ∑ i, Q i := by
    have hrow : ∑ i, ∑ j ∈ univ.filter (near i), Q i ≤ L * ∑ i, Q i := by
      simp only [sum_const, nsmul_eq_mul, mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hn i) (hQ i)
    have hswap : ∑ i, ∑ j ∈ univ.filter (near i), Q j = ∑ i, ∑ j ∈ univ.filter (near i), Q i := by
      simp only [sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [hsym j i]
    have hbnd (i j : I) : F i j ≤ (Q i + Q j) / 2 :=
      (le_abs_self _).trans (capacity_bilinear_abs_le hs hP (v i) (v j))
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hbnd i j).trans ?_
    simp only [add_div, sum_add_distrib, ← sum_div, hswap]
    linarith only [hrow]
  have henv' (x y : TorusSite N) (hd : d ≤ torusDist x y) :
      env r w ![x, y] ≤ Real.exp (-(r / 2) * d) * env (r / 2) w ![x, y] := by
    simp only [env, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [mul_left_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (hw z)
    have h := coercive_dist_triangle x z y
    rw [coercive_dist_comm x z] at h
    linarith only [mul_le_mul_of_nonneg_left (hd.trans h) (half_pos hr).le]
  have hfar (i j : I) (hij : ¬ near i j) :
      F i j ≤ (A * Real.exp (-(r / 2) * d)) *
        ∑ y, ∑ x, |v i x| * env (r / 2) w ![x, y] * |v j y| := by
    unfold F
    simp only [dot_mulVec_eq_sum_sum, mul_sum]
    refine sum_le_sum fun y _ => sum_le_sum fun x _ => ?_
    by_cases hxi : v i x = 0
    · simp [hxi]
    by_cases hyj : v j y = 0
    · simp [hyj]
    have hh := (hPe x y).trans (mul_le_mul_of_nonneg_left (henv' x y (hsep i j x y hij hxi hyj)) hA)
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (abs_nonneg (v i x))) (abs_nonneg (v j y))
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact h.trans_eq (by ring)
  have hfar' : ∑ i, ∑ j ∈ univ.filter (fun j => ¬ near i j), F i j ≤
      (A * Real.exp (-(r / 2) * d)) * ∑ y, ∑ x, U x * env (r / 2) w ![x, y] * U y := by
    calc
      _ ≤ ∑ i, ∑ j ∈ univ.filter (fun j => ¬ near i j),
          (A * Real.exp (-(r / 2) * d)) * ∑ y, ∑ x, |v i x| * env (r / 2) w ![x, y] * |v j y| :=
        sum_le_sum fun i _ => sum_le_sum fun j hj => hfar i j (mem_filter.mp hj).2
      _ ≤ ∑ i, ∑ j, (A * Real.exp (-(r / 2) * d)) *
          ∑ y, ∑ x, |v i x| * env (r / 2) w ![x, y] * |v j y| := by
        refine sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => ?_
        apply mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (sum_nonneg fun y _ => sum_nonneg fun x _ => ?_)
        exact mul_nonneg (mul_nonneg (abs_nonneg _) (sum_nonneg fun z _ =>
          mul_nonneg (hw z) (Real.exp_pos _).le)) (abs_nonneg _)
      _ = _ := by
        simp only [U, mul_sum, sum_mul]
        exact capacity_sum_exchange (fun i j (y x : TorusSite N) =>
          A * Real.exp (-(r / 2) * d) * (|v i x| * env (r / 2) w ![x, y] * |v j y|))
  have hR : capacityR (r / 2) w U ≤ C * ∑ i, capacityR (r / 2) w (v i) := by
    have h := capacity_R_assembly (r / 2) w hw (fun i x => |v i x|) (fun x => by
      simpa only [abs_ne_zero] using ho x)
    simpa only [capacityR, sq_abs] using h
  have hR₀ : 0 ≤ capacityR (r / 2) w U :=
    sum_nonneg fun z _ => sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hw z) (Real.exp_pos _).le) (sq_nonneg _)
  have hfinal := henv N w U U hw
  have hnU (x : TorusSite N) : 0 ≤ U x := sum_nonneg fun _ _ => abs_nonneg _
  simp only [abs_of_nonneg (hnU _)] at hfinal
  rw [← pow_two, Real.sq_sqrt hR₀] at hfinal
  have hsum : (fun x => ∑ i, v i x) ⬝ᵥ (P *ᵥ fun x => ∑ i, v i x) = ∑ i, ∑ j, F i j := by
    simp only [F, dot_mulVec_eq_sum_sum, mul_sum, sum_mul]
    exact (capacity_sum_exchange (fun i j (y x : TorusSite N) => v i x * P x y * v j y)).symm
  rw [hsum]
  have he : ∑ i, ∑ j, F i j = (∑ i, ∑ j ∈ univ.filter (near i), F i j) +
      ∑ i, ∑ j ∈ univ.filter (fun j => ¬ near i j), F i j := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_filter_add_sum_filter_not univ (near i) (F i)).symm
  rw [he]
  refine add_le_add hnear (hfar'.trans ?_)
  exact (mul_le_mul_of_nonneg_left (hfinal.trans (mul_le_mul_of_nonneg_left hR hB.le))
    (mul_nonneg hA (Real.exp_pos _).le)).trans_eq (by ring)

end Phi44.Proofs
