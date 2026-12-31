module

public import Phi44.Defs.S7.Admissible
public import Phi44.Proofs.S7.Coercive.Geometry

/-!
# Joining derivative envelopes through a summed site

Each product of derivatives at line 4812 contains a common score and
gradient index. Summing that index spends a fixed part of the decay
rate and absorbs the two field factors into the bracket at twice the
field.
-/

open Matrix Real Finset

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private noncomputable def decay (r : ℝ) (x y : TorusSite N) : ℝ := exp (-r * torusDist x y)

omit [NeZero N] in
private theorem decay_pos (r : ℝ) (x y : TorusSite N) : 0 < decay r x y := exp_pos _

private theorem joined_distance {k : ℕ} (a : Fin k → TorusSite N) (x y v : TorusSite N) :
    (∑ i, torusDist x (a i)) ≤
      (∑ i, torusDist y (a i)) + (k : ℝ) * (torusDist x v + torusDist y v) := by
  have hh (i : Fin k) : torusDist x (a i) ≤ torusDist y (a i) + (torusDist x v + torusDist y v) := by
    have h := coercive_dist_triangle x v y
    rw [coercive_dist_comm v y] at h
    linarith only [h, coercive_dist_triangle x y (a i)]
  simpa only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add] using
    sum_le_sum (s := univ) (fun i _ => hh i)

private theorem joined_pointwise {k l : ℕ} (a : Fin k → TorusSite N) (b : Fin l → TorusSite N)
    (hl : l ≤ 3) {r : ℝ} (hr : 0 < r) (x y v z w : TorusSite N) :
    (exp (-(8 * r) * (∑ i, torusDist x (a i))) * decay (8 * r) x v * decay (8 * r) x z) *
        (exp (-(8 * r) * (∑ i, torusDist y (b i))) * decay (8 * r) y v * decay (8 * r) y w) ≤
      (exp (-r * ((∑ i, torusDist x (a i)) + ∑ i, torusDist x (b i))) * decay r x z) *
        (decay r x v * decay r y v * decay r y w) := by
  simp only [decay, ← exp_add]
  apply exp_le_exp.mpr
  let dx := torusDist x v
  let dy := torusDist y v
  let Bx := ∑ i, torusDist x (b i)
  let By := ∑ i, torusDist y (b i)
  let Ax := ∑ i, torusDist x (a i)
  have he : Bx ≤ By + 3 * (dx + dy) := (joined_distance b x y v).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hl)
      (add_nonneg (coercive_dist_nonneg _ _) (coercive_dist_nonneg _ _))) _)
  have hbudget :
      Ax + Bx + torusDist x z + (dx + dy + torusDist y w) ≤
        8 * (Ax + dx + torusDist x z + (By + dy + torusDist y w)) := by
    linarith only [he, show 0 ≤ Ax from sum_nonneg fun _ _ => coercive_dist_nonneg _ _,
      show 0 ≤ By from sum_nonneg fun _ _ => coercive_dist_nonneg _ _,
      show 0 ≤ dx from coercive_dist_nonneg _ _, show 0 ≤ dy from coercive_dist_nonneg _ _,
      coercive_dist_nonneg x z, coercive_dist_nonneg y w]
  have h := mul_le_mul_of_nonneg_left hbudget hr.le
  dsimp only [dx, dy, Bx, By, Ax] at h
  linarith only [h]

private theorem joined_sum_spare {r : ℝ} (hr : 0 < r) (x : TorusSite N) :
    (∑ v, ∑ y, ∑ w, decay r x v * decay r y v * decay r y w) ≤ coerciveExpMass r ^ 3 := by
  let B := coerciveExpMass r
  have hB : 0 ≤ B := (coerciveExpMass_pos hr).le
  have hrow (x : TorusSite N) : (∑ y, decay r x y) ≤ B := coercive_sum_exp r hr x
  have hcol (y : TorusSite N) : (∑ x, decay r x y) ≤ B := by
    simpa only [decay, coercive_dist_comm] using hrow y
  simp only [mul_assoc, ← mul_sum]
  calc
    _ ≤ ∑ v, decay r x v * ∑ y, decay r y v * B := by
      exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hrow y) (decay_pos ..).le) (decay_pos ..).le
    _ ≤ ∑ v, decay r x v * (B * B) := by
      refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (decay_pos ..).le
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hcol v) hB
    _ ≤ B ^ 3 := by
      rw [← sum_mul, pow_succ, pow_two]
      exact (mul_le_mul_of_nonneg_right (hrow x) (mul_nonneg hB hB)).trans_eq (by ring)

private theorem joined_sum_first {k l : ℕ}
    (a : Fin k → TorusSite N) (b : Fin l → TorusSite N) {r : ℝ} (hr : 0 < r)
    (F : TorusSite N → ℝ) (hF : ∀ i, 0 ≤ F i) :
    (∑ x, ∑ z, ∑ v, ∑ y, ∑ w,
      (exp (-r * ((∑ i, torusDist x (a i)) + ∑ i, torusDist x (b i))) * decay r x z * F z) *
      (decay r x v * decay r y v * decay r y w)) ≤
      coerciveExpMass r ^ 3 * (∑ x, ∑ z, exp (-r * ((∑ i, torusDist x (a i)) +
        ∑ i, torusDist x (b i))) * decay r x z * F z) := by
  let A (x z : TorusSite N) :=
    exp (-r * ((∑ i, torusDist x (a i)) + ∑ i, torusDist x (b i))) * decay r x z * F z
  change (∑ x, ∑ z, ∑ v, ∑ y, ∑ w, A x z * (decay r x v * decay r y v * decay r y w)) ≤
    coerciveExpMass r ^ 3 * ∑ x, ∑ z, A x z
  simp only [← mul_sum]
  calc
    _ ≤ ∑ x, ∑ z, A x z * coerciveExpMass r ^ 3 := by
      exact sum_le_sum fun x _ => sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (by simpa only [← mul_sum] using joined_sum_spare hr x)
          (mul_nonneg (mul_nonneg (exp_nonneg _) (decay_pos ..).le) (hF z))
    _ = _ := by
      rw [mul_comm (coerciveExpMass r ^ 3)]
      simp only [sum_mul]

/-- The product of two growth brackets with a common derivative index
is bounded after summing that index. The three external indices are
distributed between the two arrays. -/
public theorem cubic_joined_envGrowth {k l : ℕ} (hk : k ≤ 3) (hl : l ≤ 3)
    {r : ℝ} (hr : 0 < r) (a : Fin k → TorusSite N) (b : Fin l → TorusSite N) (φ : TorusField N) :
    (∑ v, envGrowth (8 * r) 1 (Fin.cons v a) φ * envGrowth (8 * r) 1 (Fin.cons v b) φ) ≤
      (2 * coerciveExpMass r ^ 3) * envGrowth r 1 (Fin.append a b) ((2 : ℝ) • φ) := by
  let M := coerciveExpMass r ^ 3
  let Q (z : TorusSite N) := exp |φ z|
  let L (a : Fin k → TorusSite N) (b : Fin l → TorusSite N) (x z : TorusSite N) :=
    exp (-r * ((∑ i, torusDist x (a i)) + ∑ i, torusDist x (b i))) * decay r x z * Q z ^ 2
  let P (x y v z w : TorusSite N) :=
    (exp (-(8 * r) * (∑ i, torusDist x (a i))) * decay (8 * r) x v * decay (8 * r) x z) *
      (exp (-(8 * r) * (∑ i, torusDist y (b i))) * decay (8 * r) y v * decay (8 * r) y w)
  let U (x y v z w : TorusSite N) :=
    L a b x z * (decay r x v * decay r y v * decay r y w)
  let V (x y v z w : TorusSite N) :=
    L a b y w * (decay r y v * decay r x v * decay r x z)
  have hQ (z : TorusSite N) : 0 ≤ Q z := exp_nonneg _
  have h (x y v z w : TorusSite N) : P x y v z w * (Q z * Q w) ≤ U x y v z w + V x y v z w := by
    have h₁ := joined_pointwise a b hl hr x y v z w
    have h₂ := joined_pointwise b a hk hr y x v w z
    have h₂' : P x y v z w ≤
        (exp (-r * ((∑ i, torusDist y (a i)) + ∑ i, torusDist y (b i))) * decay r y w) *
          (decay r y v * decay r x v * decay r x z) := by
      simpa only [P, mul_comm, add_comm] using h₂
    have hn : 0 ≤ P x y v z w := by dsimp [P, decay]; positivity
    calc
      _ ≤ P x y v z w * (Q z ^ 2 + Q w ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (Q z - Q w), mul_nonneg (hQ z) (hQ w)]) hn
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add
          ((mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans_eq (by dsimp [U, L]; ring))
          ((mul_le_mul_of_nonneg_right h₂' (sq_nonneg _)).trans_eq (by dsimp [V, L]; ring))
  have g (v : TorusSite N) : envGrowth (8 * r) 1 (Fin.cons v a) φ *
      envGrowth (8 * r) 1 (Fin.cons v b) φ = ∑ x, ∑ z, ∑ y, ∑ w, P x y v z w * (Q z * Q w) := by
    let E₁ (x z : TorusSite N) := exp (-(8 * r) * (∑ i, torusDist x (a i))) *
      decay (8 * r) x v * decay (8 * r) x z * Q z
    let E₂ (y w : TorusSite N) := exp (-(8 * r) * (∑ i, torusDist y (b i))) *
      decay (8 * r) y v * decay (8 * r) y w * Q w
    have hg₁ : envGrowth (8 * r) 1 (Fin.cons v a) φ = ∑ x, ∑ z, E₁ x z := by
      simp only [envGrowth, Pi.one_apply, one_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        E₁, decay, Q, mul_add, exp_add]
      exact sum_congr rfl fun x _ => by
        rw [mul_sum]
        exact sum_congr rfl fun z _ => by ring
    have hg₂ : envGrowth (8 * r) 1 (Fin.cons v b) φ = ∑ y, ∑ w, E₂ y w := by
      simp only [envGrowth, Pi.one_apply, one_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        E₂, decay, Q, mul_add, exp_add]
      exact sum_congr rfl fun y _ => by
        rw [mul_sum]
        exact sum_congr rfl fun w _ => by ring
    rw [hg₁, hg₂]
    calc
      _ = ∑ x, ∑ z, E₁ x z * ∑ y, ∑ w, E₂ y w := by simp only [sum_mul]
      _ = _ := by
        simp only [Finset.mul_sum]
        exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => sum_congr rfl fun y _ =>
          sum_congr rfl fun w _ => by dsimp [E₁, E₂, P]; ring
  have hU :
      (∑ v, ∑ x, ∑ z, ∑ y, ∑ w, U x y v z w) =
        ∑ x, ∑ z, ∑ v, ∑ y, ∑ w, U x y v z w := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hV :
      (∑ v, ∑ x, ∑ z, ∑ y, ∑ w, V x y v z w) =
        ∑ y, ∑ w, ∑ v, ∑ x, ∑ z, V x y v z w := by
    calc
      _ = ∑ v, ∑ x, ∑ y, ∑ w, ∑ z, V x y v z w := by
        refine sum_congr rfl fun v _ => sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_comm
      _ = ∑ v, ∑ y, ∑ w, ∑ x, ∑ z, V x y v z w := by
        refine sum_congr rfl fun v _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_comm
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_comm
  have hL : (∑ x, ∑ z, L a b x z) = envGrowth r 1 (Fin.append a b) ((2 : ℝ) • φ) := by
    unfold envGrowth
    simp only [Pi.one_apply, one_mul, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold L Q decay
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [mul_assoc, ← exp_nat_mul, ← exp_add]
    norm_num
  have hU' := joined_sum_first a b hr (fun z => Q z ^ 2) (fun z => sq_nonneg _)
  have hV' := joined_sum_first b a hr (fun z => Q z ^ 2) (fun z => sq_nonneg _)
  simp_rw [g]
  refine (sum_le_sum fun v _ => sum_le_sum fun x _ => sum_le_sum fun z _ =>
    sum_le_sum fun y _ => sum_le_sum fun w _ => h x y v z w).trans ?_
  simp only [sum_add_distrib, hU, hV]
  have h₁ : ∑ x, ∑ z, ∑ v, ∑ y, ∑ w, U x y v z w ≤ M * (∑ x, ∑ z, L a b x z) := hU'
  have h₂ : ∑ y, ∑ w, ∑ v, ∑ x, ∑ z, V x y v z w ≤ M * (∑ x, ∑ z, L a b x z) := by
    simpa only [V, L, add_comm, M] using hV'
  have hh := add_le_add h₁ h₂
  rw [hL] at hh
  exact hh.trans_eq (by dsimp [M]; ring)

end Phi44.Proofs
