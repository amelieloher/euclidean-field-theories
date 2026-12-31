module

public import Phi44.Defs.S7.Admissible
public import Phi44.Proofs.S7.Coercive.Geometry

/-!
# Coarse-field envelopes for the derivative errors

At paper lines 3964–3966, two factors at quarter field are replaced by
one factor at half field. The links of the tree give paths to either
growth site, with a summable kernel left on each eliminated site.
-/

open Finset Real

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

private noncomputable def decay (r : ℝ) (x y : TorusSite N) :=
  exp (-r * torusDist x y)

omit [NeZero N] in
private theorem decay_pos (r : ℝ) (x y : TorusSite N) : 0 < decay r x y := exp_pos _

private noncomputable def fieldWeight (s : TorusField N) (x : TorusSite N) : ℝ := exp (|s x| / 4)

omit [NeZero N] in
private theorem fieldWeight_sq (s : TorusField N) (x : TorusSite N) :
    fieldWeight s x ^ 2 = exp (|s x / 2|) := by
  rw [fieldWeight, pow_two, ← exp_add, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- Two envelopes with a shared external site absorb their product of
field factors into one factor at half field, as in paper line 3964. -/
public theorem metric_error_growth_product {k : ℕ} {r : ℝ} (hr : 0 < r)
    (ys : Fin k → TorusSite N) (a : Fin k) (s : TorusField N) :
    envGrowth (2 * r) 1 ys (fun y => s y / 4) *
      envGrowth (2 * r) 1 ![ys a] (fun y => s y / 4) ≤
      (2 * coerciveExpMass r ^ 2) * envGrowth r 1 ys (fun y => s y / 2) := by
  let M := coerciveExpMass r
  let S := fun p : TorusSite N => ∑ i, torusDist p (ys i)
  let W := fieldWeight s
  let C := fun p => exp (-r * S p)
  have hC (p : TorusSite N) : 0 ≤ C p := exp_nonneg _
  have hM : 0 ≤ M := (coerciveExpMass_pos hr).le
  have hsum (p : TorusSite N) : ∑ q, decay r p q ≤ M := coercive_sum_exp r hr p
  have hsum' (q : TorusSite N) : ∑ p, decay r p q ≤ M := by
    simpa only [decay, coercive_dist_comm] using hsum q
  have hpoint (p q h z : TorusSite N) :
      exp (-(2 * r) * S p) * decay (2 * r) p q * decay (2 * r) h (ys a) * decay (2 * r) h z *
        (W q * W z) ≤
      C p * ((decay r p q * W q ^ 2 * decay r h (ys a) * decay r h z) +
        (decay r p z * W z ^ 2 * decay r p q * decay r h (ys a))) := by
    have hS : torusDist p (ys a) ≤ S p :=
      single_le_sum (fun i _ => coercive_dist_nonneg p (ys i)) (mem_univ a)
    have hdist : torusDist p z ≤ S p + torusDist h (ys a) + torusDist h z := by
      have hh := coercive_dist_triangle (ys a) h z
      rw [coercive_dist_comm (ys a) h] at hh
      linarith only [hS, hh, coercive_dist_triangle p (ys a) z]
    have hS₀ : 0 ≤ S p := sum_nonneg fun i _ => coercive_dist_nonneg p (ys i)
    let L := exp (-(2 * r) * S p) * decay (2 * r) p q * decay (2 * r) h (ys a) * decay (2 * r) h z
    have hL : 0 ≤ L := by dsimp [L, decay]; positivity
    have hq : L ≤ C p * (decay r p q * decay r h (ys a) * decay r h z) := by
      simp only [L, decay, C, ← exp_add]
      apply exp_le_exp.mpr
      linarith only [mul_nonneg hr.le hS₀, mul_nonneg hr.le (coercive_dist_nonneg p q),
        mul_nonneg hr.le (coercive_dist_nonneg h (ys a)), mul_nonneg hr.le (coercive_dist_nonneg h z)]
    have hz : L ≤ C p * (decay r p z * decay r p q * decay r h (ys a)) := by
      simp only [L, decay, C, ← exp_add]
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hdist hr.le, mul_nonneg hr.le (coercive_dist_nonneg p q),
        mul_nonneg hr.le (coercive_dist_nonneg h z)]
    have hw : 0 ≤ W q * W z := mul_nonneg (exp_nonneg _) (exp_nonneg _)
    change L * (W q * W z) ≤ _
    calc
      _ ≤ L * (W q ^ 2 + W z ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (W q - W z), hw]) hL
      _ = L * W q ^ 2 + L * W z ^ 2 := by rw [mul_add]
      _ ≤ (C p * (decay r p q * decay r h (ys a) * decay r h z)) * W q ^ 2 +
          (C p * (decay r p z * decay r p q * decay r h (ys a))) * W z ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hq (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hz (sq_nonneg _))
      _ = _ := by ring
  have hZ (f : TorusSite N → ℝ) (hf : ∀ q, 0 ≤ f q) :
      (∑ q, ∑ h, ∑ z, f q * decay r h (ys a) * decay r h z) ≤ M ^ 2 * ∑ q, f q := by
    calc
      _ = ∑ q, f q * ∑ h, decay r h (ys a) * ∑ z, decay r h z := by
        simp_rw [mul_sum]
        exact sum_congr rfl fun q _ => sum_congr rfl fun h _ => sum_congr rfl fun z _ => by ring
      _ ≤ ∑ q, f q * (M * M) := by
        refine sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (hf q)
        calc
          _ ≤ ∑ h, decay r h (ys a) * M :=
            sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hsum h) (decay_pos ..).le
          _ ≤ M * M := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hsum' (ys a)) hM
      _ = _ := by rw [← sum_mul, sq, mul_comm]
  have hQ (p : TorusSite N) (f : TorusSite N → ℝ) (hf : ∀ z, 0 ≤ f z) :
      (∑ q, ∑ h, ∑ z, f z * decay r p q * decay r h (ys a)) ≤ M ^ 2 * ∑ z, f z := by
    calc
      _ = (∑ q, decay r p q) * ((∑ h, decay r h (ys a)) * ∑ z, f z) := by
        rw [sum_mul]
        refine sum_congr rfl fun q _ => ?_
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun h _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun z _ => by ring
      _ = ((∑ q, decay r p q) * ∑ h, decay r h (ys a)) * ∑ z, f z := by ring
      _ ≤ _ := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hsum p) (hsum' (ys a))
            (sum_nonneg fun h _ => (decay_pos r h (ys a)).le) hM)
          (sum_nonneg fun z _ => hf z)
  have hExpand (r' : ℝ) (p : TorusSite N) (xs : Fin k → TorusSite N) :
      exp (-r' * ∑ i, torusDist p (xs i)) * ∑ q, exp (-r' * torusDist p q + |s q / 4|) =
        ∑ q, exp (-r' * ∑ i, torusDist p (xs i)) * decay r' p q * W q := by
    simp only [mul_sum, exp_add, decay, W, fieldWeight, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact sum_congr rfl fun _ _ => by ring
  simp only [envGrowth, Pi.one_apply, one_mul]
  rw [show (∑ p, exp (-(2 * r) * ∑ i, torusDist p (ys i)) *
      ∑ q, exp (-(2 * r) * torusDist p q + |s q / 4|)) =
      ∑ p, ∑ q, exp (-(2 * r) * S p) * decay (2 * r) p q * W q from
    sum_congr rfl fun p _ => hExpand _ p ys]
  have hExpand' (h : TorusSite N) :
      exp (-(2 * r) * ∑ i : Fin 1, torusDist h (![ys a] i)) *
        ∑ z, exp (-(2 * r) * torusDist h z + |s z / 4|) =
          ∑ z, decay (2 * r) h (ys a) * decay (2 * r) h z * W z := by
    simp only [decay, W, fieldWeight, Fin.sum_univ_one, Matrix.cons_val_zero, mul_sum, exp_add,
      abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [hExpand']
  simp_rw [sum_mul, mul_sum]
  refine sum_le_sum fun p _ => ?_
  simp only [S, exp_add]
  have h₀ : (∑ q, ∑ h, ∑ z, (exp (-(2 * r) * S p) * decay (2 * r) p q * W q) *
      (decay (2 * r) h (ys a) * decay (2 * r) h z * W z)) ≤
      ∑ q, ∑ h, ∑ z, C p * ((decay r p q * W q ^ 2 * decay r h (ys a) * decay r h z) +
        (decay r p z * W z ^ 2 * decay r p q * decay r h (ys a))) := by
    refine sum_le_sum fun q _ => sum_le_sum fun h _ => sum_le_sum fun z _ => ?_
    exact le_trans (le_of_eq (by ring)) (hpoint p q h z)
  refine h₀.trans ?_
  have h₁ := hZ (fun q => decay r p q * W q ^ 2)
    (fun q => mul_nonneg (decay_pos ..).le (sq_nonneg _))
  have h₂ := hQ p (fun z => decay r p z * W z ^ 2)
    (fun z => mul_nonneg (decay_pos ..).le (sq_nonneg _))
  have he (q : TorusSite N) : decay r p q * W q ^ 2 =
      exp (-r * torusDist p q) * exp |s q / 2| := by
    change decay r p q * fieldWeight s q ^ 2 = _
    rw [fieldWeight_sq, decay]
  have hCombined := add_le_add (mul_le_mul_of_nonneg_left h₁ (hC p)) (mul_le_mul_of_nonneg_left h₂ (hC p))
  simp only [mul_sum] at hCombined
  simp only [mul_add, sum_add_distrib]
  refine hCombined.trans_eq ?_
  simp only [he, C, S, M, mul_sum]
  simp only [← exp_add]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun q _ => by simp only [exp_add]; ring

end Phi44.Proofs
