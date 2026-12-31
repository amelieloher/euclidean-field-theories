module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S7.ReferenceCompose
import Phi44.Proofs.S7.Levels.Geometry
import Phi44.Proofs.S7.Levels.ProfileDecay
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Changes in the conditional means and quartic profiles

The differentiated profile estimate of Proposition 7.1 gives Lipschitz bounds
with exponential decay, as used in Proposition 8.12 (paper line 2138).
-/

open Matrix Finset Real

namespace Phi44.Proofs

/-- Both the conditional mean and its change in stiffness retain exponential
decay in the graph distance at the mesh of the coarser scale. -/
public theorem coef_condMean_stiffness (href : GaussianReference.Stmt) :
    ∃ a > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (N : ℕ) [NeZero N], Even N → ∀ (m i : ℕ), i ≤ m →
      ∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ ν' ∈ Set.Icc (1 / 2 : ℝ) 2,
      ∀ x y, let s := (b : ℝ) ^ (m - i)
        let W := K / s * exp (-a * torusDist1 x (scaleSite (b ^ (m - i)) y) / s)
        |condMean b i m N ν t x y| ≤ W ∧
        |condMean b i m N ν t x y - condMean b i m N ν' t x y| ≤ W * |ν - ν'| := by
  obtain ⟨c, hc, C, hC, href⟩ := href
  refine ⟨c / 2, by positivity, C, hC, ?_⟩
  intro b _ hb ho N _ hN m i hi t ht ν hν ν' hν' x y s W
  let f (p : ℝ) := condMean b i m N p t x y
  have hs : 0 < s := by dsimp [s]; positivity
  have hbound p (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) : |f p| + |deriv f p| ≤ W := by
    have hg := ((href b hb ho).1 N hN m p hp t ht).2.2.2.2.2.2.1 i hi x y
    refine ((le_add_of_nonneg_right (by positivity)).trans hg).trans ?_
    dsimp only [W, s]
    rw [div_eq_mul_inv C]
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by positivity)
    apply div_le_div_of_nonneg_right _ hs.le
    have h := levels_dist1_le_two_dist x (scaleSite (b ^ (m - i)) y)
    nlinarith only [mul_le_mul_of_nonneg_left h hc.le]
  refine ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hbound ν hν), ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun p hp => (((href b hb ho).1 N hN m p hp t ht).2.2.1 i hi x y).hasDerivAt.hasDerivWithinAt)
    (fun p hp => (Real.norm_eq_abs _).trans_le
      ((le_add_of_nonneg_left (abs_nonneg (f p))).trans (hbound p hp)))
    (convex_Icc (1 / 2 : ℝ) 2) hν' hν
  simpa only [Real.norm_eq_abs] using h

private theorem coef_weighted_product_diff {ι : Type*} (T : Finset ι) (f g W : ι → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ T, |f i| ≤ W i) (hg : ∀ i ∈ T, |g i| ≤ W i)
    (hd : ∀ i ∈ T, |f i - g i| ≤ W i * δ) :
    |(∏ i ∈ T, f i) - ∏ i ∈ T, g i| ≤ (T.card : ℝ) * δ * ∏ i ∈ T, W i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi IH =>
    have hf' j (hj : j ∈ T) := hf j (mem_insert_of_mem hj)
    have hg' j (hj : j ∈ T) := hg j (mem_insert_of_mem hj)
    have hd' j (hj : j ∈ T) := hd j (mem_insert_of_mem hj)
    have hWi : 0 ≤ W i := (abs_nonneg _).trans (hf i (mem_insert_self _ _))
    have hWT : 0 ≤ ∏ j ∈ T, W j := prod_nonneg fun j hj => (abs_nonneg _).trans (hf' j hj)
    have hprod : |∏ j ∈ T, f j| ≤ ∏ j ∈ T, W j := by
      rw [abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) hf'
    simp only [prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    rw [show f i * (∏ j ∈ T, f j) - g i * (∏ j ∈ T, g j) =
       (f i - g i) * (∏ j ∈ T, f j) + g i * ((∏ j ∈ T, f j) - ∏ j ∈ T, g j) by ring]
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul]
    refine (add_le_add
      (mul_le_mul (hd i (mem_insert_self _ _)) hprod (abs_nonneg _) (mul_nonneg hWi hδ))
      (mul_le_mul (hg i (mem_insert_self _ _)) (IH hf' hg' hd') (abs_nonneg _) hWi)).trans_eq ?_
    ring

private theorem coef_profile_triangle {N s : ℕ} [NeZero N] [NeZero s]
    (x : TorusSite (s * N)) (a r e f : TorusSite N) :
    (s : ℝ) * (torusDist1 a r + torusDist1 a e + torusDist1 a f) ≤
      3 * ((torusDist1 x (scaleSite s a) : ℝ) + torusDist1 x (scaleSite s r) +
        torusDist1 x (scaleSite s e) + torusDist1 x (scaleSite s f)) := by
  have h (y : TorusSite N) : (s : ℝ) * torusDist1 a y ≤
      (torusDist1 x (scaleSite s a) : ℝ) + torusDist1 x (scaleSite s y) := by
    exact_mod_cast (show s * torusDist1 a y ≤
        torusDist1 x (scaleSite s a) + torusDist1 x (scaleSite s y) by
      rw [← levels_dist1_scale, levels_dist1_symm x (scaleSite s a)]
      exact levels_dist1_triangle _ _ _)
  linarith only [h r, h e, h f, Nat.cast_nonneg (α := ℝ) (torusDist1 x (scaleSite s r)),
    Nat.cast_nonneg (α := ℝ) (torusDist1 x (scaleSite s e)),
    Nat.cast_nonneg (α := ℝ) (torusDist1 x (scaleSite s f))]

/-- At each level the quartic profile is bounded and Lipschitz in stiffness
with exponential decay in the three distances from its first leg. -/
public theorem coef_quarticProfile_stiffness (href : GaussianReference.Stmt) :
    ∃ α > (0 : ℝ), ∃ U > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ (N : ℕ) [NeZero N], Even N → ∀ (m : ℕ) (t : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ ν' ∈ Set.Icc (1 / 2 : ℝ) 2,
      ∀ a r e f : TorusSite N,
        let W := U * exp (-α * (torusDist1 a r + torusDist1 a e + torusDist1 a f))
        |quarticProfile b m N ν t ![a, r, e, f]| ≤ W ∧
        |quarticProfile b m N ν t ![a, r, e, f] - quarticProfile b m N ν' t ![a, r, e, f]| ≤
          W * |ν - ν'| := by
  obtain ⟨α, hα, K, hK, hmean⟩ := coef_condMean_stiffness href
  let A := (2 * (1 + (α / 2)⁻¹)) ^ 4
  let U := 4 * K ^ 4 * A
  refine ⟨α / 6, by positivity, U, by dsimp [U, A]; positivity, ?_⟩
  intro b _ hb ho N _ hN m t ht ν hν ν' hν' a r e f W
  let s := (b : ℝ) ^ m
  have hb₀ : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos b)
  have hs : 1 ≤ s := one_le_pow₀ hb₀
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  let d := (torusDist1 a r : ℝ) + torusDist1 a e + torusDist1 a f
  let ys : Fin 4 → TorusSite N := ![a, r, e, f]
  let q (x : TorusSite (b ^ m * N)) (i : Fin 4) :=
    (torusDist1 x (scaleSite (b ^ m) (ys i)) : ℝ)
  let H (p : ℝ) (x : TorusSite (b ^ m * N)) (i : Fin 4) := condMean b 0 m N p t x (ys i)
  let L (x : TorusSite (b ^ m * N)) (i : Fin 4) := K / s * exp (-α * q x i / s)
  have hbase p (hp : p ∈ Set.Icc (1 / 2 : ℝ) 2) x y :
      |condMean b 0 m N p t x y| ≤ K / s * exp (-α * torusDist1 x (scaleSite (b ^ m) y) / s) := by
    simpa only [s, Nat.sub_zero] using (hmean b hb ho N hN m 0 (Nat.zero_le m) t ht p hp p hp x y).1
  constructor
  · have hh := levels_quarticProfile_decay m ν t α K hα (hbase ν hν) a r e f
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (exp_nonneg _))
    dsimp only [U, A]
    nlinarith only [show 0 ≤ K ^ 4 * (2 * (1 + (α / 2)⁻¹)) ^ 4 by positivity]
  · have hterm (x : TorusSite (b ^ m * N)) :
        |(∏ i, H ν x i) - ∏ i, H ν' x i| ≤
          (4 * (K / s) ^ 4 * exp (-(α / 6) * d) * |ν - ν'|) * exp (-(α / 2) * q x 0 / s) := by
      have hh := coef_weighted_product_diff univ (H ν x) (H ν' x) (L x) (abs_nonneg (ν - ν'))
        (fun i _ => hbase ν hν x (ys i)) (fun i _ => hbase ν' hν' x (ys i))
        (fun i _ => by
          simpa only [H, L, q, s, Nat.sub_zero] using
            (hmean b hb ho N hN m 0 (Nat.zero_le m) t ht ν hν ν' hν' x (ys i)).2)
      have htri : s * d ≤ 3 * ∑ i, q x i := by
        rw [Fin.sum_univ_four]
        simpa [s, d, q, ys, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
          using coef_profile_triangle (s := b ^ m) x a r e f
      have hhead : q x 0 ≤ ∑ i, q x i :=
        single_le_sum (f := q x) (fun i _ => Nat.cast_nonneg _) (mem_univ 0)
      have hex : -α * (∑ i, q x i) / s ≤ -(α / 6) * d + -(α / 2) * q x 0 / s := by
        apply (div_le_iff₀ hs₀).mpr
        rw [add_mul, div_mul_cancel₀ _ hs₀.ne']
        nlinarith only [mul_le_mul_of_nonneg_left htri hα.le, mul_le_mul_of_nonneg_left hhead hα.le]
      refine hh.trans ?_
      simp only [L, Fintype.card_fin, card_univ, Nat.cast_ofNat, prod_mul_distrib, prod_const,
        ← exp_sum, ← sum_div, ← mul_sum]
      calc
        _ ≤ 4 * |ν - ν'| * ((K / s) ^ 4 * exp (-(α / 6) * d + -(α / 2) * q x 0 / s)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hex) (by positivity)) (by positivity)
        _ = _ := by rw [exp_add]; ring
    have hsum : ∑ x : TorusSite (b ^ m * N), exp (-(α / 2) * q x 0 / s) ≤ A * s ^ 4 := by
      simp only [q, ys, Matrix.cons_val_zero, levels_dist1_symm _ (scaleSite _ a)]
      exact levels_sum_exp_dist1_mesh (α / 2) s (by positivity) hs (scaleSite _ a)
    unfold quarticProfile
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset (TorusSite (b ^ m * N)))) => hterm x)
    rw [← mul_sum] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by
      dsimp only [W, U, d]
      field_simp [hs₀.ne']))

end Phi44.Proofs
