module

public import Phi44Eps.Statements.Foundations.FndA.Reflection
import Phi44Eps.Proofs.Foundations.ReflectionPositivity.Symbol
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The resolvent on a torus of even side is reflection positive

`resolventReflectionPositiveTorus` proves `ResolventReflectionPositive.partTorus.Stmt` (paper lines 1068, 1095). The abstract argument of `Markov` treats the two parallel planes at once: the open half is
`0 < x_i < N/2 + k`, and a step between the halves, which occurs only for `k = 1`, joins mirror images.
-/

public section

open Finset

namespace Phi44Eps.Proofs

namespace ResolventReflection

variable {N : ℕ} [NeZero N]

/-- The kernel of `(-Δ+s)⁻¹` on the torus. -/
private noncomputable def torusResolvent (N : ℕ) [NeZero N] (s : ℝ) (x : TorusSite N) : ℝ := torusLaplaceKernel N (fun u => (u + s)⁻¹) x

/-! ### The characters -/

private theorem stdAddChar_angle (a : ZMod N) (z : ℤ) :
    ZMod.stdAddChar (a * (z : ZMod N)) = Complex.exp (((2 * Real.pi * (a.val : ℝ) / N * (z : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hcast : ((((a.val : ℤ) * z : ℤ)) : ZMod N) = a * z := by simp
  rw [← hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

private theorem exp_dot (k : TorusSite N) (z : Site) :
    Complex.exp ((momentumDot (torusMomentum k) z : ℂ) * Complex.I) = ∏ i, ZMod.stdAddChar (k i * (torusProj N z) i) := by
  simp only [torusProj, stdAddChar_angle, ← Complex.exp_sum]
  congr 1
  simp only [momentumDot, torusMomentum]
  push_cast
  rw [sum_mul]

private theorem cos_dot_congr (k : TorusSite N) {z z' : Site} (h : torusProj N z = torusProj N z') :
    Real.cos (momentumDot (torusMomentum k) z) = Real.cos (momentumDot (torusMomentum k) z') := by
  rw [← Complex.exp_ofReal_mul_I_re, ← Complex.exp_ofReal_mul_I_re, exp_dot, exp_dot, h]

private theorem cos_dot_add (k x : TorusSite N) (i : Fin 3) :
    Real.cos (momentumDot (torusMomentum k) (torusRep (x + Pi.single i 1))) =
      Real.cos (momentumDot (torusMomentum k) (torusRep x) + torusMomentum k i) := by
  have h : torusProj N (torusRep (x + Pi.single i 1)) = torusProj N (torusRep x + Pi.single i 1) := by
    rw [torusProj_torusRep]
    funext l
    have := congrFun (torusProj_torusRep x) l
    simp only [torusProj] at this
    by_cases hl : l = i
    · subst hl; simp [torusProj, this]
    · simp [torusProj, this, hl]
  rw [cos_dot_congr k h]
  congr 1
  simp [momentumDot, mul_add, sum_add_distrib, Pi.single_apply]

private theorem cos_dot_sub (k x : TorusSite N) (i : Fin 3) :
    Real.cos (momentumDot (torusMomentum k) (torusRep (x - Pi.single i 1))) =
      Real.cos (momentumDot (torusMomentum k) (torusRep x) - torusMomentum k i) := by
  have h : torusProj N (torusRep (x - Pi.single i 1)) = torusProj N (torusRep x - Pi.single i 1) := by
    rw [torusProj_torusRep]
    funext l
    have := congrFun (torusProj_torusRep x) l
    simp only [torusProj] at this
    by_cases hl : l = i
    · subst hl; simp [torusProj, this]
    · simp [torusProj, this, hl]
  rw [cos_dot_congr k h]
  congr 1
  simp [momentumDot, mul_sub, sum_sub_distrib, Pi.single_apply]

private theorem sum_char (x : TorusSite N) : ∑ k : TorusSite N, ∏ i, ZMod.stdAddChar (k i * x i) = if x = 0 then (N : ℂ) ^ 3 else 0 := by
  classical
  have h (t : ZMod N) : ∑ j : ZMod N, ZMod.stdAddChar (j * t) = if t = 0 then (N : ℂ) else 0 := by
    split_ifs with ht
    · simp [ht, ZMod.card]
    · simp_rw [mul_comm _ t]
      exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N ht)
  rw [← Fintype.piFinset_univ, sum_prod_piFinset univ (fun (c : Fin 3) (j : ZMod N) => ZMod.stdAddChar (j * x c))]
  simp_rw [h]
  split_ifs with ha
  · simp [ha]
  · obtain ⟨c, hc⟩ := Function.ne_iff.mp ha
    exact prod_eq_zero (mem_univ c) (ite_eq_right hc)

private theorem sum_cos_dot (x : TorusSite N) : ∑ k : TorusSite N, Real.cos (momentumDot (torusMomentum k) (torusRep x)) = if x = 0 then (N : ℝ) ^ 3 else 0 := by
  have h := congrArg Complex.re (sum_char x)
  rw [Complex.re_sum] at h
  have e (k : TorusSite N) : (∏ i, ZMod.stdAddChar (k i * x i) : ℂ).re = Real.cos (momentumDot (torusMomentum k) (torusRep x)) := by
    rw [← Complex.exp_ofReal_mul_I_re, exp_dot, torusProj_torusRep]
  simp only [e] at h
  rw [h]
  split_ifs
  · norm_cast
  · rfl

/-- `(-Δ+s)G = δ₀` on the torus. -/
private theorem stepOp_torusResolvent {s : ℝ} (hs : 0 < s) (x : TorusSite N) :
    stepOp (fun i : Fin 3 => (Pi.single i 1 : TorusSite N)) s (torusResolvent N s) x = if x = 0 then 1 else 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have key := sum_cos_dot x
  rw [← sum_congr rfl fun k _ => symbol_identity hs (torusMomentum k) (momentumDot (torusMomentum k) (torusRep x)), sum_add_distrib, sum_comm] at key
  simp only [← cos_dot_add, ← cos_dot_sub, sum_sub_distrib, ← mul_sum] at key
  unfold stepOp torusResolvent torusLaplaceKernel
  calc _ = (N : ℝ)⁻¹ ^ 3 * (if x = 0 then (N : ℝ) ^ 3 else 0) := by
        rw [← key]
        simp only [sum_sub_distrib, ← mul_sum]
        ring
    _ = _ := by
        split_ifs
        · rw [← mul_pow, inv_mul_cancel₀ hN, one_pow]
        · rw [mul_zero]

/-! ### The reflections -/

/-- The representatives of two residues with the sum `c ∈ {0, 1, 2}`. -/
private theorem val_add_val {a b : ZMod N} {c : ℕ} (hN : 2 ≤ N) (hc : c ≤ 2) (h : a + b = c) :
    a.val + b.val + N = c ∨ a.val + b.val = c ∨ a.val + b.val = c + N := by
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have h1 : ((a.val + b.val : ℕ) : ZMod N) = (c : ℕ) := by push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
  rw [ZMod.natCast_eq_natCast_iff] at h1
  rcases le_total c (a.val + b.val) with hle | hle
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp h1.symm
    have : t < 2 := by
      by_contra h2
      have := Nat.mul_le_mul_left N (not_lt.mp h2)
      omega
    interval_cases t <;> omega
  · obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp h1
    have : t < 2 := by
      by_contra h2
      have := Nat.mul_le_mul_left N (not_lt.mp h2)
      have h3 : N = 2 := by omega
      omega
    interval_cases t <;> omega

private theorem eq_of_val {a : ZMod N} {n : ℕ} (h : a.val = n) : a = n := by rw [← h, ZMod.natCast_zmod_val]

/-- The open half `0 < a < M + k` of `ℤ/2M` and the reflection `a ↦ k - a`. -/
private theorem half_disjoint {M k : ℕ} (hN : N = M + M) (hk : k ≤ 1) {a : ZMod N} (h : 0 < a.val ∧ a.val < M + k) :
    ¬(0 < ((k : ZMod N) - a).val ∧ ((k : ZMod N) - a).val < M + k) := by
  have hN0 := NeZero.ne N
  have := val_add_val (a := a) (b := k - a) (c := k) (by omega) (by omega) (by ring)
  omega

private theorem half_fixed {M k : ℕ} (hN : N = M + M) (hk : k ≤ 1) {a : ZMod N} (h : ¬(0 < a.val ∧ a.val < M + k))
    (h' : ¬(0 < ((k : ZMod N) - a).val ∧ ((k : ZMod N) - a).val < M + k)) : (k : ZMod N) - a = a := by
  have hN0 := NeZero.ne N
  have h1 := val_add_val (a := a) (b := k - a) (c := k) (by omega) (by omega) (by ring)
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt ((k : ZMod N) - a)
  exact ZMod.val_injective N (by omega)

private theorem half_cross_add {M k : ℕ} (hN : N = M + M) (hk : k ≤ 1) {a : ZMod N} (h : 0 < a.val ∧ a.val < M + k)
    (h' : 0 < ((k : ZMod N) - (a + 1)).val ∧ ((k : ZMod N) - (a + 1)).val < M + k) : a + 1 = k - a := by
  have hN0 := NeZero.ne N
  have hk1 : k = 1 ∧ a.val = M := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · have h1 := val_add_val (a := a + 1) (b := ((0 : ℕ) : ZMod N) - (a + 1)) (c := 0) (by omega) (by omega) (by ring)
      have h2 : (a + 1).val = a.val + 1 := by
        have : Fact (1 < N) := ⟨by omega⟩
        have h3 : (1 : ZMod N).val = 1 := ZMod.val_one N
        rw [ZMod.val_add_of_lt (by omega), h3]
      omega
    · have h1 := val_add_val (a := a) (b := ((1 : ℕ) : ZMod N) - (a + 1)) (c := 0) (by omega) (by omega) (by push_cast; ring)
      omega
  obtain ⟨rfl, hM⟩ := hk1
  have h3 : a + a = 0 := by
    rw [eq_of_val hM, ← Nat.cast_add, ← hN, ZMod.natCast_self]
  push_cast
  linear_combination h3

private theorem half_cross_sub {M k : ℕ} (hN : N = M + M) (hk : k ≤ 1) {a : ZMod N} (h : 0 < a.val ∧ a.val < M + k)
    (h' : 0 < ((k : ZMod N) - (a - 1)).val ∧ ((k : ZMod N) - (a - 1)).val < M + k) : a - 1 = k - a := by
  have hN0 := NeZero.ne N
  have h1 := val_add_val (a := a) (b := (k : ZMod N) - (a - 1)) (c := k + 1) (by omega) (by omega) (by push_cast; ring)
  obtain ⟨rfl, ha⟩ : k = 1 ∧ a.val = 1 := by omega
  rw [eq_of_val ha]
  push_cast
  ring

omit [NeZero N] in
private theorem torus_steps (i : Fin 3) (c : ZMod N) (k : Fin 3) (x : TorusSite N) :
    let ϑ : TorusSite N → TorusSite N := fun y j => if j = i then c - y j else y j
    (ϑ (x + Pi.single k 1) = ϑ x + Pi.single k 1 ∧ ϑ (x - Pi.single k 1) = ϑ x - Pi.single k 1) ∨
      (ϑ (x + Pi.single k 1) = ϑ x - Pi.single k 1 ∧ ϑ (x - Pi.single k 1) = ϑ x + Pi.single k 1) := by
  intro ϑ
  by_cases h : k = i
  · right
    subst h
    constructor <;> funext l <;> by_cases hl : l = k <;> simp [ϑ, hl] <;> ring
  · left
    constructor <;> funext l <;> by_cases hl : l = i <;> simp [ϑ, hl, Ne.symm h]

end ResolventReflection

open ResolventReflection in
/-- **The resolvent on a torus of even side is reflection positive.** -/
theorem resolventReflectionPositiveTorus : Phi44Eps.ResolventReflectionPositive.partTorus.Stmt := by
  intro s hs N _ hN i k a ha
  obtain ⟨M, hM⟩ := hN
  have hk : (k : ℕ) ≤ 1 := by omega
  have hM2 : N / 2 = M := by omega
  rw [hM2] at ha
  -- a step in another direction does not leave the half
  have hoff {j : Fin 3} (hj : j ≠ i) (t : ZMod N) : (Pi.single j t : TorusSite N) i = 0 := by simp [Ne.symm hj]
  refine kernel_reflection_nonneg (fun k : Fin 3 => (Pi.single k 1 : TorusSite N)) hs.le
    (ϑ := fun y j => if j = i then ((k : ℕ) : ZMod N) - y j else y j) (fun x => ?_)
    (sum_steps_of_perm (e := fun k : Fin 3 => (Pi.single k 1 : TorusSite N)) (ϑ := fun y j => if j = i then ((k : ℕ) : ZMod N) - y j else y j) (Equiv.refl _) (torus_steps i _))
    (P := fun x => 0 < (x i).val ∧ (x i).val < M + (k : ℕ)) (fun x hx => ?_) (fun x h1 h2 => ?_) (fun x j h1 h2 => ?_) (fun x j h1 h2 => ?_)
    (G := torusResolvent N s) Summable.of_finite (stepOp_torusResolvent hs) univ a fun x _ hx => ha x hx
  · funext j
    by_cases hj : j = i <;> simp [hj]
  · simp only [ite_true]
    exact half_disjoint hM hk hx
  · simp only [ite_true] at h2
    funext j
    by_cases hj : j = i
    · subst hj; simp only [ite_true]; exact half_fixed hM hk h1 h2
    · simp only [hj, ite_false]
  · simp only [ite_true, Pi.add_apply] at h2
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same] at h2
      funext l
      by_cases hl : l = j
      · subst hl; simp only [Pi.add_apply, Pi.single_eq_same, ite_true]; exact half_cross_add hM hk h1 h2
      · simp [hl]
    · rw [hoff hj, add_zero] at h2
      exact absurd h2 (half_disjoint hM hk h1)
  · simp only [ite_true, Pi.sub_apply] at h2
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same] at h2
      funext l
      by_cases hl : l = j
      · subst hl; simp only [Pi.sub_apply, Pi.single_eq_same, ite_true]; exact half_cross_sub hM hk h1 h2
      · simp [hl]
    · rw [hoff hj, sub_zero] at h2
      exact absurd h2 (half_disjoint hM hk h1)

end Phi44Eps.Proofs
