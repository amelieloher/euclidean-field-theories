module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The displacement of one point, summed with a weight

Paper `paper/phi44eps.tex`, line 2350: "Under convolution of symmetric probability kernels the second moments add". For a function `V ≥ 0` of families of sites that is invariant under translations, the sum over
the families with one fixed point does not depend on the index of this point (`tsum_pin_change`). A displacement of the point `x_i` by a kernel `H` can be moved to the weight (`tsum_jump`), and for an even `H`
the weight `|x_u - x_v|²` then becomes `|H| |x_u - x_v|²`, plus the second moment of `H` if `i ∈ {u,v}` (`tsum_jump_sq`). All sums are in `[0,∞]`.
-/

public section

open scoped ENNReal

namespace Phi44Eps.Proofs.InsertionResponse

/-- `|x|²` in `[0,∞]`. -/
@[expose] noncomputable def sq (x : Site) : ℝ≥0∞ := ENNReal.ofReal (siteNorm x ^ 2)

theorem sq_neg (x : Site) : sq (-x) = sq x := by simp [sq, siteNorm_eq]

private theorem siteToSpace_add (x y : Site) : siteToSpace (x + y) = siteToSpace x + siteToSpace y := by
  ext i
  simp [siteToSpace]

private theorem siteToSpace_sub (x y : Site) : siteToSpace (x - y) = siteToSpace x - siteToSpace y := by
  ext i
  simp [siteToSpace]

private theorem parallelogram (x y : Site) : sq (x + y) + sq (x - y) = 2 * (sq x + sq y) := by
  have h := parallelogram_law_with_norm ℝ (siteToSpace x) (siteToSpace y)
  rw [← siteToSpace_add, ← siteToSpace_sub] at h
  have h1 : siteNorm (x + y) ^ 2 + siteNorm (x - y) ^ 2 = 2 * (siteNorm x ^ 2 + siteNorm y ^ 2) := by
    simp only [siteNorm]
    exact h
  rw [sq, sq, sq, sq, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), h1, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_ofNat]

/-- The second moment of an even kernel after a translation. -/
theorem tsum_even_sq {h : Site → ℝ≥0∞} (hh : ∀ z, h (-z) = h z) (a : Site) : ∑' c, h c * sq (c + a) = (∑' c, h c) * sq a + ∑' c, h c * sq c := by
  have h1 : ∑' c, h c * sq (c + a) = ∑' c, h c * sq (c - a) := by
    rw [← (Equiv.neg Site).tsum_eq]
    refine tsum_congr fun c => ?_
    rw [Equiv.neg_apply, hh, ← sq_neg (-c + a), neg_add, neg_neg, sub_eq_add_neg]
  have h2 : 2 * ∑' c, h c * sq (c + a) = 2 * ((∑' c, h c) * sq a + ∑' c, h c * sq c) := by
    calc 2 * ∑' c, h c * sq (c + a) = ∑' c, h c * sq (c + a) + ∑' c, h c * sq (c - a) := by rw [two_mul, ← h1]
      _ = ∑' c, 2 * (h c * sq c + h c * sq a) := by
          rw [← ENNReal.tsum_add]
          exact tsum_congr fun c => by rw [← mul_add, parallelogram, mul_left_comm, mul_add (h c)]
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_right, add_comm]
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-! ### The convolution of two even kernels -/

section Convolution

variable {G q : Site → ℝ≥0∞}

/-- The kernel `G * q` in `[0,∞]`. -/
@[expose] noncomputable def conv (G q : Site → ℝ≥0∞) (z : Site) : ℝ≥0∞ := ∑' a, G a * q (z - a)

theorem conv_neg (hG : ∀ z, G (-z) = G z) (hq : ∀ z, q (-z) = q z) (z : Site) : conv G q (-z) = conv G q z := by
  rw [conv, ← (Equiv.neg Site).tsum_eq]
  refine tsum_congr fun a => ?_
  rw [Equiv.neg_apply, hG, ← hq, neg_sub, sub_eq_add_neg, neg_neg, neg_add_eq_sub]

theorem tsum_conv_mul (f : Site → ℝ≥0∞) : ∑' z, conv G q z * f z = ∑' a, G a * ∑' z, q z * f (z + a) := by
  simp only [conv, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left, ← (Equiv.addRight a).tsum_eq]
  exact tsum_congr fun z => by rw [Equiv.coe_addRight, add_sub_cancel_right, mul_assoc]

theorem tsum_conv : ∑' z, conv G q z = (∑' z, G z) * ∑' z, q z := by
  have h := tsum_conv_mul (G := G) (q := q) fun _ => 1
  simpa only [mul_one, ENNReal.tsum_mul_right] using h

theorem tsum_conv_sq (hq : ∀ z, q (-z) = q z) : ∑' z, conv G q z * sq z = (∑' z, G z * sq z) * ∑' z, q z + (∑' z, G z) * ∑' z, q z * sq z := by
  rw [tsum_conv_mul]
  simp only [tsum_even_sq hq, mul_add]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
  refine congrArg (· + _) ?_
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun a => by ring

end Convolution

/-! ### Families of sites -/

section Families

variable {κ : Type}

/-- Invariance under translations. -/
@[expose] def IsShift (f : (κ → Site) → ℝ≥0∞) : Prop := ∀ (x : κ → Site) (a : Site), f (fun i => x i + a) = f x

/-- The sum over the families with one fixed point does not depend on the index of this point. -/
theorem tsum_pin_change {f : (κ → Site) → ℝ≥0∞} (hf : IsShift f) (i j : κ) : ∑' x : κ → Site, (if x i = 0 then f x else 0) = ∑' x : κ → Site, if x j = 0 then f x else 0 := by
  have h1 (i j : κ) : ∑' x : κ → Site, (if x i = 0 then f x else 0) = ∑' a : Site, ∑' x : κ → Site, if x i = 0 ∧ x j = a then f x else 0 := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun x => ?_
    rw [tsum_eq_single (x j) fun a ha => ite_eq_right fun h => ha h.2.symm]
    simp
  rw [h1 i j, h1 j i, ← (Equiv.neg Site).tsum_eq]
  refine tsum_congr fun a => ?_
  rw [← (Equiv.addRight fun _ : κ => -a).tsum_eq]
  refine tsum_congr fun x => ?_
  have h2 : (Equiv.addRight fun _ : κ => -a) x = fun i => x i + -a := rfl
  rw [h2, hf x (-a)]
  refine if_congr ?_ rfl rfl
  simp only [Equiv.neg_apply, ← sub_eq_add_neg, sub_eq_zero, sub_eq_neg_self]
  exact and_comm

variable [DecidableEq κ]

/-- A displacement of the point `x_i` can be moved to the weight. -/
private theorem tsum_jump_of_ne {V w : (κ → Site) → ℝ≥0∞} (H : Site → ℝ≥0∞) {i j : κ} (hij : j ≠ i) :
    ∑' x : κ → Site, (if x j = 0 then w x * ∑' b, H (x i - b) * V (Function.update x i b) else 0) =
      ∑' y : κ → Site, if y j = 0 then V y * ∑' c, H (c - y i) * w (Function.update y i c) else 0 := by
  let f : (κ → Site) × Site → ℝ≥0∞ := fun t => if t.1 j = 0 then w t.1 * (H (t.1 i - t.2) * V (Function.update t.1 i t.2)) else 0
  let Φ : (κ → Site) × Site → (κ → Site) × Site := fun t => (Function.update t.1 i t.2, t.1 i)
  have hΦ : Function.Involutive Φ := fun t => by simp [Φ]
  have e1 : ∑' x : κ → Site, (if x j = 0 then w x * ∑' b, H (x i - b) * V (Function.update x i b) else 0) = ∑' t, f t := by
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun x => ?_
    by_cases hx : x j = 0
    · simp only [f, hx, ite_true, ENNReal.tsum_mul_left]
    · simp [f, hx]
  rw [e1, ← (hΦ.toPerm Φ).tsum_eq, ENNReal.tsum_prod']
  refine tsum_congr fun y => ?_
  by_cases hy : y j = 0
  · simp only [ite_eq_left hy, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun c => ?_
    simp only [f, Φ, Function.Involutive.coe_toPerm, Function.update_of_ne hij, hy, ite_true, Function.update_self, Function.update_idem, Function.update_eq_self]
    ring
  · simp [f, Φ, hy, Function.update_of_ne hij]

private theorem update_shift (x : κ → Site) (i : κ) (b a : Site) : Function.update (fun k => x k + a) i (b + a) = fun k => Function.update x i b k + a := by
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [Function.update_of_ne h]

private theorem isShift_jump {V w : (κ → Site) → ℝ≥0∞} (hV : IsShift V) (hw : IsShift w) (h : Site → Site → ℝ≥0∞) (hh : ∀ x y a, h (x + a) (y + a) = h x y) (i : κ) :
    IsShift fun x => w x * ∑' b, h (x i) b * V (Function.update x i b) := fun x a => by
  beta_reduce
  rw [hw x a, ← (Equiv.addRight a).tsum_eq]
  refine congrArg (w x * ·) (tsum_congr fun b => ?_)
  rw [Equiv.coe_addRight, hh, update_shift, hV]

/-- **A displacement of one point**, for an invariant weight and any fixed point. -/
theorem tsum_jump [Nontrivial κ] {V w : (κ → Site) → ℝ≥0∞} (hV : IsShift V) (hw : IsShift w) (H : Site → ℝ≥0∞) (i j : κ) :
    ∑' x : κ → Site, (if x j = 0 then w x * ∑' b, H (x i - b) * V (Function.update x i b) else 0) =
      ∑' y : κ → Site, if y j = 0 then V y * ∑' c, H (c - y i) * w (Function.update y i c) else 0 := by
  obtain ⟨k, hk⟩ := exists_ne i
  rw [tsum_pin_change (isShift_jump hV hw (fun x b => H (x - b)) (fun x y a => by rw [add_sub_add_right_eq_sub]) i) j k, tsum_jump_of_ne H hk,
    tsum_pin_change (isShift_jump hw hV (fun x b => H (b - x)) (fun x y a => by rw [add_sub_add_right_eq_sub]) i) k j]

/-- The displacement without a weight. -/
theorem tsum_jump_one [Nontrivial κ] {V : (κ → Site) → ℝ≥0∞} (hV : IsShift V) (H : Site → ℝ≥0∞) (i j : κ) :
    ∑' x : κ → Site, (if x j = 0 then ∑' b, H (x i - b) * V (Function.update x i b) else 0) = (∑' z, H z) * ∑' x : κ → Site, if x j = 0 then V x else 0 := by
  have h := tsum_jump hV (w := fun _ => 1) (fun _ _ => rfl) H i j
  simp only [one_mul, mul_one] at h
  rw [h, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [show ∑' c, H (c - x i) = ∑' z, H z from (Equiv.subRight (x i)).tsum_eq H]
  split_ifs
  · exact mul_comm _ _
  · rw [mul_zero]

omit [DecidableEq κ] in
theorem isShift_sq (u v : κ) : IsShift fun x : κ → Site => sq (x u - x v) := fun x a => by simp only [add_sub_add_right_eq_sub]

/-- The displacement of a point, with the weight `|x_u - x_v|²`. -/
theorem tsum_jump_sq [Nontrivial κ] {V : (κ → Site) → ℝ≥0∞} (hV : IsShift V) {H : Site → ℝ≥0∞} (hH : ∀ z, H (-z) = H z) (i j : κ) {u v : κ} (huv : u ≠ v) :
    ∑' x : κ → Site, (if x j = 0 then sq (x u - x v) * ∑' b, H (x i - b) * V (Function.update x i b) else 0) =
      (∑' z, H z) * (∑' x : κ → Site, if x j = 0 then sq (x u - x v) * V x else 0) +
        if i = u ∨ i = v then (∑' z, H z * sq z) * ∑' x : κ → Site, if x j = 0 then V x else 0 else 0 := by
  rw [tsum_jump hV (isShift_sq u v) H i j]
  have e (y : κ → Site) : ∑' c, H (c - y i) * sq (Function.update y i c u - Function.update y i c v) =
      (∑' z, H z) * sq (y u - y v) + if i = u ∨ i = v then ∑' z, H z * sq z else 0 := by
    have h1 (a : Site) : ∑' c, H (c - y i) * sq (c - a) = (∑' z, H z) * sq (y i - a) + ∑' z, H z * sq z := by
      rw [← tsum_even_sq hH, ← (Equiv.addRight (y i)).tsum_eq]
      exact tsum_congr fun c => by rw [Equiv.coe_addRight, add_sub_cancel_right, add_sub_assoc]
    by_cases hu : i = u
    · subst hu
      simp only [Function.update_self, Function.update_of_ne huv.symm, true_or, ite_true]
      exact h1 _
    · by_cases hv : i = v
      · subst hv
        simp only [Function.update_self, Function.update_of_ne huv, or_true, ite_true]
        rw [← sq_neg (y u - y i), neg_sub, ← h1]
        exact tsum_congr fun c => by rw [← sq_neg, neg_sub]
      · simp only [Function.update_of_ne (Ne.symm hu), Function.update_of_ne (Ne.symm hv), hu, hv, or_self, ite_false, add_zero]
        rw [ENNReal.tsum_mul_right, show ∑' c, H (c - y i) = ∑' z, H z from (Equiv.subRight (y i)).tsum_eq H]
  simp only [e]
  by_cases hi : i = u ∨ i = v
  · simp only [hi, ite_true]
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine tsum_congr fun x => ?_
    split_ifs
    · ring
    · simp
  · simp only [hi, ite_false, add_zero]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    split_ifs
    · ring
    · simp

end Families

end Phi44Eps.Proofs.InsertionResponse
