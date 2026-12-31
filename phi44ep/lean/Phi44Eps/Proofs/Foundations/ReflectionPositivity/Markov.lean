module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Reflection positivity from the Markov property

Paper lines 1065–1068, for the resolvent `(-Δ+s)⁻¹` on a group `X` with the finitely many steps `± e i`. A reflection `ϑ` maps neighbours to neighbours, the set `P` is one open half, `ϑP` the other one,
the remaining points are fixed by `ϑ`, and a step from `P` to `ϑP` joins a point to its mirror image. If `f` lives in `P` and `(-Δ+s)v = f∘ϑ` with `v` summable, then `∑ f v ≥ 0` (`reflection_nonneg`).

Proof. Let `u = v∘ϑ`, so `(-Δ+s)u = f`, and let `w = v` on `P`, `w = u` elsewhere. Then `∑ f v = ∑ ((-Δ+s)u) w = ∑ u (-Δ+s)w = ∑ w (-Δ+s)w + ∑ (u-w) (-Δ+s)w`. The first sum is a sum of squares, and in the
second one every term is nonnegative: `(-Δ+s)w = n (u-v)` on `P`, where `n(x)` is the number of steps from `x` to `ϑP`.
-/

public section

open Finset

namespace Phi44Eps.Proofs.ResolventReflection

variable {X ι : Type*} [AddCommGroup X] [Fintype ι]

/-- The operator `-Δ + s` for the steps `± e i`. -/
@[expose] def stepOp (e : ι → X) (s : ℝ) (u : X → ℝ) (x : X) : ℝ := s * u x + ∑ i, (2 * u x - u (x + e i) - u (x - e i))

omit [AddCommGroup X] in
private theorem summable_mul {f g : X → ℝ} (hf : Summable f) (hg : Summable g) : Summable fun x => f x * g x := by
  refine Summable.of_norm_bounded (hf.abs.mul_right (∑' y, |g y|)) fun x => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg.abs.le_tsum x fun _ _ => abs_nonneg _) (abs_nonneg _)

private theorem summable_shift {f : X → ℝ} (hf : Summable f) (a : X) : Summable fun x => f (x + a) :=
  (Equiv.addRight a).summable_iff.mpr hf

private theorem tsum_shift (f : X → ℝ) (a : X) : ∑' x, f (x + a) = ∑' x, f x := (Equiv.addRight a).tsum_eq f

private theorem summable_term {u w : X → ℝ} (hu : Summable u) (hw : Summable w) (a : X) :
    Summable fun x => 2 * (u x * w x) - u (x + a) * w x - u (x - a) * w x := by
  simp only [sub_eq_add_neg _ a]
  exact (((summable_mul hu hw).mul_left 2).sub (summable_mul (summable_shift hu a) hw)).sub (summable_mul (summable_shift hu (-a)) hw)

private theorem stepOp_mul (e : ι → X) (s : ℝ) (u w : X → ℝ) (x : X) :
    stepOp e s u x * w x = s * (u x * w x) + ∑ i, (2 * (u x * w x) - u (x + e i) * w x - u (x - e i) * w x) := by
  rw [stepOp, add_mul, sum_mul, mul_assoc]
  congr 1
  exact sum_congr rfl fun i _ => by ring

private theorem summable_stepOp_mul (e : ι → X) (s : ℝ) {u w : X → ℝ} (hu : Summable u) (hw : Summable w) :
    Summable fun x => stepOp e s u x * w x := by
  simp only [stepOp_mul]
  exact ((summable_mul hu hw).mul_left s).add (summable_sum fun i _ => summable_term hu hw (e i))

private theorem tsum_stepOp_mul (e : ι → X) (s : ℝ) {u w : X → ℝ} (hu : Summable u) (hw : Summable w) :
    ∑' x, stepOp e s u x * w x =
      s * ∑' x, u x * w x + ∑ i, (2 * ∑' x, u x * w x - ∑' x, u (x + e i) * w x - ∑' x, u (x - e i) * w x) := by
  have h0 := summable_mul hu hw
  simp only [stepOp_mul]
  rw [(h0.mul_left s).tsum_add (summable_sum fun i _ => summable_term hu hw (e i)), tsum_mul_left,
    Summable.tsum_finsetSum fun i _ => summable_term hu hw (e i)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have h1 := summable_mul (summable_shift hu (e i)) hw
  have h2 := summable_mul (summable_shift hu (-e i)) hw
  simp only [← sub_eq_add_neg] at h2
  rw [((h0.mul_left 2).sub h1).tsum_sub h2, (h0.mul_left 2).tsum_sub h1, tsum_mul_left]

private theorem tsum_move (u w : X → ℝ) (a : X) : ∑' x, u (x + a) * w x = ∑' x, w (x - a) * u x := by
  rw [← tsum_shift (fun x => w (x - a) * u x) a]
  exact tsum_congr fun x => by rw [add_sub_cancel_right, mul_comm]

/-- The operator is symmetric. -/
private theorem stepOp_symm (e : ι → X) (s : ℝ) {u w : X → ℝ} (hu : Summable u) (hw : Summable w) :
    ∑' x, stepOp e s u x * w x = ∑' x, stepOp e s w x * u x := by
  rw [tsum_stepOp_mul e s hu hw, tsum_stepOp_mul e s hw hu]
  simp only [mul_comm (w _) (u _)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have h1 := tsum_move u w (e i)
  have h2 := tsum_move w u (e i)
  simp only [mul_comm (w _) (u _)] at h1 h2 ⊢
  rw [h1, h2]
  ring

private theorem tsum_shift_mul_le {w : X → ℝ} (hw : Summable w) (a : X) : ∑' x, w (x + a) * w x ≤ ∑' x, w x * w x := by
  have h0 := summable_mul hw hw
  have h1 := summable_shift h0 a
  calc ∑' x, w (x + a) * w x ≤ ∑' x, (1 / 2 * (w (x + a) * w (x + a)) + 1 / 2 * (w x * w x)) :=
        (summable_mul (summable_shift hw a) hw).tsum_le_tsum (fun x => by nlinarith [sq_nonneg (w (x + a) - w x)])
          ((h1.mul_left _).add (h0.mul_left _))
    _ = ∑' x, w x * w x := by
        rw [(h1.mul_left _).tsum_add (h0.mul_left _), tsum_mul_left, tsum_mul_left, tsum_shift (fun x => w x * w x) a]
        ring

/-- The operator is nonnegative. -/
private theorem stepOp_nonneg (e : ι → X) {s : ℝ} (hs : 0 ≤ s) {w : X → ℝ} (hw : Summable w) : 0 ≤ ∑' x, stepOp e s w x * w x := by
  rw [tsum_stepOp_mul e s hw hw]
  refine add_nonneg (mul_nonneg hs (tsum_nonneg fun x => mul_self_nonneg _)) (sum_nonneg fun i _ => ?_)
  have h1 := tsum_shift_mul_le hw (e i)
  have h2 := tsum_shift_mul_le hw (-e i)
  simp only [← sub_eq_add_neg] at h2
  linarith

/-- **Reflection positivity of the resolvent.** `P` is an open half, `ϑ` the reflection, `f` lives in `P`, and `v` is the summable solution of `(-Δ+s)v = f∘ϑ`. -/
theorem reflection_nonneg (e : ι → X) {s : ℝ} (hs : 0 ≤ s) {ϑ : X → X} (hϑ : ∀ x, ϑ (ϑ x) = x)
    (hstep : ∀ (u : X → ℝ) (x : X), ∑ i, (u (ϑ (x + e i)) + u (ϑ (x - e i))) = ∑ i, (u (ϑ x + e i) + u (ϑ x - e i)))
    {P : X → Prop} (hP : ∀ x, P x → ¬P (ϑ x)) (hfix : ∀ x, ¬P x → ¬P (ϑ x) → ϑ x = x)
    (hadd : ∀ x i, P x → P (ϑ (x + e i)) → x + e i = ϑ x) (hsub : ∀ x i, P x → P (ϑ (x - e i)) → x - e i = ϑ x)
    {f v : X → ℝ} (hf : ∀ x, ¬P x → f x = 0) (hv : Summable v) (heq : ∀ x, stepOp e s v x = f (ϑ x)) :
    0 ≤ ∑' x, f x * v x := by
  classical
  set u : X → ℝ := fun x => v (ϑ x) with hu
  set w : X → ℝ := fun x => if P x then v x else u x with hw
  have hus : Summable u := (Function.Involutive.toPerm ϑ hϑ).summable_iff.mpr hv
  have hws : Summable w := by
    refine Summable.of_norm_bounded (hv.abs.add hus.abs) fun x => ?_
    simp only [hw]
    split_ifs
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have hsplit (g : X → ℝ) (x : X) : stepOp e s g x = s * g x + (∑ _i : ι, 2 * g x - ∑ i, (g (x + e i) + g (x - e i))) := by
    rw [stepOp, ← sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have hLu (x : X) : stepOp e s u x = f x := by
    have h := heq (ϑ x)
    rw [hϑ] at h
    rw [← h, hsplit, hsplit, hstep v x]
  have hfw (x : X) : f x * v x = stepOp e s u x * w x := by
    rw [hLu]
    by_cases hx : P x
    · simp only [hw, ite_eq_left hx]
    · rw [hf x hx, zero_mul, zero_mul]
  -- the difference `v - w` at a neighbour of a point of `P`
  have hnbr (x y : X) (hy : P (ϑ y) → y = ϑ x) : 0 ≤ (v y - w y) * (u x - v x) := by
    by_cases h1 : P y
    · simp only [hw, ite_eq_left h1, sub_self, zero_mul, le_refl]
    · by_cases h2 : P (ϑ y)
      · have h3 := hy h2
        have h4 : v y - w y = u x - v x := by
          simp only [hw, ite_eq_right h1, hu]
          rw [h3, hϑ]
        rw [h4]
        exact mul_self_nonneg _
      · simp only [hw, ite_eq_right h1, hu, hfix y h1 h2, sub_self, zero_mul, le_refl]
  have hpt (x : X) : stepOp e s w x * w x ≤ stepOp e s w x * u x := by
    by_cases hx : P x
    · have hwx : w x = v x := by simp only [hw, ite_eq_left hx]
      have h0 : stepOp e s v x = 0 := by rw [heq, hf _ (hP x hx)]
      have h1 : stepOp e s w x = ∑ i, ((v (x + e i) - w (x + e i)) + (v (x - e i) - w (x - e i))) := by
        rw [← sub_zero (stepOp e s w x), ← h0, stepOp, stepOp, hwx, add_sub_add_left_eq_sub, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [← sub_nonneg, ← mul_sub, hwx, h1, sum_mul]
      refine sum_nonneg fun i _ => ?_
      rw [add_mul]
      exact add_nonneg (hnbr x _ (hadd x i hx)) (hnbr x _ (hsub x i hx))
    · simp only [hw, ite_eq_right hx, le_refl]
  calc (0 : ℝ) ≤ ∑' x, stepOp e s w x * w x := stepOp_nonneg e hs hws
    _ ≤ ∑' x, stepOp e s w x * u x := (summable_stepOp_mul e s hws hws).tsum_le_tsum hpt (summable_stepOp_mul e s hws hus)
    _ = ∑' x, stepOp e s u x * w x := (stepOp_symm e s hus hws).symm
    _ = ∑' x, f x * v x := tsum_congr fun x => (hfw x).symm

private theorem stepOp_sum (e : ι → X) (s : ℝ) (G : X → ℝ) (S : Finset X) (a : X → ℝ) (b : X → X) (x : X) :
    stepOp e s (fun x => ∑ y ∈ S, a y * G (x - b y)) x = ∑ y ∈ S, a y * stepOp e s G (x - b y) := by
  simp only [stepOp, mul_add, mul_sum, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun y _ => by ring
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [show x + e i - b y = x - b y + e i by abel, show x - e i - b y = x - b y - e i by abel]
    ring

/-- **Reflection positivity of the resolvent**, for its kernel `G`, the summable solution of `(-Δ+s)G = δ₀`. -/
theorem kernel_reflection_nonneg [DecidableEq X] (e : ι → X) {s : ℝ} (hs : 0 ≤ s) {ϑ : X → X} (hϑ : ∀ x, ϑ (ϑ x) = x)
    (hstep : ∀ (u : X → ℝ) (x : X), ∑ i, (u (ϑ (x + e i)) + u (ϑ (x - e i))) = ∑ i, (u (ϑ x + e i) + u (ϑ x - e i)))
    {P : X → Prop} (hP : ∀ x, P x → ¬P (ϑ x)) (hfix : ∀ x, ¬P x → ¬P (ϑ x) → ϑ x = x)
    (hadd : ∀ x i, P x → P (ϑ (x + e i)) → x + e i = ϑ x) (hsub : ∀ x i, P x → P (ϑ (x - e i)) → x - e i = ϑ x)
    {G : X → ℝ} (hG : Summable G) (heq : ∀ x, stepOp e s G x = if x = 0 then 1 else 0)
    (S : Finset X) (a : X → ℝ) (ha : ∀ x ∈ S, a x ≠ 0 → P x) :
    0 ≤ ∑ x ∈ S, ∑ y ∈ S, a x * G (x - ϑ y) * a y := by
  have h := reflection_nonneg e hs hϑ hstep hP hfix hadd hsub (f := fun x => if x ∈ S then a x else 0)
    (v := fun x => ∑ y ∈ S, a y * G (x - ϑ y)) (fun x hx => ?_) (summable_sum fun y _ => ?_) fun x => ?_
  · rw [tsum_eq_sum (s := S) fun x hx => by rw [ite_eq_right hx, zero_mul]] at h
    refine h.trans_eq (sum_congr rfl fun x hx => ?_)
    rw [ite_eq_left hx, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  · by_cases hxS : x ∈ S
    · rw [ite_eq_left hxS]
      by_contra h0
      exact hx (ha x hxS h0)
    · rw [ite_eq_right hxS]
  · have := (summable_shift hG (-ϑ y)).mul_left (a y)
    simpa only [← sub_eq_add_neg] using this
  · rw [stepOp_sum]
    have h1 (y : X) : a y * stepOp e s G (x - ϑ y) = if ϑ x = y then a y else 0 := by
      rw [heq, mul_ite, mul_one, mul_zero]
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [sub_eq_zero.mp h, hϑ]
      · rw [← h, hϑ, sub_self]
    simp only [h1, sum_ite_eq]

end Phi44Eps.Proofs.ResolventReflection
