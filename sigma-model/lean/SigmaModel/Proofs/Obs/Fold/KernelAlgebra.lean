module

public import SigmaModel.Defs.Obs.Free
public import SigmaModel.Proofs.Bg.Kernels.Algebra.KernelAlgebra
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Absolute kernel sums and reassociation for the free recursion (L780-L782, L815-L818). -/

public section

namespace SigmaModel.ObsFold

/-- Uniform bounds for the absolute row and column sums. -/
@[expose] def AbsBound {X Y : Type} (K : X → Y → ℝ) : Prop :=
  ∃ r c : ℝ, 0 ≤ r ∧ 0 ≤ c ∧ KernelLe (fun _ _ => 0) 0 K r c

theorem AbsBound.of_weighted {X Y : Type} {K : X → Y → ℝ} {d : X → Y → ℝ}
    {a r c : ℝ} (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y) (h : KernelLe d a K r c) :
    AbsBound K := by
  have bound {I : Type} (f t : I → ℝ) (C : ℝ) (ht : ∀ i, 0 ≤ t i)
      (h : Summable (fun i => Real.exp (a * t i) * ‖f i‖) ∧
        (∑' i, Real.exp (a * t i) * ‖f i‖) ≤ C) :
      Summable (fun i => ‖f i‖) ∧ (∑' i, ‖f i‖) ≤ max C 0 := by
    have hle (i : I) : ‖f i‖ ≤ Real.exp (a * t i) * ‖f i‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ha (ht i)))
    have hs := h.1.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    exact ⟨hs, (hs.tsum_le_tsum hle h.1).trans (h.2.trans (le_max_left _ _))⟩
  refine ⟨max r 0, max c 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · simpa only [zero_mul, Real.exp_zero, one_mul] using
      fun x => bound (K x) (d x) r (hd x) (h.1 x)
  · simpa only [zero_mul, Real.exp_zero, one_mul] using
      fun y => bound (fun x => K x y) (fun x => d x y) c (fun x => hd x y) (h.2 y)

theorem AbsBound.row {X Y : Type} {K : X → Y → ℝ} (h : AbsBound K) (x : X) :
    Summable (fun y => ‖K x y‖) := by
  obtain ⟨_, _, _, _, h⟩ := h
  simpa only [zero_mul, Real.exp_zero, one_mul] using (h.1 x).1

theorem AbsBound.col {X Y : Type} {K : X → Y → ℝ} (h : AbsBound K) (y : Y) :
    Summable (fun x => ‖K x y‖) := by
  obtain ⟨_, _, _, _, h⟩ := h
  simpa only [zero_mul, Real.exp_zero, one_mul] using (h.2 y).1

theorem AbsBound.transpose {X Y : Type} {K : X → Y → ℝ} (h : AbsBound K) :
    AbsBound (kerT K) := by
  obtain ⟨r, c, hr, hc, h⟩ := h
  exact ⟨c, r, hc, hr, h.2, h.1⟩

theorem AbsBound.mul {X Y Z : Type} {K : X → Y → ℝ} {J : Y → Z → ℝ}
    (hk : AbsBound K) (hj : AbsBound J) :
    (∀ x z, Summable fun y => ‖K x y * J y z‖) ∧ AbsBound (kerMul K J) := by
  obtain ⟨r, c, hr, hc, hk⟩ := hk
  obtain ⟨s, t, hs, ht, hj⟩ := hj
  have h := Bg.KernelProduct.proof X Y Z ℝ (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) 0
    K J r c s t le_rfl hr hc hs ht (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ _ _ => by simp) hk hj
  exact ⟨h.1, r * s, c * t, mul_nonneg hr hs, mul_nonneg hc ht, h.2⟩

theorem AbsBound.add {X Y : Type} {K J : X → Y → ℝ} (hk : AbsBound K) (hj : AbsBound J) :
    AbsBound (fun x y => K x y + J x y) := by
  obtain ⟨r, c, hr, hc, hk⟩ := hk
  obtain ⟨s, t, hs, ht, hj⟩ := hj
  have bound {I : Type} {f g : I → ℝ} {u v : ℝ}
      (hf : Summable (fun i => ‖f i‖) ∧ (∑' i, ‖f i‖) ≤ u)
      (hg : Summable (fun i => ‖g i‖) ∧ (∑' i, ‖g i‖) ≤ v) :
      Summable (fun i => ‖f i + g i‖) ∧ (∑' i, ‖f i + g i‖) ≤ u + v := by
    have h := (hf.1.add hg.1).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => norm_add_le (f i) (g i))
    refine ⟨h, (h.tsum_le_tsum (fun i => norm_add_le (f i) (g i)) (hf.1.add hg.1)).trans ?_⟩
    rw [hf.1.tsum_add hg.1]
    exact add_le_add hf.2 hg.2
  refine ⟨r + s, c + t, add_nonneg hr hs, add_nonneg hc ht, ?_⟩
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at hk hj ⊢
  exact ⟨fun x => bound (hk.1 x) (hj.1 x), fun y => bound (hk.2 y) (hj.2 y)⟩

private theorem summable_pair_mul {X Y : Type} {f : X → ℝ} {g : X → Y → ℝ} {r : ℝ}
    (hf : Summable f) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x y, 0 ≤ g x y)
    (hg : ∀ x, Summable (g x) ∧ (∑' y, g x y) ≤ r) :
    Summable (fun p : X × Y => f p.1 * g p.1 p.2) := by
  have hpos : (0 : X × Y → ℝ) ≤ fun p => f p.1 * g p.1 p.2 :=
    fun p => mul_nonneg (hf0 p.1) (hg0 p.1 p.2)
  apply (summable_prod_of_nonneg hpos).mpr
  constructor
  · intro x
    change Summable (fun y => f x * g x y)
    exact (hg x).1.mul_left (f x)
  · simp only [tsum_mul_left]
    exact (hf.mul_right r).of_nonneg_of_le
      (fun x => mul_nonneg (hf0 x) (tsum_nonneg (hg0 x)))
      (fun x => mul_le_mul_of_nonneg_left (hg x).2 (hf0 x))

theorem AbsBound.rowProduct {X Y Z : Type} {K : X → Y → ℝ} {J : Y → Z → ℝ}
    (hk : AbsBound K) (hj : AbsBound J) (x : X) :
    Summable (fun p : Y × Z => ‖K x p.1 * J p.1 p.2‖) := by
  obtain ⟨s, _, _, _, h⟩ := hj
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at h
  simp only [norm_mul]
  exact summable_pair_mul (hk.row x) (fun _ => norm_nonneg _) (fun _ _ => norm_nonneg _) h.1

theorem kerMul_assoc {W X Y Z : Type} {A : W → X → ℝ} {B : X → Y → ℝ} {C : Y → Z → ℝ}
    (hA : AbsBound A) (hB : AbsBound B) (hC : AbsBound C) :
    kerMul (kerMul A B) C = kerMul A (kerMul B C) := by
  funext w z
  obtain ⟨_, c, _, _, h⟩ := hC
  have hc (y : Y) : ‖C y z‖ ≤ c := by
    have hh := h.2 z
    simp only [zero_mul, Real.exp_zero, one_mul] at hh
    exact (hh.1.le_tsum y (fun i _ => norm_nonneg (C i z))).trans hh.2
  have hs : Summable (Function.uncurry fun x y => A w x * B x y * C y z) := by
    refine ((hA.rowProduct hB w).mul_right c |>.of_nonneg_of_le
      (fun p => norm_nonneg (A w p.1 * B p.1 p.2 * C p.2 z)) (fun p => ?_)).of_norm
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hc p.2) (norm_nonneg _)
  change (∑' y, (∑' x, A w x * B x y) * C y z) =
    ∑' x, A w x * (∑' y, B x y * C y z)
  simp only [← tsum_mul_right, ← tsum_mul_left, ← mul_assoc]
  exact hs.tsum_comm

theorem absBound_one {X : Type} : AbsBound (kerOne : X → X → ℝ) := by
  classical
  have h (x : X) :
      Summable (fun y => ‖kerOne x y‖) ∧ (∑' y, ‖kerOne x y‖) ≤ 1 := by
    have ho (y : X) (hy : y ≠ x) : ‖kerOne x y‖ = 0 := by simp [kerOne, Ne.symm hy]
    exact ⟨summable_of_ne_finset_zero (s := {x}) (by simpa using ho), by
      rw [tsum_eq_single x ho]; simp [kerOne]⟩
  refine ⟨1, 1, zero_le_one, zero_le_one, ?_⟩
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul]
  exact ⟨h, fun y => by simpa [kerOne, eq_comm] using h y⟩

theorem kerMul_one_left {X Y : Type} (A : X → Y → ℝ) : kerMul kerOne A = A := by
  classical
  funext x y
  rw [kerMul, tsum_eq_single x]
  · simp [kerOne]
  · intro u hu
    simp [kerOne, Ne.symm hu]

theorem kerMul_one_right {X Y : Type} (A : X → Y → ℝ) : kerMul A kerOne = A := by
  classical
  funext x y
  rw [kerMul, tsum_eq_single y]
  · simp [kerOne]
  · intro u hu
    simp [kerOne, hu]

theorem kerMul_add_left {X Y Z : Type} {A B : X → Y → ℝ} {C : Y → Z → ℝ}
    (hA : AbsBound A) (hB : AbsBound B) (hC : AbsBound C) :
    kerMul (fun x y => A x y + B x y) C =
      fun x z => kerMul A C x z + kerMul B C x z := by
  funext x z
  simp only [kerMul, add_mul]
  exact ((hA.mul hC).1 x z).of_norm.tsum_add (((hB.mul hC).1 x z).of_norm)

theorem kerMul_add_right {X Y Z : Type} {A : X → Y → ℝ} {B C : Y → Z → ℝ}
    (hA : AbsBound A) (hB : AbsBound B) (hC : AbsBound C) :
    kerMul A (fun y z => B y z + C y z) =
      fun x z => kerMul A B x z + kerMul A C x z := by
  funext x z
  simp only [kerMul, mul_add]
  exact ((hA.mul hB).1 x z).of_norm.tsum_add (((hA.mul hC).1 x z).of_norm)

end SigmaModel.ObsFold
