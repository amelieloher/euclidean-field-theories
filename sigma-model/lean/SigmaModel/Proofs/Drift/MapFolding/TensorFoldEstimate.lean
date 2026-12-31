module

public import SigmaModel.Defs.Drift.Map
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Finite linear combinations of folding estimates

L2435–L2438. After summing over the finitely many diagram shapes,
the plane limit, absolute convergence, and the winding estimate persist.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapFold

structure TensorFoldEstimate {d n : ℕ} (c H : ℝ)
    (F : ∀ s : ℕ, [NeZero s] → DriftTensor d (Site s s) (n + 1))
    (T : DriftTensor d Lattice (n + 1)) : Prop where
  limit : ∀ x w, Tendsto (fun s : ℕ => F (s + 3)
    (fun i => (Periods.square (s + 3) (s + 3)).proj (x i)) w) atTop (𝓝 (T x w))
  absolute : ∀ s : ℕ, ∀ [NeZero s], let P := Periods.square s s
    ∀ (I : Fin (n + 1) → Site s s) (w : Fin (n + 1) → Amb d),
      Summable (fun z : (i : Fin n) → {z : Lattice // P.proj z = I i.succ} =>
      |T (Fin.cons (P.lift (I 0)) (fun i => (z i).val)) w|)
  bound : ∀ s : ℕ, ∀ [NeZero s], let P := Periods.square s s
    driftTensorNorm P.dist c (fun I w => F s I w - driftFoldTensor P T I w) ≤
      ENNReal.ofReal (H * Real.exp (-c * s))

open Classical in
theorem tensor_fold_linear_combination {d n : ℕ} {Z : Type} [Fintype Z]
    (c : ℝ) (H k : Z → ℝ) (hH : ∀ a, 0 ≤ H a)
    (F : Z → ∀ s : ℕ, [NeZero s] → DriftTensor d (Site s s) (n + 1))
    (T : Z → DriftTensor d Lattice (n + 1))
    (h : ∀ a, TensorFoldEstimate c (H a) (F a) (T a)) :
    TensorFoldEstimate c (∑ a, |k a| * H a)
      (fun s _ I w => ∑ a, k a * F a s I w)
      (fun x w => ∑ a, k a * T a x w) := by
  classical
  constructor
  · intro x w
    exact tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul ((h a).limit x w)
  · intro s _ P I w
    let S := (i : Fin n) → {z : Lattice // P.proj z = I i.succ}
    let U (z : S) : Fin (n + 1) → Lattice := Fin.cons (P.lift (I 0)) (fun i => (z i).val)
    have hs (a : Z) : Summable (fun z : S => |k a| * |T a (U z) w|) :=
      ((h a).absolute s I w).mul_left _
    refine ((hasSum_sum (s := Finset.univ) fun a _ => (hs a).hasSum).summable).of_nonneg_of_le
      (fun _ => abs_nonneg _) fun z => ?_
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp_rw [abs_mul]; rfl)
  · intro s _ P
    unfold driftTensorNorm
    refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
    let W := Real.exp (c * ⨆ a, ⨆ b, P.dist (I a) (I b))
    let S := (i : Fin n) → {z : Lattice // P.proj z = I i.succ}
    let U (z : S) : Fin (n + 1) → Lattice := Fin.cons (P.lift (I 0)) (fun i => (z i).val)
    have hs (a : Z) : Summable (fun z : S => T a (U z) w) := by
      apply Summable.of_norm
      simpa only [Real.norm_eq_abs] using (h a).absolute s I w
    have hFold : driftFoldTensor P (fun x v => ∑ a, k a * T a x v) I w =
        ∑ a, k a * driftFoldTensor P (T a) I w := by
      change (∑' z : S, ∑ a, k a * T a (U z) w) = _
      rw [Summable.tsum_finsetSum (fun a _ => (hs a).mul_left _)]
      simp_rw [tsum_mul_left]
      rfl
    have hb (a : Z) : W * |F a s I w - driftFoldTensor P (T a) I w| ≤
        H a * Real.exp (-c * s) := by
      apply (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (hH a) (Real.exp_pos _).le)).mp
      refine le_trans ?_ ((h a).bound s)
      unfold driftTensorNorm
      exact le_iSup_of_le I (le_iSup_of_le w (le_iSup_of_le hw le_rfl))
    change W * |(∑ a, k a * F a s I w) - driftFoldTensor P
      (fun x v => ∑ a, k a * T a x v) I w| ≤ _
    rw [hFold, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc
      _ ≤ W * ∑ a, |k a * (F a s I w - driftFoldTensor P (T a) I w)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
      _ = ∑ a, |k a| * (W * |F a s I w - driftFoldTensor P (T a) I w|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abs_mul]
        ring
      _ ≤ ∑ a, |k a| * (H a * Real.exp (-c * s)) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hb a) (abs_nonneg _)
      _ = _ := by simp_rw [← mul_assoc, ← Finset.sum_mul]

end SigmaModel.DriftMapFold
