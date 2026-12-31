module

public import SigmaModel.Proofs.Drift.MapRegularity.TensorFoldInputs
public import SigmaModel.Proofs.Drift.MapRegularity.TensorSummability
public import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment

/-!
# Affine folded tensor inputs, L2341–2348

Absolute convergence justifies linearity of the fold at every list of
direction vectors. Entry norms at the smaller rate are uniform in the quotient.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapRegularity

theorem summable_fold_entry {d n : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {h : ℝ} {T : DriftTensor d Lattice (n + 1)} (hh : 0 < h) (hT : IsDriftTensor h T)
    (I : Fin (n + 1) → X) (w : Fin (n + 1) → Amb d) :
    Summable (fun z : (i : Fin n) → {x : Lattice // P.proj x = I i.succ} =>
      T (Fin.cons (P.lift (I 0)) fun i => (z i).val) w) := by
  let e (z : (i : Fin n) → {x : Lattice // P.proj x = I i.succ}) (i : Fin n) := (z i).val
  have he : Function.Injective e := by
    intro x y hxy
    funext i
    exact Subtype.ext (congrFun hxy i)
  have hs := summable_anchored (d := d) (m := n + 1) (n := n) hh hT w
    (Fin.cons (α := fun _ : Fin (n + 1) => Lattice) (P.lift (I 0))) 0
    (P.lift (I 0)) Fin.succ (fun _ => rfl) (fun _ _ => rfl)
  exact hs.of_abs.comp_injective he

theorem fold_tensor_mix {d n : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {h : ℝ} {T T' : DriftTensor d Lattice (n + 1)} (hh : 0 < h)
    (hT : IsDriftTensor h T) (hT' : IsDriftTensor h T') (u : ℝ)
    (I : Fin (n + 1) → X) (w : Fin (n + 1) → Amb d) :
    driftFoldTensor P (fun I w => (1-u) * T I w + u * T' I w) I w =
      (1-u) * driftFoldTensor P T I w + u * driftFoldTensor P T' I w := by
  unfold driftFoldTensor
  rw [Summable.tsum_add ((summable_fold_entry P hh hT I w).mul_left _)
    ((summable_fold_entry P hh hT' I w).mul_left _), tsum_mul_left, tsum_mul_left]

theorem fold_tensor_sub {d n : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {h : ℝ} {T T' : DriftTensor d Lattice (n + 1)} (hh : 0 < h)
    (hT : IsDriftTensor h T) (hT' : IsDriftTensor h T') :
    driftFoldTensor P (T - T') = driftFoldTensor P T - driftFoldTensor P T' := by
  funext I w
  exact (summable_fold_entry P hh hT I w).tsum_sub (summable_fold_entry P hh hT' I w)

theorem tensor_norm_sub_le {d m : ℕ} {X : Type} (dist : X → X → ℝ) (h : ℝ)
    (T T' : DriftTensor d X m) {B B' : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B')
    (hT : driftTensorNorm dist h T ≤ ENNReal.ofReal B)
    (hT' : driftTensorNorm dist h T' ≤ ENNReal.ofReal B') :
    driftTensorNorm dist h (T - T') ≤ ENNReal.ofReal (B + B') := by
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  let E := Real.exp (h * ⨆ i : Fin m, ⨆ j : Fin m, dist (I i) (I j))
  have he := Real.exp_nonneg (h * ⨆ i : Fin m, ⨆ j : Fin m, dist (I i) (I j))
  change E * |T I w - T' I w| ≤ B + B'
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) he).trans ?_
  rw [mul_add]
  exact add_le_add (weighted_entry_le hB hT I w hw) (weighted_entry_le hB' hT' I w hw)

theorem tensor_norm_neg {d m : ℕ} {X : Type} (dist : X → X → ℝ) (h : ℝ)
    (T T' : DriftTensor d X m) :
    driftTensorNorm dist h (T' - T) = driftTensorNorm dist h (T - T') := by
  unfold driftTensorNorm
  simp only [Pi.sub_apply, abs_sub_comm (T' _ _) (T _ _)]

theorem tensor_norm_rate_mono {d m : ℕ} {X : Type} (dist : X → X → ℝ)
    (hd : ∀ x y, 0 ≤ dist x y) [NeZero m] {h a : ℝ} (ha : a ≤ h)
    (T : DriftTensor d X m) : driftTensorNorm dist a T ≤ driftTensorNorm dist h T := by
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ?_
  refine (ENNReal.ofReal_le_ofReal ?_).trans (le_iSup_of_le I
    (le_iSup_of_le w (le_iSup_of_le hw le_rfl)))
  let E := ⨆ i : Fin m, ⨆ j : Fin m, dist (I i) (I j)
  have hE : 0 ≤ E := (hd (I 0) (I 0)).trans
    ((le_ciSup (Finite.bddAbove_range (fun j : Fin m => dist (I 0) (I j))) 0).trans
      (le_ciSup (Finite.bddAbove_range (fun i : Fin m => ⨆ j : Fin m, dist (I i) (I j))) 0))
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hE))
    (abs_nonneg _)

theorem tensor_mix_local {d m : ℕ} {h : ℝ} {T T' : DriftTensor d Lattice m}
    (hT : IsDriftTensor h T) (hT' : IsDriftTensor h T') (u : ℝ) :
    IsDriftTensor h (fun I w => (1-u)*T I w + u*T' I w) := by
  let dist := fun x y : Lattice => euclNorm (y-x)
  let B := (driftTensorNorm dist h T).toReal
  let B' := (driftTensorNorm dist h T').toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hB' : 0 ≤ B' := ENNReal.toReal_nonneg
  have hn : driftTensorNorm dist h T ≤ ENNReal.ofReal B := (ENNReal.ofReal_toReal hT.1.ne).ge
  have hn' : driftTensorNorm dist h T' ≤ ENNReal.ofReal B' := (ENNReal.ofReal_toReal hT'.1.ne).ge
  refine ⟨lt_of_le_of_lt (b := ENNReal.ofReal (|1-u| * B + |u| * B')) ?_
    ENNReal.ofReal_lt_top, ?_, ?_⟩
  · refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
    let E := Real.exp (h * ⨆ i : Fin m, ⨆ j : Fin m, dist (I i) (I j))
    have hE : 0 ≤ E := Real.exp_nonneg _
    have hb := weighted_entry_le hB hn I w hw
    have hb' := weighted_entry_le hB' hn' I w hw
    change E * |(1-u)*T I w+u*T' I w| ≤ |1-u| * B + |u| * B'
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hE).trans ?_
    rw [mul_add, abs_mul, abs_mul, mul_left_comm E, mul_left_comm E]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hb' (abs_nonneg _))
  · intro I
    obtain ⟨A,hA⟩ := hT.2.1 I
    obtain ⟨A',hA'⟩ := hT'.2.1 I
    refine ⟨(1-u) • A + u • A', fun w => ?_⟩
    dsimp only
    rw [hA,hA']
    rfl
  · intro z I w
    dsimp only
    rw [hT.2.2, hT'.2.2]

end SigmaModel.DriftMapRegularity
