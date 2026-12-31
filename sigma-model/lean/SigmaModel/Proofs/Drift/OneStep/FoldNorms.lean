module

public import SigmaModel.Defs.Drift.Map
import SigmaModel.Proofs.Drift.MapRegularity.Localization
import SigmaModel.Proofs.Drift.Ward.Localization

/-!
# Norms of folded inputs for the one-step estimates

L2341 and L2410–L2418. Folding localized input tensors preserves their
entry bounds at a smaller rate with a constant independent of the period.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

/-- Folded tensor norms have a bound independent of the quotient. -/
theorem foldNorm_le {d n : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B) {T : DriftTensor d Lattice (n + 1)}
    (hT : driftTensorNorm (fun x y => euclNorm (y - x)) h T ≤ ENNReal.ofReal B) :
    let S := ∑' z : Lattice, Real.exp (-(h / (2 * (n + 1))) * euclNorm z)
    driftTensorNorm P.dist (h / 2) (driftFoldTensor P T) ≤ ENNReal.ofReal (B * S ^ n) := by
  dsimp only
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  let D := ⨆ (i : Fin (n + 1)) (j : Fin (n + 1)), P.dist (I i) (I j)
  let S := ∑' z : Lattice, Real.exp (-(h / (2 * (n + 1))) * euclNorm z)
  have he := (DriftMapRegularity.folded_tensor_bound P hh hB hT I w hw).2
  change Real.exp (h / 2 * D) * |driftFoldTensor P T I w| ≤ B * S ^ n
  calc
    _ ≤ Real.exp (h / 2 * D) * (B * S ^ n * Real.exp (-(h / 2) * D)) :=
      mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

/-- The period-independent cost of summing the (n) free lifts at half the input rate. -/
noncomputable def foldFactor (n : ℕ) (h : ℝ) : ℝ :=
  (∑' z : Lattice, Real.exp (-(h / (2 * (n + 1))) * euclNorm z)) ^ n

theorem foldFactor_nonneg (n : ℕ) (h : ℝ) : 0 ≤ foldFactor n h :=
  pow_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _) _

/-- The homogeneous entry-norm estimate in extended nonnegative reals. -/
theorem foldNorm_scaled {d n : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {h : ℝ} {N : ℝ≥0∞} (hh : 0 < h) (hN : N ≠ ∞) {T : DriftTensor d Lattice (n + 1)}
    (hT : driftTensorNorm (fun x y => euclNorm (y - x)) h T ≤ N) :
    driftTensorNorm P.dist (h / 2) (driftFoldTensor P T) ≤ ENNReal.ofReal (foldFactor n h) * N := by
  have hB := ENNReal.toReal_nonneg (a := N)
  have ht : driftTensorNorm (fun x y => euclNorm (y - x)) h T ≤ ENNReal.ofReal N.toReal :=
    hT.trans_eq (ENNReal.ofReal_toReal hN).symm
  have hs : driftTensorNorm P.dist (h / 2) (driftFoldTensor P T) ≤
      ENNReal.ofReal (N.toReal * foldFactor n h) := foldNorm_le P hh hB ht
  rwa [ENNReal.ofReal_mul hB, ENNReal.ofReal_toReal hN, mul_comm N] at hs

/-- The binary entry of a folded triple agrees with the one-lift tensor fold. -/
theorem fold_binary_entry {d : ℕ} {X : Type} [AddCommGroup X]
    (P : Periods X) (T : DriftTensors d Lattice) :
    (T.fold P).entry 2 = driftFoldTensor P (T.entry 2) := by
  funext I w
  simp only [DriftTensors.entry, DriftTensors.fold, driftFoldTensor, foldKernel, Fin.cons_zero]
  let e := Equiv.piUnique (fun i : Fin 1 => {z : Lattice // P.proj z = I i.succ})
  rw [← tsum_mul_right]
  exact (e.tsum_eq (fun z => T.K (P.lift (I 0)) z.val * inner ℝ (w 0) (w 1))).symm

private theorem summable_fold_entry {d n : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {h : ℝ} {T : DriftTensor d Lattice (n + 1)} (hh : 0 < h) (hT : IsDriftTensor h T)
    (I : Fin (n + 1) → X) (w : Fin (n + 1) → Amb d) :
    Summable (fun z : (i : Fin n) → {x : Lattice // P.proj x = I i.succ} =>
      T (Fin.cons (P.lift (I 0)) fun i => (z i).val) w) := by
  let e (z : (i : Fin n) → {x : Lattice // P.proj x = I i.succ}) (i : Fin n) := (z i).val
  have he : Function.Injective e := by
    intro x y hxy
    funext i
    exact Subtype.ext (congrFun hxy i)
  have hs := DriftWard.summable_anchored (d := d) (m := n + 1) (n := n) hh hT w
    (Fin.cons (α := fun _ : Fin (n + 1) => Lattice) (P.lift (I 0))) 0
    (P.lift (I 0)) Fin.succ (fun _ => rfl) (fun _ _ => rfl)
  exact hs.of_abs.comp_injective he

/-- Subtraction commutes with folding at a positive localization rate. -/
theorem foldTensor_sub {d n : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    {h : ℝ} {T T' : DriftTensor d Lattice (n + 1)} (hh : 0 < h)
    (hT : IsDriftTensor h T) (hT' : IsDriftTensor h T') :
    driftFoldTensor P (T - T') = driftFoldTensor P T - driftFoldTensor P T' := by
  funext I w
  unfold driftFoldTensor
  exact (summable_fold_entry P hh hT I w).tsum_sub (summable_fold_entry P hh hT' I w)

end SigmaModel.DriftMapOneStepBounds
