module

public import SigmaModel.Proofs.Drift.OneStep.FinitePath
import SigmaModel.Proofs.Drift.MapContraction.Norms

/-!
# Folding the complete time path

L2296–L2302 and L2375–L2408. The localized coefficients permit
termwise folding of the time polynomial.

The polynomial fold argument is adapted from sigma-model,
`SigmaModel/Proofs/Drift/MapContraction/Initial.lean`.

-/

public section

namespace SigmaModel.DriftMapOneStepBounds

open DriftMapContraction

private theorem scalar_fold_summable {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) (j : Fin 3) (x : Lattice) :
    Summable (fun y => T.K j x y) := by
  obtain ⟨κ, hK, hs, _⟩ := hT.1 j
  have ha : Summable (fun z => |κ z|) := hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun z =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
  simpa only [hK, convKer, Function.comp_def, Equiv.subRight_apply] using
    (Equiv.subRight x).summable_iff.mpr ha.of_abs

theorem fold_eval_K {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X] (P : Periods X) (t : ℝ)
    (x y : X) :
    ((T.eval t).fold P).K x y =
      ∑ j : Fin 3, t ^ j.val * foldKernel P.lift P.proj (T.K j) x y := by
  change (∑' z : {z : Lattice // P.proj z = y}, ∑ j : Fin 3,
    t ^ j.val * T.K j (P.lift x) z) = _
  rw [Summable.tsum_finsetSum]
  · simp only [foldKernel, tsum_mul_left]
  · intro j _
    exact (((scalar_fold_summable hh hT j (P.lift x)).subtype
      {z | P.proj z = y}).mul_left _)

theorem fold_eval_F {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X] (P : Periods X) (t : ℝ)
    (I : Fin 4 → X) (w : Fin 4 → Amb d) :
    ((T.eval t).fold P).F I w =
      ∑ j : Fin 2, t ^ j.val * driftFoldTensor P (T.F j) I w := by
  let f (j : Fin 2) (z : Fin 3 → Lattice) := T.F j (Fin.cons (P.lift (I 0)) z) w
  let e : (∀ i : Fin 3, {z : Lattice // P.proj z = I i.succ}) ≃
      {z : Fin 3 → Lattice // ∀ i, P.proj (z i) = I i.succ} :=
    { toFun := fun z => ⟨fun i => (z i).val, fun i => (z i).property⟩
      invFun := fun z i => ⟨z.val i, z.property i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (∑' z : ∀ i : Fin 3, {z : Lattice // P.proj z = I i.succ},
    ∑ j : Fin 2, t ^ j.val * f j (e z).val) = _
  rw [Summable.tsum_finsetSum]
  · simp only [driftFoldTensor, tsum_mul_left]
    rfl
  · intro j _
    have hj : Summable (f j) := (summable_tensor_anchor hh (hT.2.1 j) (P.lift (I 0)) w).of_abs
    exact ((e.summable_iff.mpr (hj.subtype {z | ∀ i, P.proj (z i) = I i.succ})).mul_left _)

theorem folded_eval_polynomial {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) :
    (T.eval t).fold P =
      finiteJetEval (fun j => foldKernel P.lift P.proj (T.K j))
        (fun j => driftFoldTensor P (T.F j)) (driftFoldTensor P T.G) t := by
  cases he : (T.eval t).fold P
  congr 1
  · funext x y
    have hK := fold_eval_K hh hT P t x y
    rw [he] at hK
    simpa [finiteJetEval, Fin.sum_univ_three] using hK
  · funext I w
    have hF := fold_eval_F hh hT P t I w
    rw [he] at hF
    simpa [finiteJetEval, Fin.sum_univ_two] using hF
  · exact congrArg DriftTensors.G he.symm

end SigmaModel.DriftMapOneStepBounds
