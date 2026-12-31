module

public import SigmaModel.Statements.Drift.FiniteParts
import SigmaModel.Proofs.Drift.PlaneMap.Norms
import SigmaModel.Proofs.Drift.Ward.Localization
import SigmaModel.Proofs.Lift.Chart.Fourier
import SigmaModel.Proofs.Obs.FreeStep.Symbol
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Folded time coefficients for DriftFiniteJointLaplace, L2190–2191 and L2217
-/

public section

namespace SigmaModel.DriftFiniteJoint

noncomputable section

open scoped Matrix

theorem scalar_fold_eval {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) (x y : X) :
    ((T.eval t).fold P).K x y =
      ∑ j : Fin 3, t ^ j.val * foldKernel P.lift P.proj (T.K j) x y := by
  change (∑' z : {z : Lattice // P.proj z = y},
    ∑ j : Fin 3, t ^ j.val * T.K j (P.lift x) z) = _
  rw [Summable.tsum_finsetSum]
  · simp only [foldKernel, tsum_mul_left]
  · intro j _
    obtain ⟨κ, hK, hs, _⟩ := hT.1 j
    have ha : Summable (fun z => |κ z|) := hs.of_nonneg_of_le
      (fun _ => abs_nonneg _) fun z =>
        le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
    have hrow : Summable (fun z => T.K j (P.lift x) z) := by
      simpa only [hK, convKer, Function.comp_def, Equiv.subRight_apply] using
        (Equiv.subRight (P.lift x)).summable_iff.mpr ha.of_abs
    exact (hrow.subtype _).mul_left _

theorem scalar_fold_symmetric {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) :
    (Matrix.of ((T.eval t).fold P).K).IsSymm := by
  apply Matrix.ext
  intro x y
  change ((T.eval t).fold P).K y x = ((T.eval t).fold P).K x y
  rw [scalar_fold_eval hh hT, scalar_fold_eval hh hT]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨κ, hK, _, _, hturn⟩ := hT.1 j
  rw [hK, LiftChartBounds.fold_conv_symmetric P (FreeStep.even_of_turn fun x => (hturn x).1)]

theorem quartic_fold_eval {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) (I : Fin 4 → X) (w : Fin 4 → Amb d) :
    ((T.eval t).fold P).F I w =
      driftFoldTensor P (T.F 0) I w + t * driftFoldTensor P (T.F 1) I w := by
  let Z := (i : Fin 3) → {x : Lattice // P.proj x = I i.succ}
  let J (z : Z) : Fin 4 → Lattice := Fin.cons (P.lift (I 0)) fun i => (z i).val
  change (∑' z : Z, ∑ j : Fin 2, t ^ j.val * T.F j (J z) w) = _
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one]
  have hs (j : Fin 2) : Summable (fun z : Z => T.F j (J z) w) := by
    let J' (z : Fin 3 → Lattice) : Fin 4 → Lattice := Fin.cons (P.lift (I 0)) z
    have hsum := DriftWard.summable_anchored hh (hT.2.1 j) w J' 0 (P.lift (I 0))
      Fin.succ (fun _ => rfl) (fun _ _ => rfl)
    apply hsum.of_abs.comp_injective (i := fun z : Z => fun i => (z i).val)
    intro z z' he
    funext i
    exact Subtype.ext (congrFun he i)
  rw [(hs 0).tsum_add ((hs 1).mul_left t), tsum_mul_left]
  rfl

theorem quartic_fold_multilinear {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) (I : Fin 4 → X) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, ((T.eval t).fold P).F I w = A w := by
  obtain ⟨A, hA⟩ := DriftPlaneMap.fold_tensor_multilinear P hh (hT.2.1 0) I
  obtain ⟨B, hB⟩ := DriftPlaneMap.fold_tensor_multilinear P hh (hT.2.1 1) I
  refine ⟨A + t • B, fun w => ?_⟩
  rw [quartic_fold_eval hh hT, hA, hB]
  rfl

theorem scalar_fold_smooth {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (x y : X) :
    ContDiffAt ℝ 2 (fun t => ((T.eval t).fold P).K x y) 0 := by
  simp_rw [scalar_fold_eval hh hT]
  exact ContDiffAt.sum fun j _ => (contDiffAt_id.pow _).mul contDiffAt_const

theorem quartic_fold_smooth {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (I : Fin 4 → X) (w : Fin 4 → Amb d) :
    ContDiffAt ℝ 2 (fun t => ((T.eval t).fold P).F I w) 0 := by
  simp_rw [quartic_fold_eval hh hT]
  fun_prop

theorem sextic_fold_multilinear {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) (I : Fin 6 → X) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 6 => Amb d) ℝ,
      ∀ w, ((T.eval t).fold P).G I w = A w :=
  DriftPlaneMap.fold_tensor_multilinear P hh hT.2.2 I

theorem sextic_fold_smooth {d : ℕ} (T : DriftSeries d Lattice) {X : Type}
    [AddCommGroup X] (P : Periods X) (I : Fin 6 → X) (w : Fin 6 → Amb d) :
    ContDiffAt ℝ 2 (fun t => ((T.eval t).fold P).G I w) 0 := by
  change ContDiffAt ℝ 2 (fun _ : ℝ => driftFoldTensor P T.G I w) 0
  exact contDiffAt_const

end

end SigmaModel.DriftFiniteJoint
