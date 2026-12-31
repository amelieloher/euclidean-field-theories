module

public import SigmaModel.Statements.Drift.FiniteParts2
import SigmaModel.Proofs.Drift.PlaneMap.Norms
import SigmaModel.Proofs.Drift.Ward.Localization
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Folded time coefficients for DriftFiniteCoarseLaplace and DriftFinitePinnedBounds, L2190–2191, L2458–2470
-/

public section

namespace SigmaModel.DriftFiniteCoarseAux

noncomputable section

open scoped Matrix

theorem scalar_fold_eval {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) (x y : X) :
    ((T.eval t).fold P).K x y =
      ∑ j : Fin 3, t ^ j.val * foldKernel P.lift P.proj (T.K j) x y := by
  have hterm (j : Fin 3) : Summable (fun z : {z : Lattice // P.proj z = y} =>
      t ^ j.val * T.K j (P.lift x) z) := by
    obtain ⟨k, hk, hsum, _⟩ := hT.1 j
    have hsum' : Summable (fun v => |k v|) :=
      hsum.of_nonneg_of_le (fun v => abs_nonneg (k v)) fun v =>
        le_mul_of_one_le_right (abs_nonneg (k v)) (Real.one_le_exp (by positivity))
    rw [hk]
    exact ((hsum'.of_abs.comp_injective
      (Equiv.subRight (P.lift x)).injective).subtype _).mul_left _
  simp only [DriftTensors.fold, DriftSeries.eval, foldKernel]
  rw [Summable.tsum_finsetSum (fun j _ => hterm j)]
  simp only [tsum_mul_left]


theorem quartic_fold_eval {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) (I : Fin 4 → X) (w : Fin 4 → Amb d) :
    ((T.eval t).fold P).F I w =
      driftFoldTensor P (T.F 0) I w + t * driftFoldTensor P (T.F 1) I w := by
  let fiber := (i : Fin 3) → {x : Lattice // P.proj x = I i.succ}
  let liftTuple (z : Fin 3 → Lattice) : Fin 4 → Lattice :=
    Fin.cons (P.lift (I 0)) z
  let forget (z : fiber) : Fin 3 → Lattice := fun i => (z i).val
  have hforget : Function.Injective forget := fun a b h => by
    funext i
    exact Subtype.ext (congrFun h i)
  have hs (j : Fin 2) : Summable fun z : fiber => t ^ j.val * T.F j (liftTuple (forget z)) w :=
    ((DriftWard.summable_anchored hh (hT.2.1 j) w liftTuple 0 (P.lift (I 0))
      Fin.succ (fun _ => rfl) (fun _ _ => rfl)).of_abs.comp_injective hforget).mul_left _
  change (∑' z : fiber, ∑ j : Fin 2, t ^ j.val * T.F j (liftTuple (forget z)) w) = _
  rw [Summable.tsum_finsetSum (fun j _ => hs j)]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
    tsum_mul_left, driftFoldTensor, liftTuple, forget]
  rfl


theorem quartic_fold_multilinear {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hh : 0 < h) (hT : IsDriftJetLocal h T) {X : Type} [AddCommGroup X]
    (P : Periods X) (t : ℝ) (I : Fin 4 → X) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Amb d) ℝ,
      ∀ w, ((T.eval t).fold P).F I w = A w := by
  have hmaps (j : Fin 2) := DriftPlaneMap.fold_tensor_multilinear P hh (hT.2.1 j) I
  choose A hA using hmaps
  refine ⟨A 0 + t • A 1, fun w => ?_⟩
  simp only [quartic_fold_eval hh hT, hA, add_apply,
    smul_apply, smul_eq_mul]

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

end SigmaModel.DriftFiniteCoarseAux
