module

public import SigmaModel.Proofs.Drift.OneStep.BlockDiagonal
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Matrix.Normed

/-!
# The first-time quartic diagonal

L2400–L2402. The two quartic paths may have common moving scalar
precision. The derivative of their difference is the prediction
of the first-time input quartic, evaluated at time zero.
-/

public section

open Filter
open scoped Matrix Topology Matrix.Norms.Operator

namespace SigmaModel.DriftMapOneStepBounds

theorem tensorPrediction_smul {d m : ℕ} {X Y : Type} [Fintype X]
    (P : X → Y → ℝ) (T : DriftTensor d X m) (a : ℝ) :
    driftTensorPrediction P (a • T) = a • driftTensorPrediction P T := by
  funext I w
  simp only [driftTensorPrediction, Pi.smul_apply, smul_eq_mul]
  rw [← tsum_mul_left]
  exact tsum_congr fun _ => by ring

theorem continuous_prediction_at {d m : ℕ} {X Y : Type} [Fintype X]
    (P : ℝ → X → Y → ℝ) (T : DriftTensor d X m)
    (hP : ∀ x y, ContinuousAt (fun t => P t x y) 0) (I : Fin m → Y) (w : Fin m → Amb d) :
    ContinuousAt (fun t => driftTensorPrediction (P t) T I w) 0 := by
  classical
  have hprod (J : Fin m → X) (S : Finset (Fin m)) :
      ContinuousAt (fun t => ∏ i ∈ S, P t (J i) (I i)) 0 := by
    induction S using Finset.induction_on with
    | empty => simpa using (continuousAt_const (y := (1 : ℝ)))
    | insert i S hi ih =>
      simp only [Finset.prod_insert hi]
      change ContinuousAt ((fun t => P t (J i) (I i)) * fun t => ∏ k ∈ S, P t (J k) (I k)) 0
      exact (hP (J i) (I i)).mul ih
  simp only [driftTensorPrediction, tsum_fintype]
  generalize (Finset.univ : Finset (Fin m → X)) = S
  induction S using Finset.induction_on with
  | empty => simpa using (continuousAt_const (y := (0 : ℝ)))
  | insert J S hJ ih =>
    simp only [Finset.sum_insert hJ]
    change ContinuousAt (((fun t => ∏ i, P t (J i) (I i)) * fun _ => T J w) +
      fun t => ∑ J ∈ S, (∏ i, P t (J i) (I i)) * T J w) 0
    exact ((hprod J Finset.univ).mul continuousAt_const).add ih

private theorem deriv_time_mul_continuous {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasDerivAt (fun t : ℝ => t * f t) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := {0}ᶜ)] with t ht
  have ht' : t ≠ 0 := ht
  simp [slope_def_field, ht']

theorem time_quartic_diagonal {d : ℕ} {J X Y : Type}
    [Fintype J] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (weight : J → ℝ) (hw : ∑ j, weight j = 1) (site : Y → J → X)
    (A B : ℝ → DriftTensors d X) (D : DriftTensor d X 4)
    (hSym : ∀ I w (p : Equiv.Perm (Fin 4)), D (I ∘ p) (w ∘ p) = D I w)
    (hInput : ∀ᶠ t in 𝓝 0,
      (A t).K = (B t).K ∧ (A t).F - (B t).F = t • D ∧
      (∀ I, ∃ M : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (A t).F I w = M w) ∧
      (∀ I, ∃ M : (Amb d) [×4]→L[ℝ] ℝ, ∀ w, (B t).F I w = M w) ∧
      (∀ I, ∃ M : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (A t).G I w = M w) ∧
      ∀ I, ∃ M : (Amb d) [×6]→L[ℝ] ℝ, ∀ w, (B t).G I w = M w)
    (Q : Matrix Y X ℝ) (hQ : Q = (fun y x => ∑ j, if site y j = x then weight j else 0))
    (hP : ∀ x y, ContinuousAt (fun t =>
      ((Matrix.of (A t).K + Qᵀ * Q)⁻¹ * Qᵀ : Matrix X Y ℝ) x y) 0)
    (I : Fin 4 → Y) (w : Fin 4 → Amb d)
    (hA : DifferentiableAt ℝ (fun t => (driftFiniteCorrections Q (A t) 4).1 I w) 0)
    (hB : DifferentiableAt ℝ (fun t => (driftFiniteCorrections Q (B t) 4).1 I w) 0) :
    deriv (fun t => (driftFiniteCorrections Q (A t) 4).1 I w) 0 -
      deriv (fun t => (driftFiniteCorrections Q (B t) 4).1 I w) 0 =
      driftTensorPrediction ((Matrix.of (A 0).K + Qᵀ * Q)⁻¹ * Qᵀ) D I w := by
  let P (t : ℝ) : Matrix X Y ℝ := (Matrix.of (A t).K + Qᵀ * Q)⁻¹ * Qᵀ
  have he : (fun t => (driftFiniteCorrections Q (A t) 4).1 I w -
      (driftFiniteCorrections Q (B t) 4).1 I w) =ᶠ[𝓝 0]
      fun t => t * driftTensorPrediction (P t) D I w := by
    filter_upwards [hInput] with t ⟨hK, hD, hF, hF', hG, hG'⟩
    have h := block_quartic_sub weight hw site (A t) (B t) hK hF hF' hG hG' (by
      intro I w p
      rw [hD]
      exact congrArg (t * ·) (hSym I w p))
    rw [← hQ, hD] at h
    change _ = driftTensorPrediction (P t) (t • D) at h
    have h' := tensorPrediction_smul (fun x y => P t x y) D t
    exact congrFun (congrFun (h.trans h') I) w
  rw [← deriv_sub hA hB]
  change deriv (fun t => (driftFiniteCorrections Q (A t) 4).1 I w -
    (driftFiniteCorrections Q (B t) 4).1 I w) 0 = _
  rw [he.deriv_eq]
  exact (deriv_time_mul_continuous (continuous_prediction_at P D hP I w)).deriv

end SigmaModel.DriftMapOneStepBounds
