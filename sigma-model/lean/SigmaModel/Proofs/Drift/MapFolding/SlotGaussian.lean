module

public import SigmaModel.Proofs.Drift.MapFolding.ActionSlots
public import SigmaModel.Proofs.Drift.MapFolding.MaskedMoment

/-!
# Gaussian substitution in the action vertices

L2262–L2263. Each used fine slot contributes one covariance or one
prediction edge. Each coarse slot contributes the projection to its site.
-/

public section

open Finset MeasureTheory

namespace SigmaModel.DriftMapFold

open Bg Bg.WickPairings

namespace ActionMonomial

variable {d : ℕ} {X Y : Type}

@[expose] noncomputable def meanSlot [Fintype Y] (A : ActionMonomial d X Y)
    (P : X → Y → ℝ) (i : Fin A.degree) : (Y → Amb d) →L[ℝ] ℝ :=
  let k := (A.site i).2
  Sum.elim (fun x => predictedCoord P x k)
    (fun y => (PiLp.proj 2 (fun _ : Fin d => ℝ) k).comp (ContinuousLinearMap.proj y))
    (A.site i).1

@[expose] def noiseSlots (A : ActionMonomial d X Y) : Finset (Fin A.degree) :=
  univ.filter fun i => (A.site i).1.isLeft

@[expose] def noiseCoord (A : ActionMonomial d X Y) (fallback : X × Fin d)
    (i : Fin A.degree) : X × Fin d :=
  Sum.elim (fun x => (x, (A.site i).2)) (fun _ => fallback) (A.site i).1

@[expose] noncomputable def gaussianField [Fintype Y] (P : X → Y → ℝ) (z : X × Fin d → ℝ)
    (v : Y → Amb d) (x : X) : Amb d :=
  (∑ y, P x y • v y) + WithLp.toLp 2 (fun a => z (x, a))

theorem eval_gaussianField [Fintype Y] (A : ActionMonomial d X Y)
    (P : X → Y → ℝ) (fallback : X × Fin d) (v : Y → Amb d) (z : X × Fin d → ℝ) :
    A.eval (gaussianField P z v) v =
      A.coefficient * ∏ i : Fin A.degree,
        ((if i ∈ A.noiseSlots then z (A.noiseCoord fallback i) else 0) + A.meanSlot P i v) := by
  apply congrArg (A.coefficient * ·)
  refine prod_congr rfl fun i _ => ?_
  cases hi : (A.site i).1 with
  | inl x =>
    simp only [hi, noiseSlots, mem_filter, mem_univ, true_and, Sum.isLeft_inl, ite_true,
      noiseCoord, meanSlot, Sum.elim_inl, predictedCoord_apply]
    change (∑ y, P x y • v y) (A.site i).2 + z (x, (A.site i).2) = _
    exact add_comm _ _
  | inr y =>
    simp only [hi, noiseSlots, mem_filter, mem_univ, true_and, Sum.isLeft_inr, Bool.false_eq_true,
      ite_false, meanSlot, Sum.elim_inr, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, zero_add]
    rfl

theorem meanSlot_single [Fintype Y] [DecidableEq Y] (A : ActionMonomial d X Y)
    (P : X → Y → ℝ) (i : Fin A.degree) (y : Y) (w : Amb d) :
    A.meanSlot P i (Pi.single y w) =
      Sum.elim (fun x => P x y) (fun z => if z = y then 1 else 0) (A.site i).1 *
        w (A.site i).2 := by
  cases hi : (A.site i).1 with
  | inl x => simpa only [meanSlot, hi, Sum.elim_inl] using
      predictedCoord_single P x (A.site i).2 y w
  | inr z =>
    simp only [meanSlot, hi, Sum.elim_inr, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply]
    by_cases h : z = y
    · subst z
      simp
    · simp [h]

open Classical in
theorem derivative_gaussian_mean [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A : ActionMonomial d X Y) (P : X → Y → ℝ) (fallback : X × Fin d)
    (S : Matrix (X × Fin d) (X × Fin d) ℝ) (hS : S.PosSemidef) {m : ℕ}
    (I : Fin m → Y) (w : Fin m → Amb d) :
    driftDerivative (fun v => ∫ z, A.eval (gaussianField P z v) v ∂gaussianCoords 0 S) I w =
      A.coefficient *
        ∑ U ∈ A.noiseSlots.powerset.filter (fun U => (univ \ U).card = m),
          sumWeights (blockWeight S (A.noiseCoord fallback)) U *
            driftDerivative (meanSlotProduct univ U (A.meanSlot P)) I w := by
  classical
  simp_rw [eval_gaussianField A P fallback, integral_const_mul]
  unfold driftDerivative
  have hcd : ContDiffAt ℝ m (fun v =>
      ∫ z, ∏ i : Fin A.degree, ((if i ∈ A.noiseSlots then z (A.noiseCoord fallback i) else 0) +
          A.meanSlot P i v) ∂gaussianCoords 0 S) 0 := by
    simp_rw [masked_moment S hS univ A.noiseSlots (subset_univ _) (A.noiseCoord fallback)]
    exact ContDiffAt.sum fun U _ => contDiffAt_const.mul
      (contDiffAt_prod fun i _ => (A.meanSlot P i).contDiff.contDiffAt)
  rw [show (fun v => A.coefficient * ∫ z, ∏ i : Fin A.degree,
        ((if i ∈ A.noiseSlots then z (A.noiseCoord fallback i) else 0) + A.meanSlot P i v)
        ∂gaussianCoords 0 S) = (fun v => A.coefficient • ∫ z, ∏ i : Fin A.degree,
        ((if i ∈ A.noiseSlots then z (A.noiseCoord fallback i) else 0) + A.meanSlot P i v)
        ∂gaussianCoords 0 S) from rfl,
    iteratedFDeriv_const_smul_apply' (a := A.coefficient) hcd, smul_apply, smul_eq_mul]
  rw [differentiated_masked_moment S hS univ A.noiseSlots (subset_univ _) (A.noiseCoord fallback)]

private noncomputable def gaussianPolynomial (A : ActionMonomial d X Y) [Fintype Y]
    (P : X → Y → ℝ) (fallback : X × Fin d) (v : Y → Amb d) :
    MvPolynomial (X × Fin d) ℝ :=
  MvPolynomial.C A.coefficient * ∏ j,
    ((if j ∈ A.noiseSlots then MvPolynomial.X (A.noiseCoord fallback j) else 0) +
      MvPolynomial.C (A.meanSlot P j v))

private theorem gaussianPolynomial_eval {A : ActionMonomial d X Y} [Fintype Y]
    (P : X → Y → ℝ) (fallback : X × Fin d) (v : Y → Amb d) (z : X × Fin d → ℝ) :
    (gaussianPolynomial A P fallback v).eval z = A.eval (gaussianField P z v) v := by
  rw [eval_gaussianField A P fallback]
  simp only [gaussianPolynomial, map_mul, map_prod, MvPolynomial.eval_C, map_add]
  refine congrArg (A.coefficient * ·) (prod_congr rfl fun i _ => ?_)
  by_cases h : i ∈ A.noiseSlots <;> simp [h]

theorem integrable_gaussian_eval {A : ActionMonomial d X Y} [Fintype Y]
    [Fintype X] [DecidableEq X] (P : X → Y → ℝ) (fallback : X × Fin d) (v : Y → Amb d)
    (S : Matrix (X × Fin d) (X × Fin d) ℝ) :
    Integrable (fun z => A.eval (gaussianField P z v) v) (gaussianCoords 0 S) := by
  simpa only [gaussianPolynomial_eval] using Bg.WickStep.integrableEval S
    (gaussianPolynomial A P fallback v)

theorem integrable_centered_gaussian_pair (A B : ActionMonomial d X Y)
    [Fintype Y] [Fintype X] [DecidableEq X]
    (P : X → Y → ℝ) (fallback : X × Fin d) (v : Y → Amb d)
    (S : Matrix (X × Fin d) (X × Fin d) ℝ) :
    let μ := gaussianCoords 0 S
    let p z := A.eval (gaussianField P z v) v
    let q z := B.eval (gaussianField P z v) v
    Integrable (fun z => (p z - ∫ x, p x ∂μ) * (q z - ∫ x, q x ∂μ)) μ := by
  intro μ p q
  let p₀ := gaussianPolynomial A P fallback v
  let q₀ := gaussianPolynomial B P fallback v
  let H := (p₀ - MvPolynomial.C (∫ x, p x ∂μ)) *
    (q₀ - MvPolynomial.C (∫ x, q x ∂μ))
  simpa only [H, MvPolynomial.eval_mul, map_sub, MvPolynomial.eval_C, p₀, q₀,
    gaussianPolynomial_eval, p, q] using Bg.WickStep.integrableEval S H

theorem gaussian_mean_slot_smooth (A : ActionMonomial d X Y)
    [Fintype Y] [Fintype X] [DecidableEq X]
    (P : X → Y → ℝ) (fallback : X × Fin d)
    (S : Matrix (X × Fin d) (X × Fin d) ℝ) (hS : S.PosSemidef) (m : ℕ) :
    ContDiff ℝ m (fun v =>
      ∫ z, A.eval (gaussianField P z v) v ∂gaussianCoords 0 S) := by
  classical
  simp_rw [eval_gaussianField A P fallback, integral_const_mul,
    masked_moment S hS univ A.noiseSlots (subset_univ _) (A.noiseCoord fallback)]
  refine contDiff_const.mul (ContDiff.sum fun U _ => contDiff_const.mul ?_)
  unfold meanSlotProduct
  exact contDiff_prod fun i _ => (A.meanSlot P i).contDiff

end ActionMonomial

end SigmaModel.DriftMapFold
