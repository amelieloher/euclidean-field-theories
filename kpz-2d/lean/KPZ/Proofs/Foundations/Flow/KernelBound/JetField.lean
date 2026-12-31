module

public import KPZ.Proofs.Foundations.Flow.KernelBound.Partial
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Measurable jet fields and the norms of their derivatives

The coordinate jet is jointly measurable and satisfies the increment identity
on a smooth section. On such a section, a finite sum of coordinate
evaluations bounds each multilinear operator norm.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal Interval

namespace KPZ.Foundations.KernelProof

variable {N : ℕ} {B : Type*}

/-- The field of iterated coordinate derivatives computed by difference quotients. -/
@[expose] def jetField (F : (Fin N → ℝ) × B → ℝ) : List (Fin N) → (Fin N → ℝ) × B → ℝ
  | [] => F
  | i :: α => measurableCoordinateDeriv i (jetField F α)

/-- Iterating the measurable derivative construction preserves joint measurability. -/
theorem measurable_jetField [MeasurableSpace B] {F : (Fin N → ℝ) × B → ℝ}
    (hF : Measurable F) (α : List (Fin N)) : Measurable (jetField F α) := by
  induction α with
  | nil => exact hF
  | cons i α ih => exact measurable_measurableCoordinateDeriv i ih

/-- On each smooth section the measurable jet is the ordinary coordinate derivative. -/
theorem jetField_eq (F : (Fin N → ℝ) × B → ℝ) (b : B)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun z => F (z, b))) (α : List (Fin N)) (z : Fin N → ℝ) :
    jetField F α (z, b) = coordinateDeriv α (fun x => F (x, b)) z := by
  induction α generalizing z with
  | nil => rw [jetField, coordinateDeriv]
  | cons i α ih =>
    have he : (fun x => jetField F α (x, b)) = coordinateDeriv α (fun x => F (x, b)) :=
      funext ih
    have hd : DifferentiableAt ℝ (fun x => jetField F α (x, b)) z :=
      he ▸ (contDiff_coordinateDeriv α hF).differentiable (by simp) |>.differentiableAt
    rw [jetField, measurableCoordinateDeriv_eq i b z hd, he]
    rw [coordinateDeriv]

/-- The directional increment identity on each smooth section. -/
theorem jetField_increment (F : (Fin N → ℝ) × B → ℝ) (b : B)
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun z => F (z, b))) (α : List (Fin N))
    (i : Fin N) (z : Fin N → ℝ) (r : ℝ) :
    jetField F α (z + r • Pi.single i 1, b) - jetField F α (z, b) =
      ∫ θ in 0..r, jetField F (i :: α) (z + θ • Pi.single i 1, b) := by
  let e : Fin N → ℝ := Pi.single i 1
  let g := coordinateDeriv α (fun x => F (x, b))
  have hg := contDiff_coordinateDeriv α hF
  have hc : Continuous (fun t : ℝ => coordinateDeriv (i :: α) (fun x => F (x, b)) (z + t • e)) :=
    (contDiff_coordinateDeriv (i :: α) hF).continuous.comp (continuous_const.add
      (continuous_id.smul continuous_const))
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => g (z + t • e))
      (coordinateDeriv (i :: α) (fun x => F (x, b)) (z + t • e)) t := by
    have ha : HasDerivAt (fun t : ℝ => z + t • e) e t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add z
    rw [coordinateDeriv]
    exact (hg.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t ha
  simp_rw [jetField_eq F b hF]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  simp only [zero_smul, add_zero, g, e]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm of a multilinear map on coordinate spaces is bounded by the sum of
the norms of its evaluations on coordinate vectors. -/
theorem opNorm_le_sum_coordinate {k : ℕ}
    (G : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin N → ℝ) E) :
    ‖G‖ ≤ ∑ u : Fin k → Fin N, ‖G (fun i => Pi.single (u i) 1)‖ := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun x => ?_
  have hsum (i : Fin k) : (∑ j : Fin N, x i j • Pi.single j (1 : ℝ)) = x i := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_eq_single j]
    · simp
    · intro a ha
      rw [Pi.single_eq_of_ne ha.symm, mul_zero]
  have hx : G x = ∑ u : Fin k → Fin N, G (fun i => x i (u i) • Pi.single (u i) 1) := by
    calc
      _ = G (fun i => ∑ j : Fin N, x i j • Pi.single j (1 : ℝ)) :=
        congrArg G (funext fun i => (hsum i).symm)
      _ = _ := G.map_sum (fun i j => x i j • Pi.single j 1)
  rw [hx]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  rw [G.map_smul_univ, norm_smul, mul_comm, norm_prod]
  gcongr with i
  exact norm_le_pi_norm (x i) (u i)

end KPZ.Foundations.KernelProof
