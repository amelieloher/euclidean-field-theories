module

public import SigmaModel.Statements.Point.Return
public import SigmaModel.Proofs.Bg.Sphere.Calculus.SphereCalculus
public import SigmaModel.Proofs.Lift.SourceExpansion.StepChart

/-! # Horizontal rotation coefficients (L7541, L7594). -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.PointReturn

open Bg

variable {X : TorusChain} {n J i : ℕ}

noncomputable def rotation (hi : i ≤ J) (U : X.LocHistory J n → X.Grp i → Amb n)
    (h : X.LocHistory J n) (a : LiftLabel (X.Grp i) n) : ℝ :=
  inner ℝ (planeGenerator a.2 (h ⟨i, by omega⟩ a.1)) (U h a.1)

theorem rotation_bound (hi : i ≤ J) (U : X.LocHistory J n → X.Grp i → Amb n)
    (h : X.LocHistory J n) (a : LiftLabel (X.Grp i) n) :
    ‖rotation hi U h a‖ ≤ ‖U h a.1‖ := by
  unfold rotation
  refine (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  exact ((planeGenerator a.2).le_opNorm _).trans (by
    rw [norm_eq_of_mem_sphere, mul_one]; exact LiftSource.plane_norm_le _)

theorem rotation_future (hi : i ≤ J) (U : X.LocHistory J n → X.Grp i → Amb n)
    (hU : X.IsLocFuture i U) : X.IsLocFuture i (rotation hi U) := by
  refine ⟨Measurable.of_eval fun a => ?_, ?_⟩
  · have hm : Continuous (fun h : X.LocHistory J n =>
        planeGenerator a.2 (h ⟨i, by omega⟩ a.1)) :=
      (planeGenerator a.2).continuous.comp (continuous_subtype_val.comp
        ((continuous_apply a.1).comp (continuous_apply (⟨i, by omega⟩ : Fin (J+1)))))
    exact continuous_inner.measurable.comp
      (hm.measurable.prodMk ((measurable_pi_apply a.1).comp hU.1))
  · intro h h' hh
    funext a
    unfold rotation
    rw [hU.2 hh, hh ⟨i, by omega⟩ (by simp)]

theorem rotation_generator (hi : i ≤ J) (U : X.LocHistory J n → X.Grp i → Amb n)
    (h : X.LocHistory J n) (x : X.Grp i)
    (ht : inner ℝ (h ⟨i, by omega⟩ x : Amb n) (U h x) = 0) :
    liftGenerator (rotation hi U h) x (h ⟨i, by omega⟩ x) = U h x := by
  unfold liftGenerator
  simp only [sum_apply, smul_apply, rotation]
  rw [(SphereCalculus.proof.{0} n (h ⟨i, by omega⟩ x)).1, spinProj, ht, zero_smul,
    sub_zero]

theorem rotation_divergence (hi : i ≤ J) (U : X.LocHistory J n → X.Grp i → Amb n)
    (h : X.LocHistory J n) (ν : Measure (Config (X.Grp i) n))
    (f : Config (X.Grp i) n → ℝ)
    (hw : SpinWeakDivergence ν (fun q => U (Function.update h ⟨i, by omega⟩ q)) f) :
    SpinWeakDivergence ν
      (fun q x => liftGenerator (rotation hi U (Function.update h ⟨i, by omega⟩ q)) x
        (q x)) f := by
  have he : (fun (q : Config (X.Grp i) n) x =>
      liftGenerator (rotation hi U (Function.update h ⟨i, by omega⟩ q)) x
      (q x)) = fun q => U (Function.update h ⟨i, by omega⟩ q) := by
    funext q x
    have h := rotation_generator hi U (Function.update h ⟨i, by omega⟩ q) x
    simpa using h (by simpa using hw.2.2.1 q x)
  rw [he]
  exact hw

theorem rotation_moments (hi : i ≤ J) (U : X.LocHistory J n → X.Grp i → Amb n)
    (hU : X.IsLocFuture i U) (u : X.Grp i → ℝ)
    (hu : ∀ h x, ‖U h x‖ ≤ u x) (μ : Measure (X.LocHistory J n)) [IsProbabilityMeasure μ]
    (p : ℝ) :
    (∀ a, MemLp (fun h => rotation hi U h a) (ENNReal.ofReal p) μ) ∧
      Bg.MixedNorm.squareNorm μ p (fun a h => rotation hi U h a) ≤
        (Fintype.card (RotPlane n) : ℝ).sqrt * (∑ y, (u y)^2).sqrt := by
  have hbound (a : LiftLabel (X.Grp i) n) (h : X.LocHistory J n) :
      ‖rotation hi U h a‖ ≤ u a.1 := (rotation_bound hi U h a).trans (hu h a.1)
  have hmem (a : LiftLabel (X.Grp i) n) :
      MemLp (fun h => rotation hi U h a) (ENNReal.ofReal p) μ :=
    MemLp.of_bound ((measurable_pi_apply a).comp (rotation_future hi U hU).1).aestronglyMeasurable
      (u a.1) (.of_forall (hbound a))
  refine ⟨hmem, ?_⟩
  unfold Bg.MixedNorm.squareNorm
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ a : LiftLabel (X.Grp i) n, (u a.1)^2 := by
      apply Finset.sum_le_sum
      intro a _
      apply pow_le_pow_left₀ lpNorm_nonneg
      have hle := eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p)
        (hmem a).aestronglyMeasurable (.of_forall (hbound a))
      simp only [measure_univ, ENNReal.one_rpow, one_mul] at hle
      rw [← toReal_eLpNorm]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
        (ENNReal.toReal_ofReal (le_trans (norm_nonneg _) (hbound a
          (Classical.choice (nonempty_of_isProbabilityMeasure μ))))).le
    _ = _ := by rw [Fintype.sum_prod_type]; simp [mul_comm, Finset.mul_sum]

end SigmaModel.PointReturn
