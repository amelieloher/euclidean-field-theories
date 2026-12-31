module

public import SigmaModel.Defs.Cost.Testing
public import SigmaModel.Proofs.FormCalc.Cost.PlaneNorm
public import SigmaModel.Proofs.Bg.Forms.FibreFields.Measurable
public import SigmaModel.Proofs.Tools.History.Forward
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Coordinate-plane copied fields and their ordinary L² estimates (L4880–L4913). -/

public section

open MeasureTheory

namespace SigmaModel.CostLabelOne

open FormCalc
open scoped Matrix ENNReal

variable {n R : ℕ}
local notation "Ω" => Config (Site R R) n
local notation "Field" => Ω → Idx (Site R R) n 1 → ℝ

/-- A field in a fixed coordinate plane. -/
noncomputable def planeField (τ : Bg.RotPlane n) (a : Site R R → Ω → ℝ) : Field :=
  fun η => rotArr (fun x => a x η) (fun _ => planeGen τ.1.1 τ.1.2) η

theorem planeField_apply (τ : Bg.RotPlane n) (a : Site R R → Ω → ℝ) (η : Ω)
    (I : Idx (Site R R) n 1) :
    planeField τ a η I = a (I 0).1 η * rotField (planeGen τ.1.1 τ.1.2) η (I 0).1 (I 0).2 :=
  by simp [planeField, rotArr, oneArr, rotField]

private theorem rotCoord_continuous (τ : Bg.RotPlane n) (x : Site R R) (j : Fin n) :
    Continuous (fun η : Ω => rotField (planeGen τ.1.1 τ.1.2) η x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (planeGen τ.1.1 τ.1.2)).continuous.comp
      (continuous_subtype_val.comp (continuous_apply x)))

theorem planeField_measurable (τ : Bg.RotPlane n) (a : Site R R → Ω → ℝ)
    (ha : ∀ x, Measurable (a x)) : Measurable (planeField τ a) := by
  apply Measurable.of_eval
  intro I
  simp only [planeField_apply]
  exact (ha _).mul (rotCoord_continuous τ _ _).measurable

theorem planeField_memLp [NeZero R] {μ : Measure Ω} (τ : Bg.RotPlane n) (a : Site R R → Ω → ℝ)
    (ha : ∀ x, MemLp (a x) 2 μ) :
    MemLp (fun η => arr (planeField τ a η)) 2 μ := by
  apply MemLp.of_eval_piLp
  intro I
  let f (η : Ω) := rotField (planeGen τ.1.1 τ.1.2) η (I 0).1 (I 0).2
  have hc : Continuous f := rotCoord_continuous τ _ _
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have h : MemLp (fun η => a (I 0).1 η * f η) 2 μ := by
    apply ((ha (I 0).1).mul_const M).of_le
      ((ha _).aestronglyMeasurable.mul hc.measurable.aestronglyMeasurable)
    exact .of_forall fun η => by
      change ‖a (I 0).1 η * f η‖ ≤ ‖a (I 0).1 η * M‖
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left ((hM η (Set.mem_univ η)).trans (le_abs_self M))
        (norm_nonneg _)
  simpa [arr, planeField_apply, f] using h

/-- Squared norm of a local restriction of an array in one coordinate plane. -/
theorem planeField_local_sq [NeZero R] (τ : Bg.RotPlane n) (a : Site R R → Ω → ℝ)
    (Q : Finset (Site R R)) (η : Ω) :
    ‖arr (fun I : Idx Q n 1 => planeField τ a η fun j =>
        ((I j).1.val, (I j).2))‖ ^ 2 ≤
      ((n : ℝ) - 1) * ∑ x : Site R R, (a x η) ^ 2 := by
  classical
  have hrot (x : Site R R) :
      ‖rotField (planeGen τ.1.1 τ.1.2) η x‖ ^ 2 ≤ (n : ℝ) - 1 := by
    rw [← Cost.sum_planeGen_norm_sq (η x)]
    exact Finset.single_le_sum (f := fun p : Fin n × Fin n =>
      ‖Matrix.toEuclideanLin (planeGen p.1 p.2) (η x : Amb n)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (show τ.val ∈ planes n by simp [planes, τ.2])
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [arr, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, inv_one]
  change (∑ I : Idx Q n 1, ‖(1 : ℝ) * planeField τ a η
    (fun j => ((I j).1.val, (I j).2))‖ ^ 2) ≤ _
  simp only [one_mul, planeField_apply]
  let e : Idx Q n 1 ≃ Q × Fin n := Equiv.funUnique _ _
  rw [Fintype.sum_equiv e _ (fun j => ‖a j.1.val η *
    rotField (planeGen τ.1.1 τ.1.2) η j.1.val j.2‖ ^ 2) (by
      intro I; simp [e, Equiv.funUnique, Equiv.piUnique])]
  rw [Fintype.sum_prod_type]
  simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ x : Q, ‖a x.val η‖ ^ 2 * ((n : ℝ) - 1) := by gcongr; exact hrot _
    _ = ((n : ℝ) - 1) * ∑ x : Q, (a x.val η) ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ ((sq_nonneg _).trans (hrot 0))
      change (∑ x ∈ Q.attach, a x.val η ^ 2) ≤ _
      rw [Finset.sum_attach Q (fun x => a x η ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- Copying a rotation array to microscopic descendants acts coordinate by coordinate. -/
theorem copy_mulVec {X : TorusChain} (g : ℕ → StepGrid) (k : ℕ)
    (F : LiftLabel (X.Grp (0 + k)) n → ℝ) (x : X.Grp 0) (τ : Bg.RotPlane n) :
    (X.liftCopy g 0 k *ᵥ F) (x, τ) = F (X.liftAncestor g 0 k x, τ) := by
  classical
  simp only [Matrix.mulVec, dotProduct, TorusChain.liftCopy, liftPlaneKernel, Matrix.of_apply]
  rw [Finset.sum_eq_single (X.liftAncestor g 0 k x, τ)]
  · simp
  · rintro ⟨y, σ⟩ _ hne
    by_cases hσ : τ = σ
    · subst σ
      have hy : X.liftAncestor g 0 k x ≠ y := fun h => hne (by rw [h])
      simp [hy]
    · simp [hσ]
  · simp

/-- The copied array expressed in the signed matrix plane convention. -/
theorem copy_action {t : ℕ → ℕ} [∀ j, NeZero (t j)] (g : ℕ → StepGrid)
    (k : ℕ) (f : LiftLabel ((rectChain t t).Grp (0 + k)) n → ℝ)
    (q : Config (Site (t 0) (t 0)) n) (I : Idx (Site (t 0) (t 0)) n 1) :
    costOneAction ((rectChain t t).liftCopy g 0 k) f q I =
      ∑ τ : Bg.RotPlane n, -(f ((rectChain t t).liftAncestor g 0 k (I 0).1, τ)) *
        rotField (planeGen τ.1.1 τ.1.2) q (I 0).1 (I 0).2 := by
  classical
  simp only [costOneAction, oneArr, liftGenerator, sum_apply]
  change (EuclideanSpace.proj (𝕜 := ℝ) (I 0).2) (∑ τ : Bg.RotPlane n,
    ((rectChain t t).liftCopy g 0 k *ᵥ f) ((I 0).1, τ) •
      Bg.planeGenerator τ (q (I 0).1)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [map_smul, smul_eq_mul, copy_mulVec]
  simp [rotField, Cost.planeGen_eq_neg]

end SigmaModel.CostLabelOne
