module

public import SigmaModel.Statements.Pin.Auxiliary
public import SigmaModel.Proofs.Lift.SourceExpansion.StepKernels

/-! Doubled-place geometry and the fixed-side prediction bound for
`PinRotationSourceAffine` (L4495–L4502). -/

public section

namespace SigmaModel.PinRotationSource

open LiftSource

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

theorem compatible {φ : ℝ → ℝ} (hg : D.grid = ordinaryGrid φ L) :
    ((liftAux L D.strength).per 0).IsCoarse D.grid ((liftAux L D.strength).per 1) := by
  rw [hg]
  exact LiftFlat.auxiliary_compatible φ L _

/-- A single-source diameter is bounded by the sum of the distances to its centre. -/
theorem single_diameter_le {φ : ℝ → ℝ} (hg : D.grid = ordinaryGrid φ L)
    (a : LiftLabel (Coarse D) n) (x y : Fine D) :
    D.pinDiameter (.inl a) x y ≤
      stepDist D (Sum.inl x) (Sum.inr a.1) + stepDist D (Sum.inl y) (Sum.inr a.1) := by
  have hc := compatible D hg
  have ht := sourceDist_triangle (liftAux L D.strength) D.grid 0
    (Sum.inl x) (Sum.inr a.1) (Sum.inl y)
  rw [sourceDist_symm _ _ _ (Sum.inr a.1) (Sum.inl y), sourceDist_fine,
    sourceDist_mixed _ _ _ hc, sourceDist_mixed _ _ _ hc] at ht
  let X := liftAux L D.strength
  change max ((X.per 0).dist x y)
    (max (X.liftParentDist D.grid 0 x a.1) (X.liftParentDist D.grid 0 y a.1)) ≤
      sourceDist X D.grid 0 (Sum.inl x) (Sum.inr a.1) +
      sourceDist X D.grid 0 (Sum.inl y) (Sum.inr a.1)
  rw [sourceDist_mixed _ _ _ hc, sourceDist_mixed _ _ _ hc]
  exact max_le ht (max_le (le_add_of_nonneg_right (Tools.parentDist_nonneg _ _ _ _ _))
    (le_add_of_nonneg_left (Tools.parentDist_nonneg _ _ _ _ _)))

/-- For two sources a tree rooted at the second centre bounds the diameter. -/
theorem pair_diameter_le {φ : ℝ → ℝ} {A : ℕ → ℝ}
    (hg : D.grid = ordinaryGrid φ L) (hr : D.grid.IsRegular A)
    (a b : LiftLabel (Coarse D) n) (x y : Fine D) :
    D.pinDiameter (.inr (a,b)) x y ≤
      stepDist D (Sum.inl x) (Sum.inr b.1) +
      stepDist D (Sum.inl y) (Sum.inr b.1) +
      stepDist D (Sum.inr a.1) (Sum.inr b.1) := by
  let X := liftAux L D.strength
  have hc := compatible D hg
  have ht := sourceDist_triangle X D.grid 0 (Sum.inl x) (Sum.inr b.1) (Sum.inl y)
  have hx := sourceDist_triangle X D.grid 0 (Sum.inl x) (Sum.inr b.1) (Sum.inr a.1)
  have hy := sourceDist_triangle X D.grid 0 (Sum.inl y) (Sum.inr b.1) (Sum.inr a.1)
  rw [sourceDist_symm X D.grid 0 (Sum.inr b.1)] at ht hx hy
  have hab := sourceDist_nonneg X D.grid 0 (Sum.inr a.1) (Sum.inr b.1)
  have hxb := sourceDist_nonneg X D.grid 0 (Sum.inl x) (Sum.inr b.1)
  have hyb := sourceDist_nonneg X D.grid 0 (Sum.inl y) (Sum.inr b.1)
  have hside : D.grid.side = L := by rw [hg]; rfl
  change max (max ((X.per 0).dist x y)
    (max (max (X.liftParentDist D.grid 0 x a.1) (X.liftParentDist D.grid 0 y a.1))
      (max (X.liftParentDist D.grid 0 x b.1) (X.liftParentDist D.grid 0 y b.1))))
      (L * (X.per 1).dist a.1 b.1) ≤
      sourceDist X D.grid 0 (Sum.inl x) (Sum.inr b.1) +
      sourceDist X D.grid 0 (Sum.inl y) (Sum.inr b.1) +
      sourceDist X D.grid 0 (Sum.inr a.1) (Sum.inr b.1)
  have hcoarse := sourceDist_coarse X D.grid 0 hr.lawful hc a.1 b.1
  rw [hside] at hcoarse
  rw [← sourceDist_fine X D.grid 0, ← sourceDist_mixed X D.grid 0 hc,
    ← sourceDist_mixed X D.grid 0 hc, ← sourceDist_mixed X D.grid 0 hc,
    ← sourceDist_mixed X D.grid 0 hc, ← hcoarse]
  exact max_le (max_le (by linarith) (max_le (max_le (by linarith) (by linarith))
    (max_le (by linarith) (by linarith)))) (by linarith)

/-- The compensated prediction retains exponential decay for every fixed side. -/
theorem prediction_bound (A : ℕ → ℝ) (F : FormClass) (L : ℕ) [NeZero L] :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
      ∀ {n : ℕ} (D : LiftStepData n L) (φ : ℝ → ℝ),
        D.grid = ordinaryGrid φ L → D.grid.IsRegular A → IsForm F D.form →
        D.grid.IsCovariance D.form D.covariance →
        ∀ (x : LiftLabel (Fine D) n) (α : LiftLabel (Coarse D) n) q V,
          |D.chartPrediction q V x α| ≤
            B * Real.exp (-a * stepDist D (Sum.inl x.1) (Sum.inr α.1)) := by
  obtain ⟨a, B, ha, hB, hp⟩ := fixed_side_prediction A F L
  refine ⟨a, (1 + Real.exp (a * L)) * B, ha, by positivity, ?_⟩
  intro n D φ hg hr hf hv x α q V
  have hside : D.grid.side = L := by rw [hg]; rfl
  have h := hp hr hside hf hv
  have hc := compatible D hg
  have hw := (folded_compensated_prediction (hg ▸ hr) hf (hg ▸ hv) ha.le (hg ▸ h)
    (liftAux L D.strength) 0 (hg ▸ hc) (Real.log D.strength)).1
  have hh : KernelLe ((liftAux L D.strength).liftParentDist D.grid 0) a
      (cutPrediction D) ((1 + Real.exp (a * L)) * B)
        ((L : ℝ)^2 * ((1 + Real.exp (a * L)) * B)) := by
    rw [cutPrediction, hg]
    exact hw
  have hsum := (hh.1 x.1).2
  rw [tsum_fintype] at hsum
  have hentry := (Finset.single_le_sum
    (f := fun Y => Real.exp (a * ((liftAux L D.strength).liftParentDist D.grid 0 x.1 Y)) *
      ‖cutPrediction D x.1 Y‖) (fun _ _ => by positivity) (Finset.mem_univ α.1)).trans hsum
  rw [← sourceDist_mixed _ _ _ hc] at hentry
  have he := mul_le_mul_of_nonneg_right hentry
    (Real.exp_nonneg (-a * stepDist D (Sum.inl x.1) (Sum.inr α.1)))
  rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add] at he
  simp only [show a * stepDist D (Sum.inl x.1) (Sum.inr α.1) +
    -a * stepDist D (Sum.inl x.1) (Sum.inr α.1) = 0 by ring, Real.exp_zero,
    mul_one, Real.norm_eq_abs] at he
  classical
  change |(liftPlaneKernel (cutPrediction D)) x α| ≤ _
  unfold liftPlaneKernel
  simp only [Matrix.of_apply]
  split
  · exact he
  · simp only [abs_zero]
    positivity

end SigmaModel.PinRotationSource
