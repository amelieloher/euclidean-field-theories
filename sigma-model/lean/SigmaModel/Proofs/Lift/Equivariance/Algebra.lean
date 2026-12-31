module

public import SigmaModel.Statements.Lift.One
public import SigmaModel.Proofs.Tools.Kernels.NormalEquations
public import SigmaModel.Proofs.Tools.Kernels.Folding

/-! Compensated prediction and conjugation algebra at L4003–L4014. -/

public section

open scoped Matrix
namespace SigmaModel.LiftOneProof

open Bg

/-- Compensation of an absolutely summable prediction row preserves its mass. -/
theorem truncated_row {g : StepGrid} {C : Lattice → Lattice → ℝ}
    (s : ℝ) (x : Lattice) (h : Summable fun y => ‖g.pred C x y‖) :
    Summable (fun y => ‖liftTruncatedPred g C s x y‖) ∧
      ∑' y, liftTruncatedPred g C s x y = 1 := by
  classical
  let k (y : Lattice) := if g.centreDist x y ≤ s ^ 6 then g.pred C x y else 0
  have hk : Summable fun y => ‖k y‖ := h.of_nonneg_of_le (fun _ => norm_nonneg _) (by
    intro y
    dsimp [k]
    split <;> simp)
  let c (y : Lattice) := if y = g.index x then 1 - ∑' z, k z else 0
  have hc : Summable fun y => ‖c y‖ := by
    apply summable_of_ne_finset_zero (s := {g.index x})
    intro y hy
    simp [c, Finset.mem_singleton.not.mp hy]
  change Summable (fun y => ‖k y + c y‖) ∧ (∑' y, (k y + c y)) = 1
  refine ⟨(hk.add hc).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _), ?_⟩
  rw [hk.of_norm.tsum_add hc.of_norm, tsum_eq_single (g.index x) (f := c)]
  · simp [c]
  · intro y hy
    simp [c, hy]

theorem folded_pred_row {G G' : Type} [AddCommGroup G] [AddCommGroup G'] [Fintype G']
    {g : StepGrid} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} {A : ℕ → ℝ}
    (hg : g.IsRegular A) (hc : g.IsCovariance κ C) (T : Periods G) (U : Periods G')
    (s : ℝ) (x : G) :
    ∑ j, foldKernel T.lift U.proj (liftTruncatedPred g C s) x j = 1 := by
  obtain ⟨r, c, hr, hc', h⟩ := Tools.pred_abs_of_covariance hg hc
  have hs : Summable fun y => ‖g.pred C (T.lift x) y‖ := by
    simpa only [zero_mul, Real.exp_zero, one_mul] using (h.1 (T.lift x)).1
  obtain ⟨hs', he⟩ := truncated_row s (T.lift x) hs
  have hh := Tools.fold_row_hasSum T.lift U.proj _ x hs'
  rw [he] at hh
  simpa only [tsum_fintype] using hh.tsum_eq

theorem plane_apply {X Y : Type*} [Fintype Y] {n : ℕ} (P : X → Y → ℝ)
    (a : LiftLabel Y n → ℝ) (x : LiftLabel X n) :
    (liftPlaneKernel P *ᵥ a) x = ∑ y, P x.1 y * a (y, x.2) := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [liftPlaneKernel, ite_mul]

theorem plane_constant {X Y : Type*} [Fintype Y] {n : ℕ} (P : X → Y → ℝ)
    (h : ∀ x, ∑ y, P x y = 1) (a : RotPlane n → ℝ) :
    liftPlaneKernel P *ᵥ (fun x => a x.2) = fun x => a x.2 := by
  funext x
  rw [plane_apply]
  change (∑ y, P x.1 y * a x.2) = a x.2
  rw [← Finset.sum_mul, h, one_mul]

noncomputable def conjCoeff {n : ℕ} (r : Amb n ≃ₗᵢ[ℝ] Amb n) (τ ρ : RotPlane n) : ℝ :=
  liftPlaneCoord τ (r.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((planeGenerator ρ).comp r.symm.toContinuousLinearEquiv.toContinuousLinearMap))

theorem conj_apply {X : Type*} {n : ℕ} (r : Amb n ≃ₗᵢ[ℝ] Amb n)
    (B : LiftLabel X n → ℝ) (x : X) (τ : RotPlane n) :
    liftConj r B (x, τ) = ∑ ρ, conjCoeff r τ ρ * B (x, ρ) := by
  let v := EuclideanSpace.single τ.val.1 (1 : ℝ)
  change (EuclideanSpace.proj τ.val.2) (r (liftGenerator B x (r.symm v))) = _
  simp only [liftGenerator, sum_apply, smul_apply,
    map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro ρ _
  unfold conjCoeff liftPlaneCoord spinMatrix
  simp [v, mul_comm]

theorem plane_rotate {X Y : Type*} [Fintype Y] {n : ℕ} (P : X → Y → ℝ)
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) (B : LiftLabel Y n → ℝ) :
    liftPlaneKernel P *ᵥ liftConj r B = liftConj r (liftPlaneKernel P *ᵥ B) := by
  funext ⟨x, τ⟩
  simp only [plane_apply, conj_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem conj_add {X : Type*} {n : ℕ} (r : Amb n ≃ₗᵢ[ℝ] Amb n)
    (B C : LiftLabel X n → ℝ) :
    liftConj r (B + C) = liftConj r B + liftConj r C := by
  funext ⟨x, τ⟩
  simp only [conj_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem conj_pull {X Y : Type*} {n : ℕ} (r : Amb n ≃ₗᵢ[ℝ] Amb n)
    (f : X → Y) (B : LiftLabel Y n → ℝ) :
    liftConj r (fun j => B (f j.1, j.2)) = fun j => liftConj r B (f j.1, j.2) := by
  funext ⟨x, τ⟩
  simp only [conj_apply]

end SigmaModel.LiftOneProof
