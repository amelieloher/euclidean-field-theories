module

public import SigmaModel.Statements.Lift.Product
public import SigmaModel.Proofs.Lift.CopyMatrices.Fields
public import SigmaModel.Proofs.Tools.History.SmoothKernel
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Future dependence and finite moments of the backward field of L4252 and L4269. -/

public section

open MeasureTheory
open scoped Matrix ENNReal

namespace SigmaModel.LiftLag

noncomputable section

variable {n L J : ℕ} [NeZero L] {X : TorusChain}
  (D : ℕ → LiftStepData n L) {k : ℕ} (a : LiftLabel (X.Grp k) n → ℝ)

/-- Read the product field at its natural level. -/
@[expose] def field (i : ℕ) (q : X.LocHistory J n) : LiftLabel (X.Grp i) n → ℝ :=
  if hi : i ≤ k then
    X.liftHistoryProduct D i (k - i) q *ᵥ
      cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ)
        (show k = i + (k - i) by omega)) a
  else 0

private theorem cast_field (B : ∀ j, LiftLabel (X.Grp j) n → ℝ)
    {j l : ℕ} (h : j = l) :
    cast (congrArg (fun t => LiftLabel (X.Grp t) n → ℝ) h) (B j) = B l := by
  subst l
  rfl

private theorem field_of_backward (q : X.LocHistory J n)
    (B : ∀ j, LiftLabel (X.Grp j) n → ℝ)
    (hBk : B k = a) (hB : ∀ j < k, B j = X.liftHistoryStep D q j *ᵥ B (j+1))
    {i : ℕ} (hi : i ≤ k) : field D a i q = B i := by
  unfold field
  rw [dite_eq_left hi, ← hBk, cast_field B (show k = i + (k - i) by omega),
    TorusChain.liftHistoryProduct]
  exact LiftCopyProof.product_field _ B hB i (k-i) (by omega)

theorem field_terminal (q : X.LocHistory J n) : field D a k q = a := by
  obtain ⟨B, hBk, hB⟩ := LiftCopyProof.exists_fields (X.liftHistoryStep D q) k a
  exact (field_of_backward D a q B hBk hB le_rfl).trans hBk

theorem field_step {i : ℕ} (hi : i < k) (q : X.LocHistory J n) :
    field D a i q = X.liftHistoryStep D q i *ᵥ field D a (i+1) q := by
  obtain ⟨B, hBk, hB⟩ := LiftCopyProof.exists_fields (X.liftHistoryStep D q) k a
  rw [field_of_backward D a q B hBk hB hi.le,
    field_of_backward D a q B hBk hB (by omega : i+1 ≤ k), hB i hi]

/-- A step uses only the two attached spin configurations. -/
theorem step_continuous (hs : ∀ j < k, LiftSmoothKernel ((D j).kernel X j)) {i : ℕ}
    (hi : i < k) (x : LiftLabel (X.Grp i) n) (y : LiftLabel (X.Grp (i+1)) n) :
    Continuous (fun q : X.LocHistory J n => X.liftHistoryStep D q i x y) := by
  by_cases hJ : i < J
  · simp only [TorusChain.liftHistoryStep, dite_eq_left hJ]
    let j : Fin J := ⟨i, hJ⟩
    have hpair : Continuous (fun q : X.LocHistory J n =>
        ((q j.castSucc : Config (X.Grp i) n),
          (q j.succ : Config (X.Grp (i+1)) n))) :=
      (continuous_apply j.castSucc).prodMk (continuous_apply j.succ)
    have h := (Tools.smoothKernel_continuous (hs i hi)).comp hpair
    exact (continuous_apply y).comp ((continuous_apply x).comp h)
  · simp only [TorusChain.liftHistoryStep, dite_eq_right hJ]
    exact continuous_const

theorem field_continuous (hs : ∀ j < k, LiftSmoothKernel ((D j).kernel X j))
    (i : ℕ) (x : LiftLabel (X.Grp i) n) :
    Continuous (fun q : X.LocHistory J n => field D a i q x) := by
  by_cases hi : i ≤ k
  · let P (j : ℕ) := ∀ x : LiftLabel (X.Grp j) n,
        Continuous (fun q : X.LocHistory J n => field D a j q x)
    have hbase : P k := by
      intro x
      simp only [field_terminal]
      exact continuous_const
    have hstep (j : ℕ) (hik : j < k) (_ : i ≤ j) (ih : P (j+1)) : P j := by
      intro x
      have he : ∀ q : X.LocHistory J n, field D a j q x =
          ∑ y, X.liftHistoryStep D q j x y * field D a (j+1) q y := by
        intro q
        rw [field_step D a hik q]
        rfl
      simp only [he]
      exact continuous_finsetSum _ fun y _ =>
        (step_continuous D hs hik x y).mul (ih y)
    exact Nat.decreasingInduction' hstep hi hbase x
  · simp only [field, dite_eq_right hi]
    exact continuous_const

theorem field_depends (i : ℕ) (x : LiftLabel (X.Grp i) n) :
    DependsOn (fun q : X.LocHistory J n => field D a i q x) {j | i ≤ j.val} := by
  by_cases hi : i ≤ k
  · let P (j : ℕ) := ∀ x : LiftLabel (X.Grp j) n,
        DependsOn (fun q : X.LocHistory J n => field D a j q x) {l | j ≤ l.val}
    have hbase : P k := by
      intro x q q' _
      dsimp only
      rw [field_terminal, field_terminal]
    have hstep (j : ℕ) (hik : j < k) (_ : i ≤ j) (ih : P (j+1)) : P j := by
      intro x q q' h
      dsimp only
      rw [field_step D a hik q, field_step D a hik q']
      have he : X.liftHistoryStep D q j = X.liftHistoryStep D q' j := by
        unfold TorusChain.liftHistoryStep
        split
        · rename_i hJ
          let l : Fin J := ⟨j, hJ⟩
          change (D j).kernel X j (q l.castSucc) (q l.succ) =
            (D j).kernel X j (q' l.castSucc) (q' l.succ)
          rw [h l.castSucc (by simp [l]), h l.succ (by simp [l])]
        · rfl
      rw [he]
      congr 1
      funext y
      exact ih y (fun l hl => h l (Nat.le_trans (Nat.le_succ j) hl))
    exact Nat.decreasingInduction' hstep hi hbase x
  · intro q q' _
    simp [field, hi]

/-- Group the planes of the backward field into a Euclidean site array. -/
@[expose] def siteField (i : ℕ) (x : X.Grp i) (q : X.LocHistory J n) :
    EuclideanSpace ℝ (Bg.RotPlane n) := liftAtSite (field D a i q) x

theorem siteField_continuous (hs : ∀ j < k, LiftSmoothKernel ((D j).kernel X j))
    (i : ℕ) (x : X.Grp i) : Continuous (siteField (J := J) D a i x) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun τ => field_continuous D a hs i (x, τ))

theorem siteField_future (hs : ∀ j < k, LiftSmoothKernel ((D j).kernel X j))
    (i : ℕ) (x : X.Grp i) : X.IsLocFuture i (siteField (J := J) D a i x) := by
  refine ⟨(siteField_continuous D a hs i x).measurable, ?_⟩
  intro q q' h
  ext τ
  exact field_depends D a i (x, τ) h

theorem gradNorm_eq (μ : Measure (X.LocHistory J n)) (p : ℝ) {i : ℕ} (hi : i ≤ k) :
    liftProductGradNorm X μ p D i k a =
      Bg.MixedNorm.squareNorm μ p (liftSpatialGrad (X.per i).step (siteField D a i)) := by
  unfold liftProductGradNorm siteField field
  rw [dite_eq_left hi]
  simp only [dite_eq_left hi]

end

end SigmaModel.LiftLag

