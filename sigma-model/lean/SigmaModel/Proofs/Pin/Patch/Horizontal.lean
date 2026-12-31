module

public import SigmaModel.Proofs.Pin.Patch.ShortRead
public import SigmaModel.Proofs.Pin.Patch.HorizontalAlgebra

/-! PinPatchTensor, L4485–L4487 and L4523: horizontality of the folded tensor. -/

public section

namespace SigmaModel.PinPatch

open scoped Matrix RealInnerProductSpace
open LiftOneProof Bg

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

local notation "s" => Real.log D.strength

@[expose] def foldLinear (x : X.Grp i) (S : PinSource (X.Grp (i + 1)) n) :
    (PinSource (AuxCoarse D) n → ℝ) →ₗ[ℝ] ℝ := by
  classical
  refine { toFun := fun K => foldSource D X i x K S
           map_add' := ?_
           map_smul' := ?_ }
  · intro f g
    cases S with
    | inl a =>
      unfold foldSource
      simp only [Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp
    | inr ab =>
      obtain ⟨a,b⟩ := ab
      unfold foldSource
      simp only [Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      split <;> simp
  · intro c f
    cases S with
    | inl a =>
      unfold foldSource
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp
    | inr ab =>
      obtain ⟨a,b⟩ := ab
      unfold foldSource
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      split <;> simp

theorem foldLinear_apply (x : X.Grp i) (S : PinSource (X.Grp (i + 1)) n)
    (K : PinSource (AuxCoarse D) n → ℝ) :
    foldLinear (D := D) x S K = foldSource D X i x K S := rfl

@[expose] def pushMatrix (q : Config (AuxFine D) n) (V : Config (AuxCoarse D) n) :
    Matrix (LiftLabel (AuxFine D) n) D.InputCoord ℝ :=
  open Classical in
  Matrix.of fun a j => liftPlaneCoord a.2 (spinGenerator (q a.1)
    (fderiv ℝ (fun w => D.chart.openRead V w a.1) (D.chart.coordinates q V) (Pi.single j 1)))

theorem uncut_entry (order : ℕ) (q : Config (AuxFine D) n) (V : Config (AuxCoarse D) n)
    (S : PinSource (AuxCoarse D) n) (x y : LiftLabel (AuxFine D) n) :
    D.pinUncutTensor order q V S x y =
      ∑ j, pushMatrix q V x j *
        (D.pinChartInverse order V S (D.chart.coordinates q V) * (pushMatrix q V)ᵀ) j y := by
  unfold LiftStepData.pinUncutTensor liftTensor
  rw [Matrix.mul_assoc]
  rfl

theorem column_horizontal (H : Geometry D X i) (order : ℕ)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (S : PinSource (X.Grp (i + 1)) n) (x : X.Grp i) (y : LiftLabel (X.Grp i) n) :
    ∃ w : Amb n, ∀ τ, D.pinLocalTensor order X i q V S (x, τ) y =
      liftPlaneCoord τ (spinGenerator (q x) w) := by
  classical
  by_cases hd : s ^ 13 < (X.per i).dist x y.1
  · refine ⟨0, fun τ => ?_⟩
    rw [entry, ite_eq_left hd]
    simp [liftPlaneCoord, spinGenerator, spinMatrix]
  let Q := completeQ D X i x y.1 q V
  let W := completeV D X i x y.1 V
  let a := auxAnchor D X i x
  let b := (secondSite D X i x y.1, y.2)
  let χ := D.pinCutoff X i x y.1 (s ^ 20) s (2 * s) q V
  let ℓ := foldLinear (D := D) x S
  let k (j : D.InputCoord) (S' : PinSource (AuxCoarse D) n) :=
    (D.pinChartInverse order W S' (D.chart.coordinates Q W) * (pushMatrix Q W)ᵀ) j b
  let u (j : D.InputCoord) :=
    fderiv ℝ (fun w => D.chart.openRead W w a) (D.chart.coordinates Q W) (Pi.single j 1)
  obtain ⟨w, _, hw⟩ := LiftOneProof.horizontal_combination (q x) u
    (fun j => χ * ℓ (k j))
  refine ⟨w, fun τ => ?_⟩
  rw [entry, ite_eq_right hd, ← foldLinear_apply, ← hw]
  change χ * ℓ (fun S' => D.pinUncutTensor order Q W S' (a, τ) b) = _
  have he : (fun S' => D.pinUncutTensor order Q W S' (a, τ) b) =
      ∑ j, pushMatrix Q W (a, τ) j • k j := by
    funext S'
    rw [uncut_entry]
    simp [k, Finset.sum_apply, smul_eq_mul]
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hQa : Q a = q x := completeQ_anchor H x y.1 q V
  change χ * (liftPlaneCoord τ (spinGenerator (Q a) (u j)) * ℓ (k j)) = _
  rw [hQa]
  ring

theorem horizontal_of_alt (H : Geometry D X i) (order : ℕ)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (S : PinSource (X.Grp (i + 1)) n)
    (halt : PinAlternating (D.pinLocalTensor order X i q V S)) :
    PinHorizontal q (D.pinLocalTensor order X i q V S) := by
  intro a
  funext b
  obtain ⟨w, hw⟩ := column_horizontal H order q V S b.1 a
  apply vertical_of_column q _ b.1 (-w) (fun τ => ?_) b.2
  rw [halt, hw]
  simp [liftPlaneCoord, spinGenerator, spinMatrix]
  ring

end

end SigmaModel.PinPatch
