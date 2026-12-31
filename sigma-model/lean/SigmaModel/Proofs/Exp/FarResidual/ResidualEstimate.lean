module

public import SigmaModel.Statements.Exp.Prediction
public import SigmaModel.Proofs.Lift.FlatKinetic.JetBounds

/-!
# Assemble the residual comparison at a row (FarResidual, L1390–L1395)

The mean comparison and the affine discrepancy enter with the absolute budget of the row.
-/

public section

namespace SigmaModel.FarResidual

open LiftFlatProof

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (X : StepOn 𝕜 n G G') (s : StepState n G G')

theorem residual_bound_of_mean {m : ℕ} (A : Fin m → G' → Skew n)
    {h : RowOf G ⊕ G'} {B ε δ : ℝ} (hε : 0 ≤ ε)
    (hK : ∑ x ∈ X.free s.B s.m, |X.rowK h x| ≤ B)
    (w : G → (Fin m → ℝ) → Amb n)
    (hm : ∀ x ∈ X.free s.B s.m, X.rowK h x ≠ 0 →
      PointJets 8 0 ε (fun z => X.mu {s with V := rotateSpins A z s.V} x - w x z))
    (hF : PointJets 8 0 δ (fun z => (∑ x ∈ X.free s.B s.m, X.rowK h x • w x z) +
      X.affine {s with V := rotateSpins A z s.V} h)) :
    PointJets 8 0 (B * ε + δ) (fun z => X.resid {s with V := rotateSpins A z s.V} h) := by
  classical
  let S := (X.free s.B s.m).filter fun x => X.rowK h x ≠ 0
  let f := fun x z => X.mu {s with V := rotateSpins A z s.V} x - w x z
  have hsum := PointJets.finiteSum S (fun x hx =>
    (hm x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2).smul (X.rowK h x))
  have h' : PointJets 8 0 (B * ε) (fun z => ∑ x ∈ S, X.rowK h x • f x z) := by
    refine hsum.weaken ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => abs_nonneg _)).trans hK) hε
  have heq : (fun z => ∑ x ∈ S, X.rowK h x • f x z) =
      fun z => ∑ x ∈ X.free s.B s.m, X.rowK h x • f x z := by
    funext z
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hnx
    have hz : X.rowK h x = 0 := by
      by_contra hne
      exact hnx (Finset.mem_filter.mpr ⟨hx, hne⟩)
    simp [hz]
  rw [heq] at h'
  convert h'.add hF using 1
  funext z
  simp only [f, StepOn.resid, StepOn.affineAt, smul_sub, Finset.sum_sub_distrib]
  abel

end SigmaModel.FarResidual
