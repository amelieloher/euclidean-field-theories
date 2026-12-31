module

public import SigmaModel.Proofs.Exp.FarPrediction.AffineLinear
import SigmaModel.Proofs.Exp.MarkedJet.Smooth

/-! # Affine source formula for common-factor comparisons (L7073–L7078).
Adapted from SigmaModel/Proofs/Exp/CentreMean/Affine.lean in this repository.
-/

public section

namespace SigmaModel.WeightFactor

open FarPrediction

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- The affine source consists of finite regional row actions and the fixed physical coordinates. -/
theorem affine_formula (X : StepOn 𝕜 n G G') (s : StepState n G G')
    {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag) (hc : X.T.IsCoarse X.g X.T')
    {h : RowOf G ⊕ G'} (hh : h ∈ ((Finset.univ ×ˢ X.edges s.B).disjSum s.B)) :
    X.affine s h = regionalFine X s h -
      ∑ r : Fin 2 × X.T'.bondsIn s.B, X.ker.isoM h (r.1,r.2) •
        regionalCoarse X s (r.1,r.2) +
      ∑ x ∈ X.fixed s.B s.m, X.rowK h x •
        (X.cutA (X.turnSq s.V s.q x) • X.coord s.V s.q x) := by
  classical
  have hm := MarkedJets.chosen_parent X s.V hg hc
  have hz (r : Fin 2 × X.T'.bondsIn s.B) :
      (X.quad s.B (X.parent s.V) s.V).ζ r = regionalCoarse X s (r.1,r.2) := by
    by_cases hi : r.1 = 0
    · simp [EnergyData.ζ, EnergyData.Long, regionalCoarse, hi, StepOn.quad, StepOn.energyIn]
    · simp [EnergyData.ζ, EnergyData.X', regionalCoarse, hi, StepOn.quad, StepOn.energyIn]
      exact Finset.sum_attach (X.T'.bondsIn s.B)
        (fun f => X.ker.root' r.2 f • X.T'.diff s.V f)
  cases h with
  | inl r =>
    rcases r with ⟨i,e⟩
    have he : e ∈ X.edges s.B := by simpa using hh
    simp only [StepOn.affine, StepOn.phys, he, dite_true, regionalFine]
    congr 1
    · congr 1
      · unfold EnergyData.X
        split_ifs <;> simp [StepOn.quad, StepOn.energyIn]
        exact Finset.sum_attach (X.edges s.B)
          (fun f => X.ker.root e f • X.T.diff (X.parent s.V) f)
      · unfold EnergyData.zw
        exact Finset.sum_congr rfl fun r _ => by rw [hz]; rfl
    · exact Finset.sum_congr rfl fun x _ => by rw [smul_smul]
  | inr Y =>
    have hY : Y ∈ s.B := by simpa using hh
    simp only [StepOn.affine, StepOn.phys, hY, dite_true, regionalFine]
    congr 1
    · congr 1
      · simp [StepOn.quad, StepOn.energyIn, hm]
      · unfold EnergyData.zw
        exact Finset.sum_congr rfl fun r _ => by rw [hz]; rfl
    · exact Finset.sum_congr rfl fun x _ => by rw [smul_smul]

end SigmaModel.WeightFactor
