module

public import SigmaModel.Proofs.Exp.CentreMean.Proof
import SigmaModel.Proofs.Lift.FlatScore.BlockMean

/-! Affine rows at the parent field, for `FarPrediction` (L1323–L1329, L1388).
The regional formula follows the parent-mean calculation in
`SigmaModel/Proofs/Exp/CentreMean/Affine.lean`. -/

public section

namespace SigmaModel.FarPrediction

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem parent_mean {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') (Y : G') :
    X.chosen (fun _ => none) (X.parent s.V) Y = s.V Y := by
  have hm : X.g.mean (fun k => (X.parent s.V (X.T.siteOf X.g X.T' Y k) : Amb n)) = s.V Y := by
    unfold StepGrid.mean
    calc
      _ = ∑ k ∈ X.g.block, X.g.weight k • (s.V Y : Amb n) := by
        apply Finset.sum_congr rfl
        intro k hk
        change X.g.weight k • (s.V (X.T.blockOf X.g X.T' (X.T.siteOf X.g X.T' Y k)) : Amb n) = _
        rw [LiftFlatScore.blockOf_siteOf hg.lawful X.T X.T' hc Y hk]
      _ = _ := by
        have hw : ∑ k ∈ X.g.block, X.g.weight k = 1 := by
          rw [← Finset.sum_attach]
          exact ObsEnergy.grid_weight_sum hg
        rw [← Finset.sum_smul, hw, one_smul]
  simp [StepOn.chosen, hm]

/-- Restricted square root applied to the parent gradients. -/
@[expose] noncomputable def regionalFine (h : RowOf G ⊕ G') : Amb n :=
  match h with
  | Sum.inl (i,e) => if i = 0 then √X.S.c₀ • X.T.diff (X.parent s.V) e else
      ∑ f ∈ X.edges s.B, X.ker.root e f • X.T.diff (X.parent s.V) f
  | Sum.inr _ => 0

/-- Restricted square root on output gradients. -/
@[expose] noncomputable def regionalCoarse (r : RowOf G') : Amb n :=
  if r.1 = 0 then √X.S.c₀ • X.T'.diff s.V r.2 else
    ∑ f ∈ X.T'.bondsIn s.B, X.ker.root' r.2 f • X.T'.diff s.V f

theorem affine_linear {Ag : ℕ → ℝ} (hg : X.g.IsRegular Ag)
    (hc : X.T.IsCoarse X.g X.T') {h : RowOf G ⊕ G'} (hh : h ∈ X.rows s.B s.m)
    (hfix : ∀ x ∈ X.fixed s.B s.m, X.rowK h x = 0) :
    X.affine s h = regionalFine X s h -
      ∑ r : Fin 2 × X.T'.bondsIn s.B, X.ker.isoM h (r.1,r.2) •
        regionalCoarse X s (r.1,r.2) := by
  classical
  have hm := parent_mean X s hg hc
  have hmem := (Finset.mem_filter.mp hh).1
  have hz (r : Fin 2 × X.T'.bondsIn s.B) :
      (X.quad s.B (X.parent s.V) s.V).ζ r = regionalCoarse X s (r.1,r.2) := by
    by_cases hi : r.1 = 0
    · simp [EnergyData.ζ, EnergyData.Long, regionalCoarse, hi, StepOn.quad, StepOn.energyIn]
    · simp [EnergyData.ζ, EnergyData.X', regionalCoarse, hi, StepOn.quad, StepOn.energyIn]
      exact Finset.sum_attach (X.T'.bondsIn s.B)
        (fun f => X.ker.root' r.2 f • X.T'.diff s.V f)
  have hzero : (∑ x ∈ X.fixed s.B s.m,
      (X.rowK h x * X.cutA (X.turnSq s.V s.q x)) • X.coord s.V s.q x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp [hfix x hx]
  unfold StepOn.affine
  rw [hzero, add_zero]
  cases h with
  | inl r =>
    rcases r with ⟨i,e⟩
    have he : e ∈ X.edges s.B := by simpa using hmem
    simp only [StepOn.phys, he, dite_true, regionalFine]
    congr 1
    · unfold EnergyData.X
      split_ifs <;> simp [StepOn.quad, StepOn.energyIn]
      exact Finset.sum_attach (X.edges s.B)
        (fun f => X.ker.root e f • X.T.diff (X.parent s.V) f)
    · unfold EnergyData.zw
      exact Finset.sum_congr rfl fun r _ => by rw [hz]; rfl
  | inr Y =>
    have hY : Y ∈ s.B := by simpa using hmem
    simp only [StepOn.phys, hY, dite_true, regionalFine]
    congr 1
    · simp [StepOn.quad, StepOn.energyIn, hm]
    · unfold EnergyData.zw
      exact Finset.sum_congr rfl fun r _ => by rw [hz]; rfl

end SigmaModel.FarPrediction
