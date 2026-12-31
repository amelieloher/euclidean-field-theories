module

public import SigmaModel.Proofs.Step.LowExpansion.AffineRead
public import SigmaModel.Proofs.Obs.Energy.BlockSites

/-! The quadratic branch reads the same fine gradients and block means as the short path
(L2040–L2048). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical ExpCentreMean FarPrediction ObsFold

variable {n : ℕ} {X₀ : StepData} {Y : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
local notation "Q" => StepOn.quad (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B
  (StepState.q (StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z)) V

variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)
  (o : Lattice)
  (ho : wide X₀.g Periods.plane X₀.M 2 {o} ⊆ Periods.plane.ball X₀.M' Y)
local notation "centre" => StepGrid.blockPlace X₀.g o

include D h ho in
theorem sample_readout (q : Config Lattice n) :
    ReadoutContext X (⟨B,∅,V,q⟩ : StepState n Lattice Lattice) o (endpointOut (X₀ := X₀)
        (B := B) Z h) :=
  sample_context_readout Z D h o
    ((IntegralBase.wide_mono (X).g (X).T' (X).M (by norm_num : (1:ℝ) ≤ 2)
      (Finset.Subset.refl _)).trans ho) q

include D h ho in
theorem endpoint_diff_read (e : EdgeOf Lattice)
    (he : PlaceWithin (X).T ((X).M/8 : ℝ) centre ((X).T.bondPlace e)) :
    (endpointFine (X₀ := X₀) (B := B) Z h ((X).T.tip e) : Amb n) - endpointFine (X₀ := X₀)
        (B := B) Z h e.1 = (X).T.diff (st).q e := by
  have hcap : (X₀.M:ℝ)/8+1 ≤ X₀.M/2 := by
    linarith [D.scale,Nat.cast_nonneg (α := ℝ) X₀.g.side]
  have hb := (he.trans (fine_base_within (T := (X).T) e).symm).mono hcap
  have ht := (he.trans (fine_tip_within (T := (X).T) e).symm).mono hcap
  rw [← sample_context_sample Z D h e.1 (sample_context_parent_window Z D o e.1 ho hb),
    ← sample_context_sample Z D h ((X).T.tip e)
      (sample_context_parent_window Z D o ((X).T.tip e) ho ht)]
  rfl

include D h ho in
theorem endpoint_fine_row (r : Fin 2 × (X).edges B)
    (hr : PlaceWithin (X).T ((X).M/20 : ℝ) centre ((X).T.bondPlace r.2)) :
    pathApply (I).rows (FormalInput.pathFineSpin I (readLegs X₀ Y V (B := B) Z))
      (r.1,r.2) X₀.eps = (Q).X r := by
  have D' := sample_readout Z D h o ho (st).q
  have hrow := regional_row_at (X).T (X).S.c₀ (X).ker.root D.root
    (fun x => (endpointFine (X₀ := X₀) (B := B) Z h x : Amb n)) (st).q ((X).edges B) (r.1,r.2)
    (fun x => by simp) (endpoint_diff_read Z D h o ho r.2
      (hr.mono (by linarith [Nat.cast_nonneg (α := ℝ) (X).M])))
    (fun e he => by
      have hn := (hr.trans (fineRoot_within X he)).mono
        (show ((X).M:ℝ)/20+cutRange (X).M ≤ (X).M/8 by linarith [cutRange_le X])
      exact ⟨D'.fine_selected hn,endpoint_diff_read Z D h o ho e hn⟩)
  have hk : (I).rows = rowKer (X).T.step (X).S.c₀ (X).ker.root := by
    rw [SigmaModel.FormalInput.rows,short_ops_eq,plane_ker_eq]
    rfl
  rw [hk]
  change act _ (fun x => (endpointFine (X₀ := X₀) (B := B) Z h x : Amb n)) _ = _
  rw [hrow]
  unfold EnergyData.X
  simp only [StepOn.quad,StepOn.energyIn]
  split_ifs
  · rfl
  · exact (Finset.sum_attach _ _).symm

include D h ho in
theorem endpoint_dual_row (r : Fin 2 × (X).T'.bondsIn B)
    (hr : PlaceWithin (X).T ((X).M/16 : ℝ) centre
      ((X).g.coarsePlace ((X).T'.lift r.2.val.1,r.2.val.2))) :
    FormalInput.pathDual I (readLegs X₀ Y V (B := B) Z) (r.1,r.2) X₀.eps = (Q).ζ r := by
  have D' := sample_readout Z D h o ho (st).q
  have he := D'.regional_coarse (r.1,r.2) hr
  have hk : (I).rows' = rowKer (X).T'.step (X).S.c₀ (X).ker.root' := by
    rw [SigmaModel.FormalInput.rows',short_ops_eq,plane_ker_eq]
    rfl
  unfold FormalInput.pathDual
  rw [hk]
  change act _ (fun Y => (endpointOut (X₀ := X₀) (B := B) Z h Y : Amb n)) _ = _
  rw [he]
  unfold regionalCoarse EnergyData.ζ EnergyData.Long EnergyData.X'
  simp only [StepOn.quad,StepOn.energyIn,Bool.false_eq_true,false_and,ite_false,one_smul]
  split_ifs
  · rfl
  · exact (Finset.sum_attach _ _).symm

end SigmaModel.LowExpansionAux
