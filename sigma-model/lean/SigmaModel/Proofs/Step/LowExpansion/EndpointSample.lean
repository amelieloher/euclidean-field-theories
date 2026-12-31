module

public import SigmaModel.Proofs.Step.LowExpansion.EndpointMean
public import SigmaModel.Proofs.Step.WindowRetained.SampleGerms

/-! The graph-chart sample at each complete read site (L2040–L2048). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

open Classical ExpCentreMean FarPrediction ObsFold

variable {n : ℕ} (X₀ : StepData)
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

variable {X₀} {Y : Lattice} {V : Config Lattice n} {B : Finset Lattice}
  (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)

/-- At a free read site the parameter path is exactly the graph-chart sample at (t=g). -/
theorem endpoint_sample (h : FormalInput.PathValues I (readLegs X₀ Y V (B := B) Z) X₀.eps)
    (o : Lattice)
    (D : ∀ q : Config Lattice n,
      ReadoutContext X (⟨B,∅,V,q⟩ : StepState n Lattice Lattice) o (endpointOut (X₀ := X₀)
          (B := B) Z h))
    {A : ℕ → ℝ} (hg : X₀.g.IsRegular A)
    (hCov : ∀ x y : Lattice, planeBall x (3*(X).range+3) ⊆ (X).free B ∅ →
      y ∈ (X).free B ∅ → (X).covK B ∅ x y = (I).ops.cov x y)
    (x : Lattice) (ho : (X).T.blockOf (X).g (X).T' x = o) :
    ((X).calmState B V Z).q x = endpointFine (X₀ := X₀) (B := B) Z h x := by
  classical
  let q := (X).parent V
  have D' := D q
  have hp := site_parent_within D'.lawful D'.coarse x
  rw [ho] at hp
  have hx := free_of_close X _ o D'.lawful D'.coarse D'.region D'.far
    (by linarith [D'.scale]) (hp.symm.mono (by linarith [D'.scale]))
  have hpar := D'.parent_agree (hp.symm.mono (by linarith [D'.scale]))
  have hmu := endpoint_mean (X₀ := X₀) (B := B) Z h q o D' hg hCov x ho
  have hξ : WindowRetained.sampleCoord X B V Z ⟨x,hx⟩ =
      FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z) x X₀.eps := by
    unfold WindowRetained.sampleCoord FormalInput.pathChart
    change (X).mu ⟨B,∅,V,q⟩ x + _ = _
    rw [hmu,← hpar]
    simp only [readLegs,StepOn.noiseField, hx, dite_true, StepData.legs,legValue]
    rfl
  have htan := FormalInput.pathChart_tangent_at I (readLegs X₀ Y V (B := B) Z) h x
  have hproj : tang ((X).parent V x : Amb n) (FormalInput.pathChart I
      (readLegs X₀ Y V (B := B) Z) x X₀.eps) =
      FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z) x X₀.eps := by
    rw [← hpar]
    change tang (FormalInput.pathRef I (readLegs X₀ Y V (B := B) Z) x X₀.eps) _ = _
    simp [tang,htan]
  have hnorm : ‖FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z) x X₀.eps‖ ≤ 1 := by
    have hh := (h.chart_rad x).1
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z) x X₀.eps)]
  have hs := WindowRetained.sample_chart_eq X B V Z ⟨x,hx⟩
  change ((X).calmState B V Z).q x =
    chartSpin ((X).parent V x) (WindowRetained.sampleCoord X B V Z ⟨x,hx⟩) at hs
  rw [hs,hξ]
  apply Subtype.ext
  unfold chartSpin
  simp only [hproj,hnorm,dite_true,endpointFine]
  unfold FormalInput.pathFineSpin
  rw [real_inner_self_eq_norm_sq,← hpar]
  rfl



end SigmaModel.LowExpansionAux
