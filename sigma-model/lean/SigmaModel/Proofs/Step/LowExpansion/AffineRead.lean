module

public import SigmaModel.Proofs.Step.LowExpansion.SampleContext
public import SigmaModel.Proofs.Step.LowExpansion.FieldTerms

/-! Regional affine and stationary square readout at the noise scale (L2040–L2048). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical ExpCentreMean FarPrediction ObsFold

variable {n : ℕ} {X₀ : StepData} {Y : Lattice} {B : Finset Lattice}
  {V : Config Lattice n}

local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)

local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z

variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)
  (o : Lattice)
  (ho : wide X₀.g Periods.plane X₀.M 2 {o} ⊆ Periods.plane.ball X₀.M' Y)

local notation "centre" => StepGrid.blockPlace X₀.g o

include D h ho in
theorem endpoint_offset_read (r : RowOf Lattice ⊕ Lattice)
    (hr : PlaceWithin (X).T ((X).M/20 : ℝ) centre (affinePlace X r)) :
    (X).affine st r = FormalInput.pathOffset I (readLegs X₀ Y V (B := B) Z) r X₀.eps := by
  have hW : wide (X).g (X).T' (X).M 1 {o} ⊆ Periods.plane.ball X₀.M' Y :=
    (IntegralBase.wide_mono (X).g (X).T' (X).M (show (1:ℝ) ≤ 2 by norm_num)
      (Finset.Subset.refl _)).trans ho
  obtain ⟨A,hA⟩ := D.gridRegular
  have hR := sample_context_readout Z D h o hW (st).q
  rw [endpoint_affine (X₀ := X₀) (B := B) Z h r]
  exact hR.regional_affine hA hr

include D h ho in
theorem endpoint_affine_read (r : RowOf Lattice ⊕ Lattice)
    (hr : PlaceWithin (X).T ((X).M/20 : ℝ) centre (affinePlace X r)) :
    (X).affineAt st ((X).coord V (st).q) r = FormalInput.pathAffine I
        (readLegs X₀ Y V (B := B) Z) r X₀.eps := by
  obtain ⟨A,hA⟩ := D.gridRegular
  have hc := FormalContraction.plane_coarse (X).g
  have hread (x : Lattice) (hx : (X).rowK r x ≠ 0) :
      PlaceWithin (X).T ((X).M/2 : ℝ) centre ((X).T.sitePlace x) :=
    (hr.trans (rowK_within X hA.lawful hc D.avg hx)).mono
      (by linarith [cutRange_le X,D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
  have hsum := regional_kernel_at (X).rowK r ((X).free B ∅)
    (fun x => FormalInput.pathChart I (readLegs X₀ Y V (B := B) Z) x X₀.eps) ((X).coord V (st).q)
    (fun x hx => ⟨sample_context_free Z D h o x ho (hread x hx),
      (sample_context_coord Z D h x
        (sample_context_parent_window Z D o x ho (hread x hx))).symm⟩)
  rw [StepOn.affineAt, endpoint_offset_read Z D h o ho r hr,
    FormalInput.pathAffine, Pi.add_apply, short_full_eq]
  exact congrArg (fun v => v + FormalInput.pathOffset I
      (readLegs X₀ Y V (B := B) Z) r X₀.eps) hsum.symm

include D h ho in
theorem endpoint_residual_read (r : RowOf Lattice ⊕ Lattice)
    (hr : PlaceWithin (X).T ((X).M/20 : ℝ) centre (affinePlace X r)) :
    (X).resid st r = FormalInput.pathResidual I (readLegs X₀ Y V (B := B) Z) r X₀.eps := by
  obtain ⟨A,hA⟩ := D.gridRegular
  have hc := FormalContraction.plane_coarse (X).g
  have hread (x : Lattice) (hx : (X).rowK r x ≠ 0) :
      PlaceWithin (X).T ((X).M/2 : ℝ) centre ((X).T.sitePlace x) :=
    (hr.trans (rowK_within X hA.lawful hc D.avg hx)).mono
      (by linarith [cutRange_le X,D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
  have hsum := regional_kernel_at (X).rowK r ((X).free B ∅)
    (fun x => FormalInput.pathMean I (readLegs X₀ Y V (B := B) Z) x X₀.eps) ((X).mu st)
    (fun x hx => ⟨sample_context_free Z D h o x ho (hread x hx),
      (sample_context_mean Z D h x
        (sample_context_parent_window Z D o x ho (hread x hx))).symm⟩)
  rw [StepOn.resid, StepOn.affineAt, endpoint_offset_read Z D h o ho r hr,
    FormalInput.pathResidual, Pi.add_apply, short_full_eq]
  exact congrArg (fun v => v + FormalInput.pathOffset I
      (readLegs X₀ Y V (B := B) Z) r X₀.eps) hsum.symm

end SigmaModel.LowExpansionAux
