module

public import SigmaModel.Proofs.Exp.Region.Integrand
public import SigmaModel.Proofs.Exp.Region.Scales
public import SigmaModel.Proofs.Step.WindowRetained.Unmarked

/-! The Gaussian read set of an ordinary unmarked factor, LowWindowRetainedBound,
L2012 and L2040–L2048. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset Bg.Polymer

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G')

/-- Two unmarked samples agree at all sites where the noise coordinates agree.
The affine mean is independent of the noise. -/
theorem sample_agrees_on_read (B : Finset G') (V : Config G' n)
    (Z W : X.free B ∅ × Fin n → ℝ) (U : Finset G)
    (h : ∀ x : X.free B ∅, x.1 ∈ U → ∀ i, Z (x,i) = W (x,i)) :
    ∀ x ∈ U, (X.calmState B V Z).q x = (X.calmState B V W).q x := by
  intro x hx
  simp only [StepOn.calmState, StepOn.sample]
  split
  · rename_i hfree
    congr 1
    unfold tangentSample
    have he : (fun i => Z (⟨x,hfree⟩,i)) = fun i => W (⟨x,hfree⟩,i) :=
      funext fun i => h ⟨x,hfree⟩ hx i
    rw [he]
  · rfl

/-- The masked factor reads only the Gaussian coordinates of its inner read blocks. -/
theorem ordinary_factor_noise_read (hScales : ExpRegion.ReadScales X.toStepData)
    (hc : X.T.IsCoarse X.g X.T') {r : ℕ} {δ κ : ℝ}
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ) (hK : X.K.IsRegular X.T X.M X.u 32 κ)
    (B : Finset G') (V : Config G' n) (k : TermKind) (o : G') (P : Finset G')
    (j : Fin 3) (hs : X.supp (.term k o P j) ⊆ B)
    (Z W : X.free B ∅ × Fin n → ℝ)
    (h : ∀ x : X.free B ∅, x.1 ∈ X.sites (ExpRegion.readBlocks X
        {StepLabel.term k o P j}) → ∀ i, Z (x,i) = W (x,i)) :
    X.factor (X.calmState B V Z) (.term k o P j) =
      X.factor (X.calmState B V W) (.term k o P j) := by
  classical
  let a : StepLabel G G' := .term k o P j
  let C : Finset (StepLabel G G') := {a}
  let q := (X.calmState B V Z).q
  let q' := (X.calmState B V W).q
  have hC : supportUnion X.supp C ⊆ B := by simpa [C, a, supportUnion] using hs
  have hm : StepOn.patternOf C = ∅ := by simp [C, a, StepOn.patternOf, StepLabel.marks]
  have hq : ∀ x ∈ X.sites (ExpRegion.readBlocks X C), q x = q' x :=
    sample_agrees_on_read X B V Z W _ h
  have h₁ : ExpRegion.ReadContext X B C V q q' :=
    ⟨hScales.grid, hc, hScales.side, hC, hScales.avg, hq⟩
  have h₂ : ExpRegion.ReadContext X B C V q' q' :=
    ⟨hScales.grid, hc, hScales.side, hC, hScales.avg, fun _ _ => rfl⟩
  have e₁ := h₁.factor_eq (mem_singleton_self a) hF hK hScales.threshold hScales.radius
    hScales.mask
  have e₂ := h₂.factor_eq (mem_singleton_self a) hF hK hScales.threshold hScales.radius
    hScales.mask
  simpa only [hm, q, q', a, StepOn.calmState] using e₁.trans e₂.symm

end SigmaModel.WindowRetained
