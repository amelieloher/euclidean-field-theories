module

public import SigmaModel.Proofs.Exp.Region.Integrand
public import SigmaModel.Proofs.Exp.Region.Integral
public import SigmaModel.Proofs.Exp.Region.Scales

/-!
# RegionFree (p.exp.product/local, L1471, L1501–L1506)

The support leaves a buffer for every retained spin argument. Remove the
outside region using the shared fixed spins, auxiliary draws and Gaussian
marginal, and compare the pointwise integrands.
-/

public section

namespace SigmaModel

open MeasureTheory Bg.Polymer ExpRegion

private theorem trivial_mono {n : ℕ}
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      StepOn 𝕜 n G G' → Prop) :
    IsMonotoneForDiskSteps n (fun _ _ _ _ _ X => Q X) := by
  intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h
  exact h

private theorem measurable_section {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace E]
    (f : α × β → E) (hf : Measurable f) (a : α) :
    Measurable (fun b => f (a,b)) :=
  hf.comp (measurable_const.prodMk measurable_id)

theorem RegionFree.proof_of (hLarge : LargeStep.Stmt) (hBound : IntegrandBounded.Stmt) :
    RegionFree.Stmt := by
  intro n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  have hG := readScales_uniform hLarge n Cl hn hCl
  have hC := covariance_uniform n Cl hn hCl
  have hM := RegionMarginals.proof n Cl hn hCl
  have hB := hBound n Cl hn hCl
  have h₁ := hG.and hn₂ hC (trivial_mono _) (trivial_mono _)
  have h₂ := h₁.and hn₂ hM ((trivial_mono _).and (trivial_mono _)) (trivial_mono _)
  refine ((h₂.and hn₂ hB (((trivial_mono _).and (trivial_mono _)).and
    (trivial_mono _)) (trivial_mono _)).mono hn₂) ?_
  intro m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ he hR C B V hValid hBS
  obtain ⟨⟨⟨hGeom,hPSD⟩,hMarg⟩,hBounded⟩ := h 𝕜 G G' X r δ κ he hR
  let S := supportUnion X.supp C
  let U := readBlocks X C
  let marks := StepOn.patternOf C
  have hBuffer : wide X.g X.T' X.M 1 U ⊆ S := read_buffer X hGeom.grid hGeom.side C
  obtain ⟨hFixed,hDrawn,hMarginal⟩ := hMarg B C hValid hBS
  obtain ⟨hField,hCov⟩ := hMarginal U hBuffer
  have hField' (x : G) (hx : x ∈ X.sites U) :
      (x ∈ X.free B marks ↔ x ∈ X.free S marks) ∧
        ∀ q, X.mu ⟨B,marks,V,q⟩ x = X.mu ⟨S,marks,V,q⟩ x :=
    ⟨(hField x hx).1,fun q => (hField x hx).2 V q⟩
  have hRead (A : G' → Option Lattice) (hA : ∀ Y k, A Y = some k → k ∈ X.g.block)
      (q q' : Config G n) (hq : ∀ x ∈ X.sites U, q x = q' x) :
      X.integrand B C V A q = X.integrand S C V A q' := by
    have hctx : ReadContext X B C V q q' :=
      ⟨hGeom.grid,hR.coarse,hGeom.side,hBS,hGeom.avg,hq⟩
    exact hctx.integrand_eq A hA hR.smooth hR.cover hGeom.threshold hGeom.radius hGeom.mask
  have hMeas (hg : X.GoodOutput C V) (A : G' → Option Lattice)
      (η : Config (X.fixed S marks) n) :
      Measurable (fun Z => X.integrand S C V A (X.sample S marks V η Z)) := by
    have hmeas := (hBounded C S V A hValid (Finset.Subset.refl S) hg).1
    exact measurable_section _ hmeas η
  exact weight_eq_of_reads X B S U C V hFixed hDrawn (hPSD V B marks)
    (hPSD V S marks) hField' hCov hRead hMeas

end SigmaModel
