module

public import SigmaModel.Proofs.Exp.WeightLaw.LawComparison
public import SigmaModel.Proofs.Exp.WeightLaw.UniformLawMean

/-! Mean-jet comparison on the common free set (L7085). -/

public section

namespace SigmaModel.WeightLaw

open DensityTransferBound
local notation "PointJet" => LiftFlatScore.JetAt

variable {n : ℕ} {G G' : Type} [AddCommGroup G] [AddCommGroup G']

/-- Quantify the mean-jet budget before the step data and coefficient field. -/
theorem mean_comparison (X₀ : StepOn ℝ n G G') (B : Finset G') (m : Finset (Mark G G'))
    (j : ℕ) (K J : ℝ) (hK : 0 ≤ K) (hJ : 0 ≤ J) :
    ∃ L : ℝ, 0 < L ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (X : StepOn 𝕜 n G G'),
      X.g = X₀.g → X.T = X₀.T → X.T' = X₀.T' → X.M = X₀.M →
      X.u = X₀.u → X.Kc = X₀.Kc →
      ∀ (O' : StepOps Lattice Lattice) (S' : StepGeometry) (a' : PolyCoef),
      let Y : StepOn 𝕜 n G G' := ⟨{X.toStepData with O := O',S := S',poly := a'},
        X.T,X.T',X.F,X.K⟩
      ∀ (e γ : ℝ), 0 ≤ e → e ≤ 1 → (∃ A₀, X.g.IsRegular A₀) →
      X.T.IsCoarse X.g X.T' → X.S.c₀ = Y.S.c₀ →
      LawComparison X Y B m (X₀.free B m) K γ e →
      ∀ (V : Config G' n) (A : Fin j → G' → Skew n) (η : Config (X.fixed B m) n),
      (∀ o, PointJet 8 (fun z => (rotateSpins A z V o : Amb n)) 0 J) →
      ∀ i : X₀.free B m,
        let f := fun z => stepMean X B m η (X₀.free B m) V A z i
        let f' := fun z => stepMean Y B m η (X₀.free B m) V A z i
        PointJet 8 f 0 L ∧ PointJet 8 f' 0 L ∧ PointJet 8 (fun z => f z-f' z) 0 (L*e) := by
  obtain ⟨L,hL,h⟩ := law_mean_uniform X₀ B m 8 (0 : Fin j → ℝ) K J hK hJ
  refine ⟨L,hL,?_⟩
  intro 𝕜 _ X hg hT hT' hM hu hKc O' S' a' Y e γ he he' hgrid hc hc₀ hLaw V A η hV i
  have hcov (i j : X.free B m) :
      ‖X.matC B m i j‖ ≤ K ∧ ‖Y.matC B m i j‖ ≤ K ∧ ‖X.matC B m i j-Y.matC B m i j‖ ≤ e := by
    let a : X₀.free B m := ⟨i,hLaw.free ▸ i.property⟩
    let b : X₀.free B m := ⟨j,hLaw.free ▸ j.property⟩
    exact ⟨hLaw.cov a b,hLaw.cov' a b,hLaw.cov_diff a b⟩
  have hf : (i : G) ∈ X.free B m := hLaw.free.symm ▸ i.property
  have hbase := h 𝕜 X hg hT hT' hM hu hKc O' S' a' (fun z => rotateSpins A z V)
    η e he he' hgrid hc hc₀ (by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hLaw.entries.c₀)
    (fun a b => ⟨hLaw.entries.root a b,hLaw.root a b⟩)
    (fun a b => ⟨hLaw.entries.root' a b,hLaw.root' a b⟩)
    (fun ρ s => ⟨hLaw.entries.isoM _ _,hLaw.entries'.isoM _ _,hLaw.isoM _ _⟩)
    (fun a b => ⟨hLaw.entries.row a b,hLaw.entries'.row a b,hLaw.row a b⟩) hcov hV ⟨i,hf⟩
  exact hbase

end SigmaModel.WeightLaw
