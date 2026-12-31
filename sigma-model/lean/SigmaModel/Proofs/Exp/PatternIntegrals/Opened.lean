module

public import SigmaModel.Statements.Exp.ProductStages
import SigmaModel.Proofs.Obs.Energy.BlockSites
import Mathlib.MeasureTheory.Integral.Prod

/-! # OpenedPatternIntegrals (L1446–L1469, L1483–L1487)

The finite selection fiber opens the product at fixed marks and old cover.
The incoming active-support condition handles malformed old keys, and the
bounded measurable integrands allow the finite sum under both integrals.
-/

public section

open MeasureTheory
open Classical

namespace SigmaModel
namespace ExpPatternIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
  (X : StepOn 𝕜 n G G')

private theorem edges_univ (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') :
    X.edges Finset.univ = Finset.univ := by
  have hs : X.sites Finset.univ = Finset.univ := by
    ext x
    obtain ⟨⟨Y, k⟩, hx⟩ := (ObsEnergy.blockSiteEquiv hg hc).surjective x
    rw [ObsEnergy.blockSiteEquiv_apply] at hx
    simp only [Finset.mem_univ, iff_true]
    change x ∈ Finset.univ.biUnion (fun Y => X.g.block.image (X.T.siteOf X.g X.T' Y))
    exact Finset.mem_biUnion.mpr
      ⟨Y, Finset.mem_univ _, Finset.mem_image.mpr ⟨k.val, k.property, hx⟩⟩
  rw [StepOn.edges, hs]
  ext e
  simp [Periods.bondsIn]

private theorem selection_data {m : Finset (Mark G G')}
    {Γ : Finset (Finset G × Finset (EdgeOf G))} {C : Finset (StepLabel G G')}
    (hC : C ∈ X.patternSelections m Γ) :
    X.ValidSel C ∧ StepOn.patternOf C = m ∧
      ∀ P J, .old P J ∈ C ↔ (P, J) ∈ Γ :=
  (Finset.mem_filter.mp hC).2

private theorem selection_good {m : Finset (Mark G G')}
    {Γ : Finset (Finset G × Finset (EdgeOf G))} {C : Finset (StepLabel G G')}
    {V : Config G' n} (hu : 0 < X.u')
    (hmarks : ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖)
    (hC : C ∈ X.patternSelections m Γ) : X.GoodOutput C V := by
  intro l hl f hf hm
  rw [(selection_data X hC).2.1] at hm
  have hshort : ‖X.T'.diff V f‖ ≤ X.u' := le_of_not_gt (fun h => hm ((hmarks f).2 h))
  exact hshort.trans_lt (by linarith)

private theorem active_eq {m : Finset (Mark G G')}
    {Γ : Finset (Finset G × Finset (EdgeOf G))} {C : Finset (StepLabel G G')}
    (he : X.edges Finset.univ = Finset.univ) (hC : C ∈ X.patternSelections m Γ) :
    (X.edges Finset.univ).filter (fun e => StepLabel.fineMark e true ∈ C) =
      Γ.biUnion Prod.snd := by
  obtain ⟨hv, _, ho⟩ := selection_data X hC
  ext e
  rw [he, Finset.mem_filter, Finset.mem_biUnion, hv.assigned]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨P, J, hPJ, heJ⟩
    exact ⟨(P, J), (ho P J).mp hPJ, heJ⟩
  · rintro ⟨⟨P, J⟩, hPJ, heJ⟩
    exact ⟨P, J, (ho P J).mpr hPJ, heJ⟩

private theorem pointwise_open (hOpen : OpenedProduct.Stmt)
    (he : X.edges Finset.univ = Finset.univ) (V : Config G' n)
    (m : Finset (Mark G G')) (Γ : Finset (Finset G × Finset (EdgeOf G)))
    (hΓ : Γ ∈ X.patternCovers m) (hsites : ∀ α ∈ Γ, X.T.sites α.2 ⊆ α.1)
    (A : G' → Option Lattice) (q : Config G n) :
    let s : StepState n G G' := ⟨Finset.univ, m, V, q⟩
    ((X.marked s (Γ.biUnion Prod.snd) A : ℝ) : 𝕜) *
        ((∏ α ∈ Γ, X.factor s (.old α.1 α.2)) * X.opened s) =
      ∑ C ∈ X.patternSelections m Γ, X.integrand Finset.univ C V A q := by
  dsimp only
  obtain ⟨hc, hm⟩ := (Finset.mem_filter.mp hΓ).2
  rw [← hOpen 𝕜 n G G' X ⟨Finset.univ, m, V, q⟩ Γ hc hsites hm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C hC
  change C ∈ X.patternSelections m Γ at hC
  unfold StepOn.integrand
  rw [(selection_data X hC).2.1, active_eq X he hC]

private theorem bad_cover_zero {m : Finset (Mark G G')}
    {Γ : Finset (Finset G × Finset (EdgeOf G))}
    {r : ℕ} {K δ κ : ℝ} (hR : X.IsRegular r K δ κ true)
    (hbad : ¬ ∀ α ∈ Γ, X.T.sites α.2 ⊆ α.1) (V : Config G' n) :
    X.openedPatternIntegral V m Γ =
      ∑ C ∈ X.patternSelections m Γ, X.weightIn Finset.univ C V := by
  push Not at hbad
  obtain ⟨⟨P, J⟩, hPJ, hbad⟩ := hbad
  have hK : ∀ q, X.K P J q = 0 := by
    intro q
    by_contra hne
    exact hbad (hR.cover.active P J q hne).2.1
  have hempty : X.patternSelections m Γ = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro C hC
    obtain ⟨hv, _, ho⟩ := selection_data X hC
    exact hbad (hv.old P J ((ho P J).mpr hPJ)).2
  rw [hempty, Finset.sum_empty]
  unfold StepOn.openedPatternIntegral
  apply Finset.sum_eq_zero
  intro σ hσ
  have hp : ∀ q, (∏ α ∈ Γ, X.factor ⟨Finset.univ, m, V, q⟩
      (.old α.1 α.2)) = 0 := by
    intro q
    apply Finset.prod_eq_zero hPJ
    simp [StepOn.factor, hK]
  simp [hp]

private theorem integral_sum_prod {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    (S : Finset ι) (f : ι → α × β → 𝕜)
    (hf : ∀ i ∈ S, Integrable (f i) (μ.prod ν)) :
    (∫ a, ∫ b, ∑ i ∈ S, f i (a, b) ∂ν ∂μ) =
      ∑ i ∈ S, ∫ a, ∫ b, f i (a, b) ∂ν ∂μ := by
  rw [← integral_prod (fun p => ∑ i ∈ S, f i p) (integrable_finsetSum S hf)]
  rw [integral_finsetSum S hf]
  exact Finset.sum_congr rfl fun i hi => integral_prod _ (hf i hi)

omit [Fintype G] in
private theorem weight_eq {V : Config G' n} {m : Finset (Mark G G')}
    {C : Finset (StepLabel G G')} (hp : StepOn.patternOf C = m)
    (hg : X.GoodOutput C V) :
    X.weightIn Finset.univ C V =
      ∑ σ : X.drawn Finset.univ m → Option X.g.block,
        ∫ η, ∫ Z, X.integrand Finset.univ C V (X.choice Finset.univ m σ)
          (X.sample Finset.univ m V η Z)
          ∂X.noise n Finset.univ m ∂productUnif (X.fixed Finset.univ m) n := by
  subst m
  simp [StepOn.weightIn, hg]

private theorem step_opening (hOpen : OpenedProduct.Stmt)
    {r : ℕ} {K δ κ : ℝ} (hR : X.IsRegular r K δ κ true) (hg : X.g.IsLawful)
    (hBound : ∀ (C : Finset (StepLabel G G')) (B : Finset G')
      (V : Config G' n) (A : G' → Option Lattice), X.ValidSel C →
      Bg.Polymer.supportUnion X.supp C ⊆ B → X.GoodOutput C V →
      Measurable (fun p : Config (X.fixed B (StepOn.patternOf C)) n ×
          (X.free B (StepOn.patternOf C) × Fin n → ℝ) =>
        X.integrand B C V A (X.sample B (StepOn.patternOf C) V p.1 p.2)) ∧
      ∃ K, ∀ q, ‖X.integrand B C V A q‖ ≤ K)
    (V : Config G' n) (m : Finset (Mark G G')) (Γ : Finset (Finset G × Finset (EdgeOf G)))
    (hu : 0 < X.u') (hΓ : Γ ∈ X.patternCovers m)
    (hmarks : ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖) :
    X.openedPatternIntegral V m Γ =
      ∑ C ∈ X.patternSelections m Γ, X.weightIn Finset.univ C V := by
  by_cases hs : ∀ α ∈ Γ, X.T.sites α.2 ⊆ α.1
  · let μ := productUnif (X.fixed Finset.univ m) n
    let ν := X.noise n Finset.univ m
    let : IsFiniteMeasure μ := by
      dsimp [μ, productUnif, sphUnif]
      infer_instance
    let : IsFiniteMeasure ν := by
      dsimp [ν, StepOn.noise, Bg.gaussianCoords]
      infer_instance
    let S := X.patternSelections m Γ
    let f (σ : X.drawn Finset.univ m → Option X.g.block) (C : Finset (StepLabel G G'))
        (p : Config (X.fixed Finset.univ m) n × (X.free Finset.univ m × Fin n → ℝ)) :=
      X.integrand Finset.univ C V (X.choice Finset.univ m σ)
        (X.sample Finset.univ m V p.1 p.2)
    have hf (σ) (C) (hC : C ∈ S) : Integrable (f σ C) (μ.prod ν) := by
      obtain ⟨hv, hp, _⟩ := selection_data X hC
      have hgC := selection_good X hu hmarks hC
      obtain ⟨hmeas, c, hc⟩ :=
        hBound C Finset.univ V (X.choice Finset.univ m σ) hv (Finset.subset_univ _) hgC
      rw [hp] at hmeas
      exact (integrable_const c).mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun p => hc (X.sample Finset.univ m V p.1 p.2))
    calc
      X.openedPatternIntegral V m Γ =
          ∑ σ, ∫ η, ∫ Z, ∑ C ∈ S, f σ C (η, Z) ∂ν ∂μ := by
        unfold StepOn.openedPatternIntegral
        apply Finset.sum_congr rfl
        intro σ _
        apply integral_congr_ae
        filter_upwards with η
        apply integral_congr_ae
        filter_upwards with Z
        exact pointwise_open X hOpen (edges_univ X hg hR.coarse) V m Γ hΓ hs _ _
      _ = ∑ σ, ∑ C ∈ S, ∫ η, ∫ Z, f σ C (η, Z) ∂ν ∂μ := by
        apply Finset.sum_congr rfl
        intro σ _
        exact integral_sum_prod S (f σ) (hf σ)
      _ = ∑ C ∈ S, ∑ σ, ∫ η, ∫ Z, f σ C (η, Z) ∂ν ∂μ := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro C hC
        exact (weight_eq X (selection_data X hC).2.1 (selection_good X hu hmarks hC)).symm
  · exact bad_cover_zero X hR hs V

end ExpPatternIntegrals

open ExpPatternIntegrals in
theorem OpenedPatternIntegrals.proof : OpenedPatternIntegrals.Stmt := by
  intro hOpen hBound n Cl hn hCl
  obtain ⟨power, L₀, P₀, h⟩ := hBound n Cl hn hCl
  refine ⟨power, L₀, P₀, fun L hL σ a => ?_⟩
  obtain ⟨W₀, hW₀, h⟩ := h L hL σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, h⟩ := h W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨K, hK, h⟩ := h Kc hKc
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨H₀, h⟩ := h P hP
  refine ⟨H₀, fun H hH k hk X₀ hData => ?_⟩
  intro 𝕜 _ G G' _ _ X r δ κ hEq hR _ _ V m Γ hu hΓ hmarks
  have hb := h H hH k hk X₀ hData 𝕜 G G' X r δ κ hEq hR
  have hg : X.g.IsLawful := by
    subst X₀
    obtain ⟨_, _, _, _, hker, _⟩ := hData.kernels
    exact hker.grid.lawful
  exact step_opening X hOpen hR hg hb V m Γ hu hΓ hmarks

end SigmaModel
