module

public import SigmaModel.Statements.Exp.AssemblyWeights
public import SigmaModel.Statements.Exp.ProductStages

/-!
# The free-spin integral of p.exp.product/identity (L1421–L1431, L1457–L1463, L1494–L1499)

The chart and Gaussian estimates apply at a common regular step. The tested-gas part of the
product identity is `StepOn.gas_eq_testedIntegrals`.
-/

@[expose] public section

namespace SigmaModel

open Bg.Polymer
open MeasureTheory

/-- Assemble the change to Gaussian noise from the chart and tangent identities. -/
theorem freeIntegral (hc : FreeChartIntegral.Stmt) (hg : FreeGaussianIntegral.Stmt) :
    FreeIntegral.Stmt := by
  intro n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  refine (ForDiskSteps.and hn₂ (hc n Cl hn hCl) (hg n Cl hn hCl) ?_ ?_).mono hn₂ ?_
  · intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hX hR h₁ h₂ h₃ h₄
    exact h₄
  · intro 𝕜 _ G G' _ _ X m m' K K' r δ κ hX hR h₁ h₂ h₃ h₄
    exact h₄
  · intro m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hData hR _ _ marks V Φ
    dsimp only
    intro hΦ hb ht hcap
    obtain ⟨hc, hg⟩ := h 𝕜 G G' X r δ κ hData hR
    exact (hc marks V Φ hΦ hb ht hcap).trans (hg marks V Φ hΦ hb ht hcap)

/-- Assemble the structural properties of primitive selections (L1471–L1487, L1500–L1507).
The factorisation is used on tested outputs. -/
theorem selectionsLocal (hT : SelectionTests.Stmt) (hC : WeightComponents.Stmt)
    (hL : WeightLocal.Stmt) (hI : WeightInvariant.Stmt) : SelectionsLocal.Stmt := by
  intro n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  have hc := hC n Cl hn hCl
  have hl := hL n Cl hn hCl
  have hi := hI n Cl hn hCl
  let trivialMono :
      ∀ Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
        StepOn 𝕜 n G G' → Prop,
        IsMonotoneForDiskSteps n (fun _ _ _ _ _ X => Q X) :=
    by
      intro Q 𝕜 i G G' j j' X m m' K K' r δ κ hX hR hm hK hKK h
      exact h
  refine ((hc.and hn₂ hl (trivialMono _) (trivialMono _)).and hn₂ hi
    ((trivialMono _).and (trivialMono _)) (trivialMono _)).mono hn₂ ?_
  intro m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hData hR
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hT 𝕜 n G G' X
  obtain ⟨⟨hp, hl⟩, hi⟩ := h 𝕜 G G' X r δ κ hData hR
  exact ⟨a1, a2, a3, a4, a5, a6, a7, hp, hl, fun C => (hi C).1, fun C => (hi C).2.1⟩

private theorem stepProperty_mono {n : ℕ}
    (Q : ∀ {𝕜 : Type} [RCLike 𝕜] {G G' : Type} [AddCommGroup G] [AddCommGroup G'],
      StepOn 𝕜 n G G' → Prop) :
    IsMonotoneForDiskSteps n (fun _ _ _ _ _ X => Q X) := by
  intro 𝕜 _ G G' _ _ X m m' K K' r δ κ _ _ _ _ _ h
  exact h

open Classical in
/-- Assemble the fixed-pattern Gaussian identity from the bounded test, the free-spin integral
and the pointwise comparison (L1494–L1499). -/
theorem patternGaussianIntegral (hTest : FixedPatternTestBound.Stmt)
    (hComparison : PatternGaussianComparison.Stmt) : PatternGaussianIntegral.Stmt := by
  intro hInput hSupport hReference hVolume hExponent hFree hCut n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  have ht := hTest hInput hSupport n Cl hn hCl
  have hc := hComparison hSupport hReference hVolume hExponent hCut n Cl hn hCl
  have hf := hFree n Cl hn hCl
  have h₁ := ht.and hn₂ hc (stepProperty_mono _) (stepProperty_mono _)
  refine (h₁.and hn₂ hf ((stepProperty_mono _).and (stepProperty_mono _))
    (stepProperty_mono _)).mono hn₂ ?_
  intro m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hData hR _ _ vol V marks Γ hΓ hmarks
  obtain ⟨⟨hTest, hCompare⟩, hFree⟩ := h 𝕜 G G' X r δ κ hData hR
  unfold StepOn.openedPatternIntegral
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  let A := X.choice Finset.univ marks σ
  let Φ := X.fixedPatternTest vol V marks Γ A
  have hChoice : ∀ Y k, A Y = some k → k ∈ X.g.block := by
    intro Y k hA
    unfold A StepOn.choice at hA
    split at hA
    · rename_i hY
      cases h : σ ⟨Y, hY⟩ with
      | none => simp [h] at hA
      | some t =>
        simp [h] at hA
        exact hA ▸ t.2
    · simp at hA
  obtain ⟨hΦ, hb, hcap⟩ := hTest vol V marks Γ A hΓ hmarks hChoice
  have hTested : X.IsTested ⟨Finset.univ, marks, V, fun x => X.parent V x⟩ Finset.univ :=
    fun f _ => hmarks f
  calc
    _ = ∫ q, Φ q * X.freeAffineFactor ⟨Finset.univ, marks, V, q⟩ ∂productUnif G n := by
      unfold StepOn.patternInput
      apply integral_congr_ae
      filter_upwards with q
      have hnz : X.freeAffineFactor ⟨Finset.univ, marks, V, q⟩ ≠ 0 := by
        simp [StepOn.freeAffineFactor]
      simp [Φ, A, StepOn.fixedPatternTest, hnz]
    _ = X.freeVolume Finset.univ marks *
        ∫ η, ∫ Z,
          X.freeNoiseIntegrand
            ⟨Finset.univ, marks, V, X.sample Finset.univ marks V η Z⟩ Φ
            ∂X.noise n Finset.univ marks ∂productUnif (X.fixed Finset.univ marks) n :=
      hFree marks V Φ hΦ hb hTested hcap
    _ = _ := by
      simp_rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with η
      apply integral_congr_ae
      filter_upwards with Z
      exact hCompare vol V marks Γ hΓ hmarks σ _

open Classical in
/-- The complete conditional assembly of p.exp.product/identity (L1480–L1486, L1494–L1507).
The only measure identities taken as inputs apply at a fixed pattern and old cover. -/
theorem productIdentity (hReady : ProductMarkReady.Stmt) (hMark : MarkExpansion.Stmt)
    (hSupport : FullProfileSupport.Stmt) (hReference : FreeReferenceWindows.Stmt)
    (hVolume : VolumeBookkeeping.Stmt) (hInput : InputDensityIntegrable.Stmt)
    (hExponent : ExponentIdentity.Stmt) (hFree : FreeIntegral.Stmt) (hCut : CutoffsOne.Stmt)
    (hDraw : PatternDrawReduction.Stmt) (hTest : FixedPatternTestBound.Stmt)
    (hComparison : PatternGaussianComparison.Stmt)
    (hOpened : OpenedProduct.Stmt) (hBounded : IntegrandBounded.Stmt)
    (hOpenedIntegral : OpenedPatternIntegrals.Stmt) (hRegroup : PatternRegroup.Stmt)
    (hRegion : RegionFree.Stmt) : ProductIdentity.Stmt := by
  intro n Cl hn hCl
  have hn₂ : 2 ≤ n := by omega
  have hr := hReady n Cl hn hCl
  have hd := hDraw hSupport n Cl hn hCl
  have hg := patternGaussianIntegral hTest hComparison hInput hSupport hReference hVolume
    hExponent hFree hCut n Cl hn hCl
  have ho := hOpenedIntegral hOpened hBounded n Cl hn hCl
  have hreg := hRegion n Cl hn hCl
  have h₁ := hr.and hn₂ hd (stepProperty_mono _) (stepProperty_mono _)
  have h₂ := h₁.and hn₂ hg ((stepProperty_mono _).and (stepProperty_mono _))
    (stepProperty_mono _)
  have h₃ := h₂.and hn₂ ho
    (((stepProperty_mono _).and (stepProperty_mono _)).and (stepProperty_mono _))
    (stepProperty_mono _)
  refine (h₃.and hn₂ hreg
    ((((stepProperty_mono _).and (stepProperty_mono _)).and (stepProperty_mono _)).and
      (stepProperty_mono _)) (stepProperty_mono _)).mono hn₂ ?_
  intro m K X₀ _ _ h 𝕜 _ G G' _ _ X r δ κ hData hR _ _ vol V
  obtain ⟨⟨⟨⟨⟨hg, hu, hu', hW, hguard⟩, hDraw⟩, hGaussian⟩, hOpen⟩, hRegion⟩ :=
    h 𝕜 G G' X r δ κ hData hR
  rw [hMark 𝕜 n G G' X Cl.A r K δ κ hn₂ hg hu hW hguard hR vol V]
  change _ = X.productPrefactor vol V * X.selections.gas X.T' X.u' V
  calc
    _ = ∑ m : Finset (Mark G G'),
        if ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖ then
          ∑ Γ ∈ X.patternCovers m, ∑ σ : G' → Option X.g.block,
            X.patternInput vol V m Γ (fun Y => (σ Y).map Subtype.val)
        else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs
      · exact Finset.sum_comm
      · simp
    _ = X.productPrefactor vol V * ∑ m : Finset (Mark G G'),
        if ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖ then
          ∑ Γ ∈ X.patternCovers m,
            ∑ C ∈ X.patternSelections m Γ, X.weightIn Finset.univ C V
        else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      by_cases ht : ∀ f, Sum.inr (Sum.inr f) ∈ m ↔ X.u' < ‖X.T'.diff V f‖
      · simp only [ite_eq_left ht, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro Γ hΓ
        rw [hDraw vol V m Γ ht, hGaussian vol V m Γ hΓ ht, hOpen V m Γ hu' hΓ ht, Finset.mul_sum]
      · simp only [ite_eq_right ht, mul_zero]
    _ = _ := by
      rw [hRegroup 𝕜 n G G' X V (fun C => X.weightIn Finset.univ C V)]
      unfold Selections.gas
      congr 1
      apply Finset.sum_congr rfl
      intro C hC
      exact hRegion C Finset.univ V (Finset.mem_filter.mp hC).2.1 (Finset.subset_univ _)

end SigmaModel

