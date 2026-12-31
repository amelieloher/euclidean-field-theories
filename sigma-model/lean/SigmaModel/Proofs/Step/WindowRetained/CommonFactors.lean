module

public import SigmaModel.Proofs.Step.WindowRetained.GatherIntegral
public import SigmaModel.Proofs.Step.WindowRetained.FactorIndependence

/-! Integrability and independence of every retained ordinary factor from the
regional integrand bound, LowWindowRetainedBound, L2012–L2024. -/

public section

namespace SigmaModel.WindowRetained

open Classical MeasureTheory Finset Bg.Polymer

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G') (B : Finset G') (V : Config G' n)

/-- The pointwise conclusion of IntegrandBounded for a common region. -/
structure RegionIntegrandBound : Prop where
  bounded : ∀ (C : Finset (StepLabel G G')), X.ValidSel C → supportUnion X.supp C ⊆ B →
    X.GoodOutput C V →
      Measurable (fun p : Config (X.fixed B (StepOn.patternOf C)) n ×
          (X.free B (StepOn.patternOf C) × Fin n → ℝ) =>
        X.integrand B C V (fun _ => none) (X.sample B (StepOn.patternOf C) V p.1 p.2)) ∧
      ∃ K, ∀ q, ‖X.integrand B C V (fun _ => none) q‖ ≤ K

/-- Every retained ordinary singleton is measurable and bounded in the common law.
This only uses tested output chords inside its support. -/
theorem ordinary_factor_bound (h : RegionIntegrandBound X B V)
    (P : Finset G') (hP : P ⊆ B)
    (hV : ∀ e ∈ X.T'.bondsIn P, ‖X.T'.diff V e‖ < 4 * X.u')
    (k : TermKind) (o : G') (R : Finset G') (j : Fin 3)
    (hs : X.supp (.term k o R j) ⊆ P) :
    Measurable (fun z : X.free B ∅ × Fin n → ℝ =>
      X.factor (X.calmState B V z) (.term k o R j)) ∧
      ∃ K, 0 ≤ K ∧ ∀ z : X.free B ∅ × Fin n → ℝ,
        ‖X.factor (X.calmState B V z) (.term k o R j)‖ ≤ K := by
  let l : StepLabel G G' := .term k o R j
  let C : Finset (StepLabel G G') := {l}
  have hmarks : StepOn.patternOf C = ∅ := by simp [C,l,StepOn.patternOf,StepLabel.marks]
  have hsup : supportUnion X.supp C ⊆ B := by simpa [C,l,supportUnion] using hs.trans hP
  have hgood : X.GoodOutput C V := by
    intro a ha e he _
    have hal : a = l := mem_singleton.mp ha
    subst a
    apply hV e
    simp only [Periods.bondsIn,mem_filter,mem_product] at he ⊢
    exact ⟨⟨hs he.1.1,he.1.2⟩,hs he.2⟩
  obtain ⟨hm,K,hK⟩ := h.bounded C (base_term_single X k o R j).2.1 hsup hgood
  refine ⟨measurable_ordinary_factor X B V k o R j hm, max 0 K, le_max_left _ _,?_⟩
  intro z
  have he : X.integrand B C V (fun _ => none) (X.calmState B V z).q =
      X.factor (X.calmState B V z) l := by
    unfold StepOn.integrand
    simp only [hmarks]
    rw [MarkedJets.marked_empty X _ _ _ rfl]
    simp [C,StepOn.calmState]
  rw [← he]
  exact (hK _).trans (le_max_right _ _)

/-- A common region's retained labels and products are integrable, and disjoint
order-two labels have zero covariance. -/
theorem common_retained_factors {P : Finset G'} (hP : P ⊆ B)
    (hV : ∀ e ∈ X.T'.bondsIn P, ‖X.T'.diff V e‖ < 4 * X.u')
    (h : RegionIntegrandBound X B V) (hPSD : (X.matC B ∅).PosSemidef)
    (hScales : ExpRegion.ReadScales X.toStepData) (hc : X.T.IsCoarse X.g X.T')
    {r : ℕ} {δ κ : ℝ} (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hK : X.K.IsRegular X.T X.M X.u 32 κ)
    (L : Finset (StepLabel G G')) (hL : ∀ a ∈ L, a.order < 6 ∧ X.supp a ⊆ P) :
    (∀ a ∈ L, Integrable (fun z => X.factor (X.calmState B V z) a) (X.noise n B ∅)) ∧
    (∀ a ∈ L, ∀ b ∈ L, Integrable
      (fun z => X.factor (X.calmState B V z) a * X.factor (X.calmState B V z) b)
        (X.noise n B ∅)) ∧
    (∀ a ∈ L, a.order = 2 → ∀ b ∈ L, b.order = 2 → Disjoint (X.supp a) (X.supp b) →
      factorJoint X B V a b = factorMean X B V a * factorMean X B V b) := by
  let μ := X.noise n B ∅
  let : IsProbabilityMeasure μ := by unfold μ StepOn.noise Bg.gaussianCoords; infer_instance
  have hbound (a : StepLabel G G') (ha : a ∈ L) :
      Measurable (fun z : X.free B ∅ × Fin n → ℝ =>
        X.factor (X.calmState B V z) a) ∧
      ∃ K, 0 ≤ K ∧ ∀ z : X.free B ∅ × Fin n → ℝ,
        ‖X.factor (X.calmState B V z) a‖ ≤ K := by
    have ⟨ho,hs⟩ := hL a ha
    cases a with
    | term k o R j => exact ordinary_factor_bound X B V h P hP hV k o R j hs
    | _ => simp [StepLabel.order] at ho
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨hm,K,_,hK⟩ := hbound a ha
    exact (integrable_const K).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall hK)
  · intro a ha b hb
    obtain ⟨hma,Ka,hKa,ha'⟩ := hbound a ha
    obtain ⟨hmb,Kb,hKb,hb'⟩ := hbound b hb
    apply (integrable_const (Ka * Kb)).mono' (hma.mul hmb).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      simp only [Pi.mul_apply, norm_mul]
      exact mul_le_mul (ha' z) (hb' z) (norm_nonneg _) hKa
  · intro a ha hoa b hb hob hd
    have hsa := (hL a ha).2.trans hP
    have hsb := (hL b hb).2.trans hP
    have hma := (hbound a ha).1
    have hmb := (hbound b hb).1
    obtain ⟨k,o,R,rfl,_⟩ := order_two_label a hoa
    obtain ⟨l,p,S,rfl,_⟩ := order_two_label b hob
    exact ordinary_factor_independence hScales hc hF hK B V hPSD k l o p R S 0 0
      hsa hsb hd hma hmb

end SigmaModel.WindowRetained
