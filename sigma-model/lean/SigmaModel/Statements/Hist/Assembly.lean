module

public import SigmaModel.Statements.Hist.Prefix
public import SigmaModel.Statements.Hist.Inverse
public import SigmaModel.Statements.Hist.Kernels
public import SigmaModel.Statements.Hist.Omissions
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Statements.Hist.Locality

/-!
# Section 5 assemblies (P2:L1920–1926, L2004–2016, L1895–1901)

Assemble the split statements at a single strength threshold. The final
omission comparison is applied to the literal terminal law and reverse kernel.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal NNReal ContDiff

namespace SigmaModel

theorem historyPrefixAssembly (hOrder : HistoryPrefixOrder.Stmt)
    (hEnds : HistoryPrefixEndpoints.Stmt) (hPath : HistoryPrefixPaths.Stmt) :
    HistoryPrefixResult.Stmt := by
  intro n hn C P c₀ cPath hC hc₀ hcPath
  obtain ⟨B₁, c₁, b₁, hB₁, hc₁, hb₁, hends⟩ := hEnds n hn C P c₀ cPath hC hc₀ hcPath
  obtain ⟨B₂, c₂, b₂, hB₂, hc₂, hb₂, hpath⟩ := hPath n hn C P c₀ cPath hC hc₀ hcPath
  refine ⟨max B₁ B₂, min c₁ c₂, max b₁ b₂, hB₁.trans_le (le_max_left _ _),
    lt_min hc₁ hc₂, hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR instR X Y J instX instY decX decY instJ ordJ d hb hd hs
  have hb1 : b₁ ≤ d.b := (le_max_left _ _).trans hb
  have hb2 : b₂ ≤ d.b := (le_max_right _ _).trans hb
  have hbpos : 0 ≤ d.b := by linarith
  obtain ⟨o, ho, he, hp, hmp, hsupport⟩ := hOrder n hn C P c₀ cPath hC hc₀ hcPath R hR
    X Y J d hd hs
  refine ⟨o, ho, he, hp, hmp, hsupport, ?_⟩
  intro U hU hrun F t ht j
  constructor
  · obtain ⟨k, η, a, Dminus, Dplus, hη, ha, hdom⟩ :=
      hends R hR X Y J d hb1 hd hs o ho he hp U hU hrun F t ht j
    refine ⟨k, η, a, Dminus, Dplus, hη, ha.trans ?_, hdom⟩
    apply mul_le_mul (le_max_left _ _) _ (Real.exp_nonneg _)
      ((le_of_lt hB₁).trans (le_max_left _ _))
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hbpos
    have hmul' := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg (t - 1))
    linarith
  · intro hflag s hs0 hs1
    obtain ⟨k, η, a, D, hη, ha, hdom⟩ :=
      hpath R hR X Y J d hb2 hd hs hflag o ho he hmp U hU hrun F t ht j s hs0 hs1
    refine ⟨k, η, a, D, hη, ha.trans ?_, hdom⟩
    apply mul_le_mul (le_max_right _ _) _ (Real.exp_nonneg _)
      ((le_of_lt hB₂).trans (le_max_right _ _))
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hbpos
    have ht' := mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg (t - 1))
    have hs' := mul_le_mul_of_nonneg_right hmul (sq_nonneg s)
    linarith

theorem historyInverseAssembly (hExist : HistoryInverseExists.Stmt)
    (hEnergy : HistoryInverseEnergy.Stmt) (hScore : HistoryScoreCovariance.Stmt) :
    HistoryInverseResult.Stmt := by
  intro n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨b₁, hb₁, he⟩ := hExist n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨b₂, hb₂, hd⟩ := hEnergy n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨B, c, b₃, hB, hc, hb₃, hs⟩ :=
    hScore n hn α hα C P c₀ cPath sStar hC hc₀ hcPath
  refine ⟨B, c, max b₁ (max b₂ b₃), hB, hc, hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR instR X Y J instX instY decX decY instJ ordJ d hb hRules hSmooth hIncoming
  have hb1 : b₁ ≤ d.b := (le_max_left _ _).trans hb
  have hb2 : b₂ ≤ d.b := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hb3 : b₃ ≤ d.b := (le_max_right _ _).trans ((le_max_right _ _).trans hb)
  intro E hE r hr F hF hbounded
  refine ⟨(he R hR X Y J d hb1 hRules hSmooth hIncoming E hE).1 r hr F hF hbounded,
    ?_, ?_⟩
  · intro G hG
    exact hd R hR X Y J d hb2 hRules hSmooth hIncoming E hE r hr F G hF hbounded hG
  · intro z v hv u hu hu'
    exact hs R hR X Y J d hb3 hRules hSmooth hIncoming E hE r hr z v hv u hu hu' F hF hbounded


/-- Apply the marked omission estimate to the terminal laws of Definition
4.3, including their retained conditional histories (P2:L1900–1901). -/
theorem historyTerminalOmissionAssembly (hKernel : HistoryTerminalKernel.Stmt)
    (hOmit : HistoryFinalOmission.Stmt) :
    ∀ n : ℕ, 3 ≤ n → ∀ t : Tests,
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ), 1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ (B : ℝ) (Q : ℕ) (b₀ : ℝ), 0 < B ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R] [LinearOrder (Bond R)],
      CutoffGuards (R := R) (n := n) t →
    ∀ d : StepData (Site R R) Empty (Site R R) (Bond R) n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P →
    ∀ (U : Config (Site R R) n → ℝ) (a₂ : ℝ) (f : PassProfile 1 2),
      TerminalStep d t U a₂ f →
    ∀ D : Finset (Bond R),
      let μ := terminalLaw t d.b U (fun q => d.Z ∅ (spinState q))
        (fun e q => terminalPass t.mesh 8 a₂ f q e) D
      let ν := μ.bind (fun q => (d.weights ∅).joint (spinState q))
      (∀ G : State (Site R R) Empty n × d.Collection → ℝ≥0∞, Measurable G →
        (∫⁻ z, G z ∂ν) ≤ ENNReal.ofReal (logarithmic B Q d.b ^ D.card) *
          ⨆ F : Finset (Bond R × ℕ), ∫⁻ z, G (z.2.finish z.1) ∂d.runLaw F) ∧
      d.restoredFine ν ≤ ENNReal.ofReal (logarithmic B Q d.b ^ D.card) •
        compactLaw t d.b U ∧
      (D = ∅ → ν = (d.runLaw ∅).map (fun z => z.2.finish z.1) ∧
        d.restoredFine ν = compactLaw t d.b U) := by
  intro n hn t C P c₀ cPath hC hc₀ hcPath
  obtain ⟨B, Q, b₀, hB, hb₀, ho⟩ := hOmit n hn C P c₀ cPath hC hc₀ hcPath
  refine ⟨B, Q, b₀, hB, hb₀, ?_⟩
  intro R hR instR instJ ht d hb hd hs U a₂ f hf D
  obtain ⟨hinput, _, _, hkernel⟩ :=
    hKernel n hn t C P c₀ cPath hC hc₀ hcPath R hR ht d hd hs U a₂ f hf
  dsimp at hkernel ⊢
  rw [hkernel D, ← hinput]
  exact ho R hR (Site R R) Empty (Bond R) d hb hd hs D


/-- The observation experiment and the literal Compact reverse draw give
the same marked joint law, including its entire reconstructed input. -/
theorem historyObservationAssembly (hJoint : HistoryJointLaw.Stmt)
    (hKernel : HistoryObservationKernel.Stmt) :
    ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ t : Tests, ∀ (C : ℝ) (Q : ℕ) (c₀ cPath : ℝ),
      1 ≤ C → 0 < c₀ → 0 < cPath →
    ∀ g : Grid, g.Legal → ∀ [LinearOrder g.TestLabel],
      CutoffGuards (R := g.fine) (n := n) t → CutoffGuards (R := g.coarse) (n := n) t →
    ∀ d : StepData g.X g.Y g.Y g.TestLabel n,
      RuleProperties d C Q c₀ cPath → RuleSmooth d C Q →
    ∀ (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
      (θ : ℝ) (a : Allocation g), 1 / 2 ≤ θ → θ ≤ 2 →
      ObservationStep g d φ t U S θ a →
      ContDiffOn ℝ ∞ (normalizedExtension (fun V x => (S V x : Amb n)))
        (ambientChart (chart t.τ)) →
    let μ := compactLaw t (d.b * θ) (g.nextEnergy φ t d.b (d.b * θ) U S (d.Z ∅))
    let ν := μ.bind (g.reverseJoint φ t d.b U S (d.weights ∅))
    (d.runLaw ∅).map (fun z => z.2.finish z.1) = ν ∧
    ν.map (fun z => z.1.2) = μ ∧
    ν.map (fun z => Collection.undo z.2 z.1) = d.input := by
  intro n hn φ hφ t C Q c₀ cPath hC hc₀ hcPath g hg instJ ht ht' d hd hs U S θ a hθ hθ' hw hS
  obtain ⟨_, _, _, _, _, hout, hjoint, _⟩ :=
    hKernel n hn φ hφ t C Q c₀ cPath hC hc₀ hcPath g hg ht ht' d hd hs U S θ a hθ hθ' hw hS
  obtain ⟨hforward, _, hinput, _⟩ :=
    hJoint n hn C Q c₀ cPath hC hc₀ hcPath g.coarse hg.1 g.X g.Y g.TestLabel d hd hs
  dsimp at hjoint hout ⊢
  rw [← hjoint]
  exact ⟨hforward, hout, hinput⟩


/-- The two same-grid locality bounds have a common rate depending only on
the incoming rate. Matched increments have their separate typed interface. -/
theorem historyLocalAssembly (hCov : HistoryLocalCovariance.Stmt)
    (hAgree : HistoryLocalAgreement.Stmt) :
    ∀ α : ℝ, 0 < α → ∃ v : ℝ, 0 < v ∧
    ∀ n : ℕ, 3 ≤ n →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (sStar : ℕ),
      1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ B c b₀ : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R],
    ∀ (X Y J : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      [Fintype J] [LinearOrder J],
    ∀ d : StepData X Y (Site R R) J n, b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → Incoming d C P α sStar →
    (∀ E : Set d.Word, MeasurableSet E → ∀ r ∈ d.chart,
      ∀ A D : Finset (Site R R), A.Nonempty → D.Nonempty →
      ∀ F G : d.Collection → ℂ, localTest d A F → localTest d D G →
        (∀ γ, ‖F γ‖ ≤ 1) → (∀ γ, ‖G γ‖ ≤ 1) →
        ‖histCov (d.π E r) F G‖ ≤
          B * A.card * Real.exp (-c * d.b - v * setDistance A D)) ∧
    (∀ E E' : Set d.Word, MeasurableSet E → MeasurableSet E' →
      ∀ r ∈ d.chart, ∀ r' ∈ d.chart, ∀ (A : Finset (Site R R)) (l : ℕ), A.Nonempty →
        d.Agree (Compact.neighbourhood A l) r r' →
        (∀ g : d.Word, g.sites ⊆ Compact.neighbourhood A l → (g ∈ E ↔ g ∈ E')) →
      ∀ F : d.Collection → ℂ, localTest d A F → (∀ γ, ‖F γ‖ ≤ 1) →
        ‖(∫ γ, F γ ∂d.π E r) - ∫ γ, F γ ∂d.π E' r'‖ ≤
          B * A.card * Real.exp (-c * d.b - v * l)) := by
  intro α hα
  obtain ⟨v₁, hv₁, hc⟩ := hCov α hα
  obtain ⟨v₂, hv₂, ha⟩ := hAgree α hα
  refine ⟨min v₁ v₂, lt_min hv₁ hv₂, ?_⟩
  intro n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨B₁, c₁, b₁, hB₁, hc₁, hb₁, hcov⟩ := hc n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨B₂, c₂, b₂, hB₂, hc₂, hb₂, hagr⟩ := ha n hn C P c₀ cPath sStar hC hc₀ hcPath
  refine ⟨max B₁ B₂, min c₁ c₂, max b₁ b₂, hB₁.trans_le (le_max_left _ _),
    lt_min hc₁ hc₂, hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR instR X Y J instX instY decX decY instJ ordJ d hb hd hs hi
  have hb1 : b₁ ≤ d.b := (le_max_left _ _).trans hb
  have hb2 : b₂ ≤ d.b := (le_max_right _ _).trans hb
  have hbpos : 0 ≤ d.b := by linarith
  constructor
  · intro E hE r hr A D hA hD F G hF hG hF' hG'
    refine (hcov R hR X Y J d hb1 hd hs hi E hE r hr A D hA hD F G hF hG hF' hG').trans ?_
    gcongr <;> first | exact le_max_left _ _ | exact min_le_left _ _
  · intro E E' hE hE' r hr r' hr' A l hA hmatch hex F hF hF'
    refine (hagr R hR X Y J d hb2 hd hs hi E E' hE hE' r hr r' hr' A l hA
      hmatch hex F hF hF').trans ?_
    gcongr <;> first | exact le_max_right _ _ | exact min_le_right _ _

end SigmaModel



