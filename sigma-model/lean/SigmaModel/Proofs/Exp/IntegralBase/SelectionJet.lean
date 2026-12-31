module

public import SigmaModel.Proofs.Exp.IntegralBase.SelectionTransfer
public import SigmaModel.Proofs.Exp.IntegralBase.ChoiceIntegral
public import SigmaModel.Proofs.Exp.IntegralBase.AnchoredIntegral
public import SigmaModel.Proofs.Exp.IntegralBase.IntegrandMeas
public import SigmaModel.Proofs.Exp.IntegralBase.OuterLocal

/-! The unanchored selection jet from the localized density estimates, L1487–L1514. -/

public section

namespace SigmaModel.IntegralBase

open Classical Filter MeasureTheory
open scoped Matrix

theorem selection_jet {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G') [NeZero n]
    {r : ℕ} (hr : r ≤ 8) {δ κ : ℝ} (hregF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (hregK : X.K.IsRegular X.T X.M X.u 32 κ)
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (havg : X.O.avg = X.g.avg)
    (hM : 2 * (cutRange X.M : ℝ) + X.g.side + 1 ≤ X.M)
    (hR' : 0 < X.S.rStar) (hu : 0 < X.u) (hmask : X.S.rStar * Real.log (2 / X.u) + 1 ≤ X.M)
    (hsym : X.sym = Finset.univ ∨ X.sym = turnCodes)
    (hKc' : 0 < X.Kc) (hW' : 0 < X.W) (hu' : 0 < X.u') (hu'' : X.u' ≤ 2)
    (hside : X.g.side ≤ X.M) (hbig : 1 ≤ X.big)
    (md mf : ℕ) (D C₀ Cd Cm Cf : ℝ) (hD : 1 ≤ D) (hC₀' : 1 ≤ C₀)
    (hCd : 1 ≤ Cd) (hCf : 1 ≤ Cf)
    (hcut' : ∀ s, CutoffJets X s D)
    (hpow : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : E → 𝕜) (x : E) (p : Fin 3) (v d : ℝ), 0 ≤ v → v ≤ 1 → 0 ≤ d →
      ContDiffAt ℝ r f x →
      (∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ v * d ^ j) →
      ContDiffAt ℝ r (StepOn.powerPart p ∘ f) x ∧
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (StepOn.powerPart p ∘ f) x‖ ≤
        (C₀ * v ^ (p.val+1)) * (4*d)^j)
    (w : TermKind → G' → Finset G' → ℝ) (hw : ∀ κ, X.KindBound r κ (w κ))
    (hw' : ∀ κ o P, w κ o P ≤ 1)
    (N : Finset G → Finset (EdgeOf G) → ℝ) (hN : ∀ P J, 0 ≤ N P J)
    (hN' : ∀ P J q, ‖X.K P J q‖ ≤ N P J)
    (hTransfer : MarginalTransfer X (r := r) md Cd)
    (hMarked : MarkForSelection X Cm) (hFailure : FailureForSelection X md mf Cf)
    (Hl' : ∀ C, X.ValidSel C → DependsOn (X.selections.weight C) (X.selections.support C : Set G'))
    (Hi' : ∀ C B V A, X.ValidSel C → X.selections.support C ⊆ B → X.GoodOutput C V →
      Measurable (fun p : Config (X.fixed B (StepOn.patternOf C)) n ×
        (X.free B (StepOn.patternOf C) × Fin n → ℝ) =>
          X.integrand B C V A (X.sample B (StepOn.patternOf C) V p.1 p.2)))
    (C : Finset (StepLabel G G')) (hbase : X.selections.IsBase C) :
    ∀ V, (∀ f ∈ X.selections.graph X.T' C, ‖X.T'.diff V f‖ < 4*X.u') →
      JetAt r X.u' (X.selections.weight C) V (unanchoredAmplitude X C md mf D C₀ Cd Cm Cf w N) := by
  let B := X.selections.support C
  let m := StepOn.patternOf C
  let I := readSites X B C
  let N₀ := unanchoredAmplitude X C md mf D C₀ Cd Cm Cf w N
  intro V hV
  have hB (l : StepLabel G G') (hl : l ∈ C) : X.supp l ⊆ B :=
    fun x hx => Finset.mem_biUnion.mpr ⟨l,hl,hx⟩
  obtain ⟨a,b,ha,hab,hb,haV⟩ := choose_guard X.T' (X.selections.graph X.T' C) V X.u' hu' hV
  let Good := fun W : Config G' n =>
    ∀ e ∈ X.selections.graph X.T' C, ‖X.T'.diff W e‖^2 < a
  have goodShort (W : Config G' n) (hW : Good W) :
      ∀ e ∈ X.selections.graph X.T' C, ‖X.T'.diff W e‖ < 4*X.u' :=
    fun e he => (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
      ((hW e he).trans (hab.trans hb))
  have goodGerm (j : ℕ) (A : Fin j → G' → Skew n) :
      ∀ᶠ z in nhds 0, Good (rotateSpins A z V) :=
    graph_short_germ X.T' (X.selections.graph X.T' C) V A a haV
  have hweightLocal : DependsOn (X.selections.weight C) (B : Set G') := Hl' C hbase.2.1
  let choices := X.drawn B m → Option X.g.block
  let f := fun (σ : choices) (W : Config G' n) =>
    ∫ η, marginal X C V (X.choice B m σ) a b η W ∂productUnif (X.fixed B m) n
  let U := Cd*(X.big+I.card)^md *
    (momentAmplitude X C D Cm C₀ w N *
      (Cf*(1+(I.card:ℝ))^mf * Real.exp (-X.p^2/Cf * (failures C).card)))
  have hU₀ : 0 ≤ U := by
    have hp : 0 ≤ ∏ l ∈ C, bareEnvelope C₀ w N l :=
      Finset.prod_nonneg fun l _ => bareEnvelope_nonneg (zero_le_one.trans hC₀')
        (fun κ => (hw κ).nonneg) hN l
    dsimp [U,momentAmplitude,jetScale,markedAmplitude]
    positivity
  have hdraw (σ : choices) : JetAt r X.u' (f σ) V U := by
    let A := X.choice B m σ
    have hA := choice_mem X C σ
    have hmark (W : Config G' n) (q : Config G n)
        (hW : ∀ f ∈ X.selections.graph X.T' C, ‖X.T'.diff W f‖ < 4*X.u') :
        JetAt 8 X.u' (fun W' => X.marked ⟨B,m,W',q⟩ (fixedAct X C) A) W
          (markedAmplitude X C Cm) := by
      exact hMarked C hbase A hA W q hW
    have hloc : ∀ W, DependsOn (X.integrand B C W A) ((I ∪ X.fixed B m : Finset G) : Set G) :=
      fun W => integrand_input_local X hg hc havg hM hR' hu hmask hsym
        hregF hregK B C hB A hA W
    let q₀ : Config G n := X.parent V
    let Ψ := localIntegrand X C V A a b
    have hΨmeas := localIntegrand_measurable X C V A a b hab hu hKc' hW' hregF hregK q₀
    have hΨout (q : Config G n) := localIntegrand_output_local X C V A a b q
    have hΨin (W : Config G' n) := localIntegrand_input_local X C V A a b hloc W
    have hΨsmall (W : Config G' n) (q : Config G n) (h : Ψ W q ≠ 0) :=
      localIntegrand_small X C V A a b hu hKc' hg hc W q h
    have hΨsmooth (W : Config G' n) (q : Config G n) (j : ℕ) (A' : Fin j → G' → Skew n) :=
      localPull_smooth X C V A a b hbase hg hc havg hM hR' hu hmask hsym
        hregF hregK hcut' hw hKc' hr hA hmark hab (ha.trans hab) hb hu' W q A'
    obtain ⟨Cbound,hCbound⟩ := localPull_uniform X C V A a b hbase hg hc havg hM hR' hu
      hmask hsym hregF hregK hcut' hw hKc' hW' hr hA hmark
      hC₀' hpow hw' hN hN' hab (ha.trans hab) hb hu' hu''
    have hI₀ : physicalSites X B C ⊆ I := physical_subset_read X B C
    have hI : I ⊆ X.free B m := read_subset_free X B C
    have hfW (W : Config G' n) (hW : Good W) :
        X.GoodOutput C W := X.goodOutput_of_shortGraph (goodShort W hW)
    have hDJ (W : Config G' n) (hW : Good W) (η : Config (X.fixed B m) n) :
        JetAt r X.u' (marginal X C V A a b η) W U := by
      have hgood := readSite_good X hg hc hside C W (hfW W hW)
      have htests : LocalTests X C V A a b r :=
        ⟨hΨout,hΨmeas,hΨin,hΨsmall,hΨsmooth,⟨Cbound,hCbound⟩⟩
      let Φ := majorant X C W η D Cm C₀ w N
      have hdom (Z : X.free B m × Fin n → ℝ) (j : ℕ) (hj : j ≤ r)
          (A' : Fin j → G' → Skew n) (hA' : UnitDirections X A') :=
        localPull_at_short X C V A a b hbase hg hc havg hM hR' hu hmask hsym hregF hregK
          hcut' hw hKc' hW' hr hA hmark hC₀' hpow hw' hN hN' W hab (goodShort W hW) hW hu'
          (X.sample B m W η Z) hj A' hA'
      have hΦ (Z : X.free B m × Fin n → ℝ) (j : ℕ) (hj : j ≤ r)
          (A' : Fin j → G' → Skew n) (hA' : UnitDirections X A') :
          ‖iteratedFDeriv ℝ j (localPull X C V A a b A' W (X.sample B m W η Z)) 0
            (fun i => Pi.single i 1)‖ ≤ Φ Z := by
        refine (hdom Z j hj A' hA').trans_eq ?_
        rw [show Φ Z = _ from majorant_eq X C W η D Cm C₀ w N Z]
        congr 1
        congr 1
        apply Finset.prod_congr rfl
        exact fun l hl => envelope_freeze X C V W (X.sample B m W η Z) C₀ w N l hl
      have hFails := hFailure C hbase W (goodShort W hW) η

      let M := Cf * (1+(I.card : ℝ))^mf * Real.exp (-X.p^2/Cf*(failures C).card)
      have hMF := majorant_moment X C W η D Cm C₀ (zero_le_one.trans hC₀') hD w
        (fun κ => (hw κ).nonneg) N hN md M (by dsimp [M]; positivity) hFails.1 hFails.2
      have H := hTransfer C V A a b htests W η hgood D Cm C₀ w N hΦ hMF.1

      exact ⟨H.1,fun j hj A' hA' => (H.2 j hj A' hA').trans
        (mul_le_mul_of_nonneg_left hMF.2 (by positivity [hbig]))⟩
    have : IsProbabilityMeasure (X.noise n B m) := by
      unfold StepOn.noise Bg.gaussianCoords
      exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    have : IsProbabilityMeasure (sphUnif n) :=
      isProbabilityMeasure_sphUnif (Nat.pos_of_ne_zero (NeZero.ne n))
    have : IsProbabilityMeasure (productUnif (X.fixed B m) n) := by
      unfold productUnif
      infer_instance
    have hDJmeas (W : Config G' n) (hW : Good W) : Measurable fun η =>
        marginal X C V A a b η W := marginal_measurable_eta X C V A a b hg hc hloc W
      (Hi' C B (freezeConfig B V W) A hbase.2.1 (Finset.Subset.refl _)
        (freeze_good X C V W (hfW W hW)))
    exact integral_jet_local (productUnif (X.fixed B m) n) X.u' U hu' hU₀ B V
      (fun η W => marginal X C V A a b η W) Good goodGerm hDJ hDJmeas
      (fun η => marginal_local X C V A a b hg hc hloc η)
  have hl' (σ : choices) W : DependsOn (X.integrand B C W (X.choice B m σ))
      ((readSites X B C ∪ X.fixed B m : Finset G) : Set G) :=
    integrand_input_local X hg hc havg hM hR' hu hmask hsym hregF
      hregK B C hB _ (choice_mem X C σ) W
  have H := weight_from_marginals X C V hg hc hweightLocal hl' hab hb hu' haV r hdraw
  simpa [N₀,unanchoredAmplitude,U,mul_comm] using H

end SigmaModel.IntegralBase
