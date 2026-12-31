module

public import SigmaModel.Statements.Stiff.ClockParts
public import SigmaModel.Proofs.Hist.RegularFactor.TrialRegular
public import SigmaModel.Proofs.Compact.Minimum.Chart

/-!
# Continuity of the trial output for ClockConditional (P2:L2481, L3009–3014)
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Hist
open SigmaModel.Pred SigmaModel.CompactMinimumTools

namespace SigmaModel.ClockConditional

variable {d : ℕ} {r : ClockRules d} {g : Grid}

private theorem one_mem_trialRange : (1 : ℝ) ∈ trialRange := by
  norm_num [trialRange]

/-- The undivided energy reads the logarithm with denominator equal to the incoming strength. -/
private theorem mul_output_eq (W : ConditionalData g d) {θ : ℝ} (hθ : θ ∈ trialRange) :
    (fun V => θ * W.output θ V) =
      fun V => -Real.log (g.regularFactor W.φ W.tests W.b W.incoming.U W.centres W.Z V) / W.b := by
  have hθ0 : θ ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hθ.1)
  funext V
  simp only [ConditionalData.output, Grid.nextEnergy, ← mul_div_assoc]
  exact mul_div_mul_left _ _ hθ0

/-- A system supplies continuity of the regular free-energy jets at constant configurations. -/
private theorem continuous_trial {P : PassConstants r.t.τ} {b : ℝ} {I : Incoming g (d+1)}
    {S : Config g.Y (d+1) → Config g.X (d+1)} {T : TrialSystem (r.input P g I S)}
    (hn : 3 ≤ d+1) (hφ : IsBump r.φ) (hg : g.Legal) (ht : r.t.Valid)
    (hC : 1 ≤ r.Cmove) (hc : 0 < r.cDrop) (hp : 0 < r.cPath)
    (hreg : StepRegular r.t.τ r.csp b r.M r.M' r.p I.U I.K)
    (hS : g.LocalCentres r.t.τ r.j S) (hT : r.System P.cm b (r.input P g I S) T)
    {W : ℝ → ConditionalData g d}
    (hW : ∀ θ ∈ trialRange, (W θ).φ = r.φ ∧ (W θ).tests = r.t ∧
      (W θ).b = b ∧ (W θ).incoming = I ∧ (W θ).centres = S ∧
      (W θ).Z = (T.stage r.φ r.t P.cm b θ).Z)
    (e : Sph (d+1)) (J : Fin 2 → g.Y) (v : Fin 2 → Amb (d+1)) :
    ContinuousOn (fun θ => jet (fun V => θ * (W θ).output θ V) (fun _ => e) J v) trialRange := by
  let : LinearOrder g.TestLabel := T.order
  have hτ : 0 < r.t.τ := ht.2.2.2.2.1
  have hCentre : ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun V x => (S V x : Amb (d+1)))) (ambientChart (chart r.t.τ)) := by
    apply contDiffOn_pi.mpr
    intro x
    have hx := (hS.2.2 x).mono (show ambientChart (chart r.t.τ) ⊆
        ambientChart (chart (4 * r.t.τ)) by
      rintro u ⟨hu, hchart⟩
      exact ⟨hu, fun bond => (hchart bond).trans_le (by linarith)⟩)
    exact hx.congr fun u hu => by rw [normalizedExtension_apply _ _ hu.choose,
      normalizedExtension_apply _ _ hu.choose]
  have h1 := (hT.stage 1 one_mem_trialRange).step
  have hm := h1.2.2.2.2.2.2.2.2.2.2.2.1
  have he : (fun _ : g.Y => e) ∈ chart r.t.τ := fun bond => by simpa [chord] using hτ
  have h := HistoryTrialRegular.proof (d+1) hn r.φ hφ r.t ht r.Cmove r.Pmove
    r.cDrop r.cPath hC hc hp g hg (T.baseData r.φ r.t P.cm b) T.ratios
    (fun θ hθ => (hT.stage θ hθ).rules) hT.continuous rfl I.U S r.t.τ (r.t.τ / 4)
    hτ (by positivity) (by linarith) hreg.1 hCentre hm _ he 2 J v
  refine h.2.congr fun θ hθ => ?_
  obtain ⟨hφW, htW, hbW, hIW, hSW, hZW⟩ := hW θ hθ
  simp only [mul_output_eq _ hθ, hφW, htW, hbW, hIW, hSW, hZW]
  rfl

/-- Assemble the trial, using the ratio-one data off the interval. -/
theorem trial_of_pointwise {P : PassConstants r.t.τ} {b Ch ch vh : ℝ}
    {I : Incoming g (d+1)} {S : Config g.Y (d+1) → Config g.X (d+1)}
    {T : TrialSystem (r.input P g I S)} (hn : 3 ≤ d+1) (hsize : r.Sizes)
    (hg : g.Legal) (ht : r.t.Valid) (hC : 1 ≤ r.Cmove) (hc : 0 < r.cDrop) (hp : 0 < r.cPath)
    (hreg : StepRegular r.t.τ r.csp b r.M r.M' r.p I.U I.K)
    (hS : g.LocalCentres r.t.τ r.j S) (hT : r.System P.cm b (r.input P g I S) T)
    (h : ∀ θ ∈ trialRange, ∃ W : ConditionalData g d,
      W.φ = r.φ ∧ W.tests = r.t ∧ W.b = b ∧ W.incoming = I ∧ W.centres = S ∧
      W.Z = (T.stage r.φ r.t P.cm b θ).Z ∧
      W.Input r.c r.B r.aPred r.csp r.M' r.p r.Cc r.ac Ch ch vh r.M r.Ader r.j) :
    ∃ W, r.Trial b I Ch ch vh (T.stage r.φ r.t P.cm b) W := by
  classical
  choose W hW using h
  let total (θ : ℝ) := if hθ : θ ∈ trialRange then W θ hθ else W 1 one_mem_trialRange
  have read (θ : ℝ) (hθ : θ ∈ trialRange) : total θ = W θ hθ := dite_eq_left hθ
  have data (θ : ℝ) (hθ : θ ∈ trialRange) :
      (total θ).φ = r.φ ∧ (total θ).tests = r.t ∧ (total θ).b = b ∧
      (total θ).incoming = I ∧ (total θ).centres = S ∧
      (total θ).Z = (T.stage r.φ r.t P.cm b θ).Z := by
    rw [read θ hθ]
    obtain ⟨hφ, ht, hb, hI, hS, hZ, -⟩ := hW θ hθ
    exact ⟨hφ, ht, hb, hI, hS, hZ⟩
  refine ⟨total, hT.stage, data, fun θ hθ => ?_, ?_⟩
  · rw [read θ hθ]
    exact (hW θ hθ).2.2.2.2.2.2
  · exact continuous_trial hn hsize.bump hg ht hC hc hp hreg hS hT data

end SigmaModel.ClockConditional


