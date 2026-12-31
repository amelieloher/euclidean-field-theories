module

public import SigmaModel.Defs.Tilt.Replay
import SigmaModel.Proofs.Tilt.Recorded.WordMass
import SigmaModel.Proofs.Tilt.ReplayAssembly.Draws

/-!
# The observation of a forward draw has the noise law

Support for `TiltProjectedCoupling` (P2:L5668–5675): the word of a full run has mass one at
every supported input, so the first marginal of a forward draw is the noise law.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.TiltProjectedCoupling

theorem lintegral_forwardDraw_obs {g : Grid} [LinearOrder g.TestLabel] {n : ℕ}
    {d : Hist.StepData g.X g.Y g.Y g.TestLabel n} {C c₀ cPath : ℝ} {P : ℕ} (hn : 3 ≤ n)
    (hg : g.Legal) (hd : Hist.RuleProperties d C P c₀ cPath) (hsm : Hist.RuleSmooth d C P)
    (φ : ℝ → ℝ) (t : Tests) (v : Config g.X n) [SFinite (g.noiseLaw φ t d.b v)]
    (hsup : ∀ᵐ w ∂g.noiseLaw φ t d.b v, (v,w) ∈ d.inputSupport)
    (f : Config g.Y n → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ o, f o.1 ∂forwardDraw d φ t v = ∫⁻ w, f w ∂g.noiseLaw φ t d.b v := by
  have : NeZero g.coarse := g.coarse_pos
  have : NeZero g.fine := g.fine_pos
  have hnorm := hd.normalized
  have : SFinite (wordReference (rules := d.rules) (budget := d.budget)) :=
    Tilt.ReplayAsm.sFinite_wordReference (d := d) hnorm
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Measure d.Word,
      ρ = wordReference.restrict {h : d.Word | h.Valid ∧ h.1.1 = Finset.univ} := ⟨_, rfl⟩
  have : SFinite ρ := by rw [hρ]; infer_instance
  have hmap : Measurable fun z : Config g.Y n × d.Word =>
      (((v, z.1), z.2) : Hist.State g.X g.Y n × d.Word) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hdens : Measurable fun z : Hist.State g.X g.Y n × d.Word =>
      ENNReal.ofReal (d.forwardDensity ∅ z.1 z.2) :=
    Tilt.ReplayAsm.measurable_forwardDensity (d := d) hnorm ∅
  have hfd : Measurable fun z : Config g.Y n × d.Word =>
      ENNReal.ofReal (d.forwardDensity ∅ (v,z.1) z.2) := by
    have h := Measurable.comp hdens hmap
    exact h
  have hfo : Measurable fun z : Config g.Y n × d.Word => f z.1 := hf.comp measurable_fst
  obtain ⟨F, hF⟩ : ∃ F : Config g.Y n × d.Word → ℝ≥0∞,
      F = fun z => ENNReal.ofReal (d.forwardDensity ∅ (v,z.1) z.2) := ⟨_, rfl⟩
  have hFm : Measurable F := by
    rw [hF]
    exact hfd
  have e : forwardDraw d φ t v = ((g.noiseLaw φ t d.b v).prod ρ).withDensity F := by
    rw [hρ, hF]
    unfold forwardDraw
    exact rfl
  have hmass : ∀ᵐ w ∂g.noiseLaw φ t d.b v, ∫⁻ h, F (w,h) ∂ρ = 1 := by
    filter_upwards [hsup] with w hw
    have := TiltRecordedReference.isProbability_wordDraw (d := d) hn hg.1 hd hsm hw
    have h1 : wordDraw d (v,w) = ρ.withDensity fun h => F (w,h) := by
      rw [hρ, hF]
      unfold wordDraw
      exact rfl
    have h2 := measure_univ (μ := wordDraw d (v,w))
    rwa [h1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
  have hFf : Measurable fun z : Config g.Y n × d.Word => F z * f z.1 := hFm.mul hfo
  rw [e, lintegral_withDensity_eq_lintegral_mul₀ hFm.aemeasurable hfo.aemeasurable]
  change (∫⁻ z, F z * f z.1 ∂(g.noiseLaw φ t d.b v).prod ρ) = _
  rw [lintegral_prod _ hFf.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hmass] with w hw
  have hsec : Measurable fun h : d.Word => F (w,h) := hFm.comp (measurable_prodMk_left (x := w))
  change (∫⁻ h, F (w,h) * f w ∂ρ) = f w
  rw [lintegral_mul_const _ hsec, hw, one_mul]

theorem measurable_noiseChord (g : Grid) (φ : ℝ → ℝ) {n : ℕ} (y : g.Y) (q : ℝ) {Z : Type*}
    [MeasurableSpace Z] (V : Z → Config g.X n) (W : Z → Config g.Y n) (hV : Measurable V)
    (hW : Measurable W) :
    Measurable fun z => ENNReal.ofReal (g.noiseChord φ (V z) (W z) y) ^ q := by
  have hm : Measurable fun z => g.mean φ (V z) y := by
    have hc : Continuous fun p : Config g.X n => g.mean φ p y := by
      unfold Grid.mean
      exact continuous_finsetSum _ fun x _ => (continuous_const (y := g.Q φ y x)).smul
        (continuous_subtype_val.comp (continuous_apply x))
    exact hc.measurable.comp hV
  have hw : Measurable fun z => (W z y : Amb n) :=
    measurable_subtype_coe.comp ((measurable_pi_apply y).comp hW)
  have h : Measurable fun z => g.noiseChord φ (V z) (W z) y := by
    unfold Grid.noiseChord hat
    exact (hw.sub (hm.norm.inv.smul hm)).norm
  exact h.ennreal_ofReal.pow_const q

/-- The noise chord of a drawn observation has the moments of the noise law. -/
theorem lintegral_forwardDraw_chord {g : Grid} [LinearOrder g.TestLabel] {n : ℕ}
    {d : Hist.StepData g.X g.Y g.Y g.TestLabel n} {C c₀ cPath : ℝ} {P : ℕ} (hn : 3 ≤ n)
    (hg : g.Legal) (hd : Hist.RuleProperties d C P c₀ cPath) (hsm : Hist.RuleSmooth d C P)
    (φ : ℝ → ℝ) (t : Tests) (v : Config g.X n) [SFinite (g.noiseLaw φ t d.b v)]
    (hsup : ∀ᵐ w ∂g.noiseLaw φ t d.b v, (v,w) ∈ d.inputSupport) (y : g.Y) (q : ℝ) :
    ∫⁻ o, ENNReal.ofReal (g.noiseChord φ v o.1 y) ^ q ∂forwardDraw d φ t v =
      ∫⁻ w, ENNReal.ofReal (g.noiseChord φ v w y) ^ q ∂g.noiseLaw φ t d.b v := by
  obtain ⟨f, hf⟩ : ∃ f : Config g.Y n → ℝ≥0∞,
      f = fun w => ENNReal.ofReal (g.noiseChord φ v w y) ^ q := ⟨_, rfl⟩
  have hfm : Measurable f := by
    rw [hf]
    exact measurable_noiseChord g φ y q (fun _ => v) (fun w => w) measurable_const measurable_id
  have h := lintegral_forwardDraw_obs hn hg hd hsm φ t v hsup f hfm
  simp only [hf] at h
  exact h

end SigmaModel.TiltProjectedCoupling
