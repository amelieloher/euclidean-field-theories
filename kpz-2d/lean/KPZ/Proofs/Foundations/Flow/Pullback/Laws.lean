module

public import KPZ.Proofs.Foundations.Flow.Pullback.Limit
public import KPZ.Statements.Foundations.FlowLaw
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.Noise.Existence
import KPZ.Proofs.Foundations.Noise.RegularVersion
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Laws of the approximations and their limits

Apply the one-time flow law after centring, then pass to
the pullback limit by almost sure convergence.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace KPZ.Foundations.Pullback

theorem regular_noise_exists (l : ℝ≥0∞) (hl : 0 < l) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsRegularWhiteNoise l ξ P := by
  obtain ⟨Ω, mΩ, P, ξ, hP, hξ⟩ := whiteNoiseExists l hl
  let := mΩ
  let := hP
  obtain ⟨ζ, hζ, _⟩ := regularVersion l Ω P ξ hξ
  exact ⟨Ω, mΩ, P, ζ, hP, hζ⟩

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
variable {ξ : NoiseSpace l → Ω → ℝ} {ξ' : NoiseSpace l → Ω' → ℝ}

theorem centered_flow_law (h1 : FlowBasic.Stmt) (h5 : FlowLaw.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hξ' : IsRegularWhiteNoise l ξ' P')
    {s s' r : ℝ} (hr : 0 ≤ r) {H : Ω → Height} {H' : Ω' → Height}
    (hH : Measurable H) (hH' : Measurable H') (hmap : P.map H = P'.map H')
    (hper : ∀ᵐ ω ∂P, IsPeriodic l (H ω))
    (hind : Indep (MeasurableSpace.comap H inferInstance) (noiseSigma ξ (Ici s ×ˢ univ)) P)
    (hind' : Indep (MeasurableSpace.comap H' inferInstance) (noiseSigma ξ' (Ici s' ×ˢ univ)) P') :
    P.map (fun ω => center l (flow η d v ξ s (s + r) (H ω) ω)) =
      P'.map (fun ω => center l (flow η d v ξ' s' (s' + r) (H' ω) ω)) := by
  let G (ω : Ω) : Height × (Fin 1 → Height) :=
    (H ω, fun _ => flow η d v ξ s (s + r) (H ω) ω)
  let G' (ω : Ω') : Height × (Fin 1 → Height) :=
    (H' ω, fun _ => flow η d v ξ' s' (s' + r) (H' ω) ω)
  have heq : P.map G = P'.map G' :=
    h5 η d v l hd hv hdl hlt Ω P ξ hξ Ω' P' ξ' hξ' s s' H H' hH hH'
      hmap hper hind hind' 1 (fun _ => r) (fun _ => hr)
  have hf : Measurable (fun p : Height × Ω => flow η d v ξ s (s + r) p.1 p.2) :=
    (h1 η d v l hd hv hdl hlt Ω P ξ hξ s (s + r) (le_add_of_nonneg_right hr)).1
  have hf' : Measurable (fun p : Height × Ω' => flow η d v ξ' s' (s' + r) p.1 p.2) :=
    (h1 η d v l hd hv hdl hlt Ω' P' ξ' hξ' s' (s' + r) (le_add_of_nonneg_right hr)).1
  let F : Height × (Fin 1 → Height) → Height := fun p => center l (p.2 0)
  have hc : Measurable (center l) := (heightBasics l (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl) hlt).2.1.measurable
  have hF : Measurable F := hc.comp ((measurable_pi_apply 0).comp measurable_snd)
  have hG₂ : Measurable (fun ω => flow η d v ξ s (s + r) (H ω) ω) := by
    change Measurable ((fun p : Height × Ω => flow η d v ξ s (s + r) p.1 p.2) ∘
      (fun ω => (H ω, ω)))
    exact hf.comp (hH.prodMk measurable_id)
  have hG₂' : Measurable (fun ω => flow η d v ξ' s' (s' + r) (H' ω) ω) := by
    change Measurable ((fun p : Height × Ω' => flow η d v ξ' s' (s' + r) p.1 p.2) ∘
      (fun ω => (H' ω, ω)))
    exact hf'.comp (hH'.prodMk measurable_id)
  have hG : Measurable G := hH.prodMk (Measurable.of_eval fun _ => hG₂)
  have hG' : Measurable G' := hH'.prodMk (Measurable.of_eval fun _ => hG₂')
  change P.map (F ∘ G) = P'.map (F ∘ G')
  rw [← Measure.map_map hF hG, ← Measure.map_map hF hG', heq]

theorem limit_map_eq {X : ℕ → Ω → Height} {Y : ℕ → Ω' → Height}
    {U : Ω → Height} {V : Ω' → Height}
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hU : Measurable U) (hV : Measurable V) (heq : ∀ n, P.map (X n) = P'.map (Y n))
    (hlimX : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (U ω)))
    (hlimY : ∀ᵐ ω ∂P', Tendsto (fun n => Y n ω) atTop (𝓝 (V ω))) :
    P.map U = P'.map V := by
  have h₁ := (tendstoInDistribution_of_ae_tendsto (fun n => (hX n).aemeasurable)
    hU.aemeasurable hlimX).tendsto
  have h₂ := (tendstoInDistribution_of_ae_tendsto (fun n => (hY n).aemeasurable)
    hV.aemeasurable hlimY).tendsto
  let Xlaw (n : ℕ) : ProbabilityMeasure Height := ⟨P.map (X n), inferInstance⟩
  let Ylaw (n : ℕ) : ProbabilityMeasure Height := ⟨P'.map (Y n), inferInstance⟩
  let Vlaw : ProbabilityMeasure Height := ⟨P'.map V, inferInstance⟩
  have he (n : ℕ) : Ylaw n = Xlaw n :=
    ProbabilityMeasure.toMeasure_injective (heq n).symm
  have ht : Tendsto Ylaw atTop (𝓝 Vlaw) := h₂
  have ht' : Tendsto Xlaw atTop (𝓝 Vlaw) := ht.congr he
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h₁ ht')

theorem approx_law (h1 : FlowBasic.Stmt) (h5 : FlowLaw.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (hξ' : IsRegularWhiteNoise l ξ' P')
    (t t' : ℝ) (n : ℕ) :
    P.map (approx η d v ξ t n) = P'.map (approx η d v ξ' t' n) := by
  have heq : P.map (fun _ => (0 : Height)) = P'.map (fun _ => (0 : Height)) := by
    simp [Measure.map_const]
  have hi : ∀ s, Indep (MeasurableSpace.comap (fun _ : Ω => (0 : Height)) inferInstance)
      (noiseSigma ξ (Ici s ×ˢ univ)) P := by
    intro s
    rw [MeasurableSpace.comap_const]
    exact indep_bot_left _
  have hi' : ∀ s, Indep (MeasurableSpace.comap (fun _ : Ω' => (0 : Height)) inferInstance)
      (noiseSigma ξ' (Ici s ×ˢ univ)) P' := by
    intro s
    rw [MeasurableSpace.comap_const]
    exact indep_bot_left _
  have h := centered_flow_law (η := η) h1 h5 hd hv hdl hlt hξ hξ'
    (r := (n : ℝ) + 1) (by positivity) measurable_const measurable_const heq
    (ae_of_all _ fun _ => periodic_zero l) (hi (startTime t n)) (hi' (startTime t' n))
  have ht (τ : ℝ) : startTime τ n + ((n : ℝ) + 1) = τ := by unfold startTime; ring
  rw [ht, ht] at h
  exact h

theorem past_indep (hξ : IsRegularWhiteNoise l ξ P) {Z : Ω → Height} {t : ℝ}
    (hφ : ∃ φ : Ω → Height, Measurable[noiseSigma ξ (Iic t ×ˢ univ)] φ ∧ Z =ᵐ[P] φ) :
    Indep (MeasurableSpace.comap Z inferInstance) (noiseSigma ξ (Ici t ×ˢ univ)) P := by
  obtain ⟨φ, hm, he⟩ := hφ
  have hi := indep_of_indep_of_le_left (time_indep hξ.toIsWhiteNoise t)
    (measurable_iff_comap_le.mp hm)
  have hid : MeasurableSpace.comap (id : Ω → Ω) (noiseSigma ξ (Ici t ×ˢ univ)) =
      noiseSigma ξ (Ici t ×ˢ univ) := MeasurableSpace.comap_id
  have hp : @IndepFun Ω Height Ω _ _ (noiseSigma ξ (Ici t ×ˢ univ)) φ id P := by
    change Indep (MeasurableSpace.comap φ inferInstance)
      (MeasurableSpace.comap (id : Ω → Ω) (noiseSigma ξ (Ici t ×ˢ univ))) P
    rw [hid]
    exact hi
  have hp' : @IndepFun Ω Height Ω _ _ (noiseSigma ξ (Ici t ×ˢ univ)) Z id P :=
    hp.congr he.symm (EventuallyEq.rfl : id =ᵐ[P] (id : Ω → Ω))
  change Indep (MeasurableSpace.comap Z inferInstance)
    (MeasurableSpace.comap (id : Ω → Ω) (noiseSigma ξ (Ici t ×ˢ univ))) P at hp'
  rwa [hid] at hp'

end KPZ.Foundations.Pullback
