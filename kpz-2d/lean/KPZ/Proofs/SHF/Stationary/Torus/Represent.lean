module

public import KPZ.Proofs.SHF.Stationary.Torus.Observables
public import KPZ.Defs.SHF.LimitPoint
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Foundations.StationaryShift.Geometry

/-!
# Equality in law of the observables read from the start and the future noise

For Step 5 of Proposition 4.1 (`paper-shf/sections/04-stationary.tex:166-170`: "the solution
after the time `s` is a function of `H_s` and of the noise after `s`, which is independent of
`H_s`").

`Represents η d v R P ξ X ν Z`: on `(Ω, P)`, `ξ` is a regular white noise of `𝕋_l`, `X` a
random periodic height independent of the noise after the time `0`, the measures `ν_t` are
almost surely `e^{H_t - F_{R²}(H_0, 0)} dx` for heights `H` carried by the flow of `ξ` from
`H_0 ∈ X + ℝ`, and the kernels `Z_{a,b}` are almost surely those of `ξ` (`0 ≤ a < b`).

* `Represents.obs_ae`: then every observable of Theorem A(iii) of `(ν, Z)` is almost surely the
  fixed measurable functional `cfgObs R j` of `X` and of the future configuration of `ξ`.
* `Represents.sameFddLaw`: two representations with starts of the same law have the same
  finite-dimensional laws of observables (the joint law of the start and the configuration is the
  product law, and the law of the configuration is that of any white noise).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace KPZ.SHF.TorusProof

open Foundations

variable {l : ℝ≥0∞} {η : Mollifier} {d v R : ℝ}

/-- The observables `stationaryObs ν Z` are represented by the start `X` and the noise `ξ`. -/
public structure Represents (η : Mollifier) (d v R : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ) (X : Ω → Height)
    (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω) : Prop where
  white : IsRegularWhiteNoise l ξ P
  measurable : Measurable X
  periodic : ∀ᵐ ω ∂P, IsPeriodic l (X ω)
  indep : Indep (MeasurableSpace.comap X inferInstance) (noiseSigma ξ futureRegion) P
  heights : ∃ H : ℝ → Ω → Height,
    (∀ r : ℝ, 0 < r → ∀ᵐ ω ∂P, H r ω = flow η d v ξ 0 r (H 0 ω) ω) ∧
    (∀ ω, ∃ c : ℝ, H 0 ω = X ω + ContinuousMap.const Plane c) ∧
    ∀ t : ℝ≥0, ν t =ᵐ[P] heightMeasure H R t
  kernels : ∀ a b : ℝ, 0 ≤ a → a < b → Z a b =ᵐ[P] kernelFlow η d v ξ a b

/-- The measures `e^{H_t - F_{R²}(H_0, 0)} dx` do not change when a constant is added to the
heights. -/
public theorem heightMeasure_congr_const (hl : 0 < l) (hlt : l < ⊤) (hR : 0 < R ^ 2)
    {Ω Ω' : Type*} {H : ℝ → Ω → Height} {G : ℝ → Ω' → Height} {ω : Ω} {ω' : Ω'} {t : ℝ}
    (c : ℝ) (ht : H t ω = G t ω' + ContinuousMap.const Plane c)
    (h0 : H 0 ω = G 0 ω' + ContinuousMap.const Plane c) (hper : IsPeriodic l (G 0 ω')) :
    heightMeasure H R t ω = heightMeasure G R t ω' := by
  unfold heightMeasure
  rw [ht, h0]
  simp only [ContinuousMap.coe_add]
  rw [StationaryShift.smooth_add hl hlt hR hper c 0]
  congr 1
  funext x
  congr 2
  simp only [Pi.add_apply, ContinuousMap.const_apply]
  ring

section Represent

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace l → Ω → ℝ} {X : Ω → Height} {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω}

/-- **The observables are read from the start and the configuration**: almost surely, every
observable of Theorem A(iii) of `(ν, Z)` is `cfgObs R j` at `(X, readConfig ξ)`. -/
public theorem Represents.obs_ae (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hR : 0 < R ^ 2) (h : Represents η d v R P ξ X ν Z) (j : StationaryObs) :
    stationaryObs ν Z j =ᵐ[P] fun ω => cfgObs η d v l R j (X ω, readConfig ξ ω) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  obtain ⟨H, hflow, hX, hν⟩ := h.heights
  choose c hc using hX
  have h0 (ω : Ω) : cfgHeight η d v l 0 (X ω, readConfig ξ ω) = X ω :=
    flow_of_le _ le_rfl _ _
  have hH (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ ω ∂P,
      H t ω = cfgHeight η d v l t (X ω, readConfig ξ ω) + ContinuousMap.const Plane (c ω) := by
    rcases ht.eq_or_lt with rfl | ht
    · exact ae_of_all _ fun ω => by rw [hc ω, h0 ω]
    · have hb := (flowBasic η d v l hd hv hdl hlt Ω P ξ h.white 0 t ht.le).2.2.1
      filter_upwards [hflow t ht, hb, config_flow_ae (basisE l) hd hv hdl
        h.white.toIsWhiteNoise t, h.periodic] with ω h1 h2 h3 h4
      rw [h1, hc ω, (h2 (X ω) h4).2.1 (c ω), ← h3 (X ω)]
      rfl
  have hmeas (t : ℝ≥0) : ∀ᵐ ω ∂P,
      ν t ω = heightMeasure (cfgHeight η d v l) R t (X ω, readConfig ξ ω) := by
    filter_upwards [hν t, hH t t.2, hH 0 le_rfl, h.periodic] with ω h1 h2 h3 h4
    rw [h1]
    exact heightMeasure_congr_const hl hlt hR (c ω) h2 h3 (by rwa [h0 ω])
  rcases j with q | q | q
  · filter_upwards [hmeas q.1] with ω hω
    simp only [stationaryObs, cfgObs, Sum.elim_inl, hω]
  · filter_upwards [hmeas q.1] with ω hω
    simp only [stationaryObs, cfgObs, Sum.elim_inr, Sum.elim_inl, hω]
  · filter_upwards [h.kernels _ _ q.2 q.1.2, config_kernelFlow_ae (η := η) (d := d) (v := v)
      (b := q.1.1.2.1) (basisE l) hd hv hl h.white.toIsWhiteNoise q.2] with ω h1 h2
    simp only [stationaryObs, cfgObs, Sum.elim_inr, flowPairings, pairing, cfgFlow, h1, h2]

omit [IsProbabilityMeasure P] in
/-- The start is independent of the configuration. -/
theorem Represents.indepFun (h : Represents η d v R P ξ X ν Z) :
    IndepFun X (readConfig ξ) P := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right h.indep measurable_readConfig_future.comap_le

end Represent

/-- Equality of finite-dimensional laws of observables that are almost surely one measurable
functional of random variables with equal laws. -/
public theorem sameFddLaw_of_ae_comp {J E : Type*} [MeasurableSpace E] {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {Y₁ : J → Ω₁ → ℝ} {Y₂ : J → Ω₂ → ℝ} {Φ : J → E → ℝ} (hΦ : ∀ j, Measurable (Φ j))
    {V₁ : Ω₁ → E} {V₂ : Ω₂ → E} (hV₁ : Measurable V₁) (hV₂ : Measurable V₂)
    (h₁ : ∀ j, Y₁ j =ᵐ[P₁] fun ω => Φ j (V₁ ω)) (h₂ : ∀ j, Y₂ j =ᵐ[P₂] fun ω => Φ j (V₂ ω))
    (hlaw : P₁.map V₁ = P₂.map V₂) : SameFddLaw P₁ Y₁ P₂ Y₂ := by
  intro n j
  have hF : Measurable fun (e : E) (i : Fin n) => Φ (j i) e :=
    measurable_pi_iff.2 fun i => hΦ (j i)
  have e₁ : P₁.map (fun ω i => Y₁ (j i) ω) = (P₁.map V₁).map fun e i => Φ (j i) e := by
    rw [Measure.map_map hF hV₁]
    refine Measure.map_congr ?_
    filter_upwards [ae_all_iff.2 fun i => h₁ (j i)] with ω hω
    funext i
    exact hω i
  have e₂ : P₂.map (fun ω i => Y₂ (j i) ω) = (P₂.map V₂).map fun e i => Φ (j i) e := by
    rw [Measure.map_map hF hV₂]
    refine Measure.map_congr ?_
    filter_upwards [ae_all_iff.2 fun i => h₂ (j i)] with ω hω
    funext i
    exact hω i
  rw [e₁, e₂, hlaw]

/-- **Equality in law of represented observables**: two representations whose starts have the
same law have the same finite-dimensional laws of the observables of Theorem A(iii). -/
public theorem Represents.sameFddLaw (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hR : 0 < R ^ 2)
    {Ω₁ : Type} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {ξ₁ : NoiseSpace l → Ω₁ → ℝ} {X₁ : Ω₁ → Height} {ν₁ : ℝ≥0 → Ω₁ → Measure Plane}
    {Z₁ : Flow Ω₁}
    {Ω₂ : Type} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {ξ₂ : NoiseSpace l → Ω₂ → ℝ} {X₂ : Ω₂ → Height} {ν₂ : ℝ≥0 → Ω₂ → Measure Plane}
    {Z₂ : Flow Ω₂}
    (h₁ : Represents η d v R P₁ ξ₁ X₁ ν₁ Z₁) (h₂ : Represents η d v R P₂ ξ₂ X₂ ν₂ Z₂)
    (hlaw : P₁.map X₁ = P₂.map X₂) :
    SameFddLaw P₁ (stationaryObs ν₁ Z₁) P₂ (stationaryObs ν₂ Z₂) := by
  have hc₁ := measurable_readConfig h₁.white.toIsWhiteNoise
  have hc₂ := measurable_readConfig h₂.white.toIsWhiteNoise
  refine sameFddLaw_of_ae_comp (measurable_cfgObs hd hv hdl R) (h₁.measurable.prodMk hc₁)
    (h₂.measurable.prodMk hc₂) (h₁.obs_ae hd hv hdl hlt hR) (h₂.obs_ae hd hv hdl hlt hR) ?_
  rw [h₁.indepFun.map_prod_eq_prod_map_map h₁.measurable.aemeasurable hc₁.aemeasurable,
    h₂.indepFun.map_prod_eq_prod_map_map h₂.measurable.aemeasurable hc₂.aemeasurable, hlaw,
    map_readConfig h₁.white.toIsWhiteNoise h₂.white.toIsWhiteNoise]

end KPZ.SHF.TorusProof
