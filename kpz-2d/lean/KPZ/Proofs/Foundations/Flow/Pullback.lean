module

public import KPZ.Statements.Foundations.Stationary
public import KPZ.Statements.Foundations.Kernel
public import KPZ.Statements.Foundations.FlowLaw
import KPZ.Proofs.Foundations.Flow.Pullback.Cocycle
import KPZ.Proofs.Foundations.Flow.Pullback.Laws
import KPZ.Proofs.Foundations.Flow.Tools
import KPZ.Proofs.Foundations.NoiseLaws.NoiseProduct

/-!
# Existence and uniqueness of the stationary law

The pullback argument gives the stationary law of Proposition 5.1
(see Step 3 of the proof of Proposition 5.1).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace KPZ.Foundations

open Pullback

theorem stationaryPullback_of (h1 : FlowBasic.Stmt) (h2 : FlowSmoothing.Stmt) (h5 : FlowLaw.Stmt) :
    StationaryPullback.Stmt := by
  intro η d v l hd hv hdl hlt
  have hl := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  obtain ⟨Ω₀, m₀, P₀, ξ₀, hP₀, hξ₀⟩ := regular_noise_exists l hl
  let := m₀
  let := hP₀
  obtain ⟨U, hU, hUlim⟩ := pullback_limit (η := η) h1 h2 hd hv hdl hlt hξ₀ 0
  have hUm := slab_measurable hξ₀.toIsWhiteNoise hU
  refine ⟨P₀.map U, (Measure.isProbabilityMeasure_map_iff hUm.aemeasurable).2 hP₀, ?_⟩
  intro Ω mΩ P hP ξ hξ
  choose Z hZ hZlim using pullback_limit (η := η) h1 h2 hd hv hdl hlt hξ
  have hZm (t : ℝ) := slab_measurable hξ.toIsWhiteNoise (hZ t)
  refine ⟨Z, hZm, fun t => (hZlim t).mono (fun _ hw => ⟨hw.1, hw.2.1⟩),
    ?_, fun t => ⟨Z t, hZ t, EventuallyEq.rfl⟩, ?_⟩
  · intro t
    exact limit_map_eq (approx_measurable h1 hd hv hdl hlt hξ t)
      (approx_measurable h1 hd hv hdl hlt hξ₀ 0) (hZm t) hUm
      (approx_law (η := η) h1 h5 hd hv hdl hlt hξ hξ₀ t 0)
      ((hZlim t).mono fun _ hw => uniform_tendsto hw.2.2)
      (hUlim.mono fun _ hw => uniform_tendsto hw.2.2)
  · intro s t hst
    exact limit_cocycle (η := η) h1 h2 hd hv hdl hlt hξ hst
      ((hZlim s).mono fun _ hw => ⟨hw.1, hw.2.2⟩)
      ((hZlim t).mono fun _ hw => hw.2.2)

private theorem product_indep {l : ℝ≥0∞} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    (μ : Measure Height) [IsProbabilityMeasure μ] (S : Set (ℝ × Plane)) :
    Indep (MeasurableSpace.comap (Prod.fst : Height × Ω → Height) inferInstance)
      (noiseSigma (fun f (p : Height × Ω) => ξ f p.2) S) (μ.prod P) := by
  have h : IndepFun (Prod.fst : Height × Ω → Height) (Prod.snd : Height × Ω → Ω)
      (μ.prod P) := indepFun_prod measurable_id measurable_id
  refine indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 h) ?_
  refine iSup₂_le fun f _ => ?_
  rintro _ ⟨B, hB, rfl⟩
  exact ⟨ξ f ⁻¹' B, (hξ.measurable_uncurry.of_uncurry_left (x := f)) hB, rfl⟩

private theorem fixed_law_eq_limit (h1 : FlowBasic.Stmt) (h2 : FlowSmoothing.Stmt)
    (h5 : FlowLaw.Stmt) {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    {μ : Measure Height} (hμ : IsStationaryLaw η d v l μ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    {Z : Height × Ω → Height} (hZ : Measurable Z)
    (hlim : ∀ᵐ ω ∂(μ.prod P), TendstoUniformly
      (fun n => (approx η d v (fun f (p : Height × Ω) => ξ f p.2) 0 n ω : Plane → ℝ))
      (Z ω) atTop) :
    μ = (μ.prod P).map Z := by
  let : IsProbabilityMeasure μ := hμ.1
  let Q := μ.prod P
  let ζ : NoiseSpace l → Height × Ω → ℝ := fun f p => ξ f p.2
  have hζ : IsRegularWhiteNoise l ζ Q := hξ.comp_measurePreserving measurePreserving_snd
  have hm : Q.map Prod.fst = μ := measurePreserving_fst.map_eq
  have hl := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  have hp : ∀ᵐ ω ∂Q, IsPeriodic l (ω.1 : Height) := by
    apply (ae_map_iff (p := fun h : Height => IsPeriodic l h) measurable_fst.aemeasurable
      (heightBasics l hl hlt).2.2.2.1).1
    rw [hm]
    exact hμ.2.1.mono fun _ h => h.1
  let Y (n : ℕ) (ω : Height × Ω) := center l (flow η d v ζ (startTime 0 n) 0 ω.1 ω)
  have hY (n : ℕ) : Measurable (Y n) :=
    centered_flow_measurable h1 hd hv hdl hlt hζ (startTime_le 0 n) measurable_fst
  have hmaps (n : ℕ) : Q.map (Y n) = μ := by
    have hr : 0 < (n : ℝ) + 1 := by positivity
    have h := centered_flow_law (η := η) h1 h5 hd hv hdl hlt hζ hζ hr.le
      measurable_fst measurable_fst rfl hp
      (product_indep hξ μ (Ici (startTime 0 n) ×ˢ univ))
      (product_indep hξ μ (Ici 0 ×ˢ univ))
    have ht : startTime 0 n + ((n : ℝ) + 1) = 0 := by unfold startTime; ring
    rw [ht, zero_add] at h
    exact h.trans (hμ.2.2 _ Q ζ hζ Prod.fst measurable_fst hm
      (product_indep hξ μ (Ici 0 ×ˢ univ)) _ hr)
  obtain ⟨M, q, hM, hq, hb⟩ := shared_blocks (η := η) h1 h2 hd hv hdl hlt hζ
  have hb' (n : ℕ) := hb (startTime 0 n) n
  have he (n : ℕ) : startTime 0 n + (n : ℝ) + 1 = 0 := by unfold startTime; ring
  simp_rw [he] at hb'
  choose B hB hE hbound using hb'
  have hsum := finite_bound_sum hM hq (fun n => slab_measurable hζ.toIsWhiteNoise (hB n)) hE
  have hper (n : ℕ) :=
    (h1 η d v l hd hv hdl hlt _ Q ζ hζ _ _ (startTime_le 0 n)).2.2.1
  have hconv : ∀ᵐ ω ∂Q, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω)) := by
    filter_upwards [hlim, hp, hsum, ae_all_iff.mpr hbound, ae_all_iff.mpr hper]
      with ω hz hpω hbω hboundω hperω
    apply uniform_tendsto (uniform_transfer hbω ?_ hz)
    intro n x
    exact (ENNReal.ofReal_le_ofReal (centered_diff_le hl hlt
      (hperω n _ (periodic_zero l)).1 (hperω n _ hpω).1 x)).trans
        (hboundω n _ _ (periodic_zero l) hpω)
  have heq : Q.map Prod.fst = Q.map Z :=
    limit_map_eq (X := fun _ => Prod.fst) (Y := Y)
      (fun _ => measurable_fst) hY measurable_fst hZ
      (fun n => hm.trans (hmaps n).symm) (ae_of_all _ fun _ => tendsto_const_nhds) hconv
  exact hm.symm.trans heq

theorem stationaryLaw_of (h1 : FlowBasic.Stmt) (h2 : FlowSmoothing.Stmt) (h5 : FlowLaw.Stmt) :
    StationaryLaw.Stmt := by
  intro η d v l hd hv hdl hlt
  have hl := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hd) hdl
  obtain ⟨μ, hμ, hpull⟩ := stationaryPullback_of h1 h2 h5 η d v l hd hv hdl hlt
  obtain ⟨Ω₀, m₀, P₀, ξ₀, hP₀, hξ₀⟩ := regular_noise_exists l hl
  let := m₀
  let := hP₀
  obtain ⟨U, hU, hUsupp, hUlaw, _, _⟩ := hpull Ω₀ P₀ ξ₀ hξ₀
  have hμstat : IsStationaryLaw η d v l μ := by
    refine ⟨hμ, ?_, ?_⟩
    · rw [← hUlaw 0]
      have hb := heightBasics l hl hlt
      exact (ae_map_iff (p := fun h : Height => IsPeriodic l h ∧ cellMean l h = 0)
        (hU 0).aemeasurable (hb.2.2.2.1.inter (hb.1.measurable (measurableSet_singleton 0)))).2
        (hUsupp 0)
    · intro Ω mΩ P hP ξ hξ H hH hmap hind t ht
      obtain ⟨Z, hZ, hZsupp, hZlaw, hZpast, hZflow⟩ := hpull Ω P ξ hξ
      have h := centered_flow_law (η := η) h1 h5 hd hv hdl hlt hξ hξ ht.le
        (hZ 0) hH ((hZlaw 0).trans hmap.symm) ((hZsupp 0).mono fun _ hw => hw.1)
        (past_indep hξ (hZpast 0)) hind
      simp only [zero_add] at h
      exact h.symm.trans ((Measure.map_congr (EventuallyEq.symm (hZflow 0 t ht))).trans (hZlaw t))
  refine ⟨μ, hμstat, ?_⟩
  obtain ⟨V, hV, hVlim⟩ := pullback_limit (η := η) h1 h2 hd hv hdl hlt hξ₀ 0
  have hVm := slab_measurable hξ₀.toIsWhiteNoise hV
  have hcommon (ν : Measure Height) (hν : IsStationaryLaw η d v l ν) : ν = P₀.map V := by
    let : IsProbabilityMeasure ν := hν.1
    let Q := ν.prod P₀
    let ζ : NoiseSpace l → Height × Ω₀ → ℝ := fun f p => ξ₀ f p.2
    have hζ : IsRegularWhiteNoise l ζ Q := hξ₀.comp_measurePreserving measurePreserving_snd
    obtain ⟨Z, hZ, hZlim⟩ := pullback_limit (η := η) h1 h2 hd hv hdl hlt hζ 0
    have hZm := slab_measurable hζ.toIsWhiteNoise hZ
    have h₁ := fixed_law_eq_limit h1 h2 h5 hd hv hdl hlt hν hξ₀ hZm
      (hZlim.mono fun _ hω => hω.2.2)
    have h₂ : Q.map Z = P₀.map V := limit_map_eq
      (approx_measurable h1 hd hv hdl hlt hζ 0) (approx_measurable h1 hd hv hdl hlt hξ₀ 0)
      hZm hVm (approx_law (η := η) h1 h5 hd hv hdl hlt hζ hξ₀ 0 0)
      (hZlim.mono fun _ hω => uniform_tendsto hω.2.2)
      (hVlim.mono fun _ hω => uniform_tendsto hω.2.2)
    exact h₁.trans h₂
  exact fun ν hν => (hcommon ν hν).trans (hcommon μ hμstat).symm

end KPZ.Foundations
