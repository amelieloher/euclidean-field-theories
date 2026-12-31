module

public import KPZ.Proofs.SHF.Stationary.Proposition.Start
public import KPZ.Proofs.SHF.Stationary.Proposition.EvolMeasure
public import KPZ.Proofs.SHF.Stationary.Proposition.HypAll
public import KPZ.Proofs.SHF.Stationary.Proposition.Flow
public import KPZ.Proofs.SHF.Stationary.Proposition.Past
import KPZ.Proofs.SHF.LimitProps.Independence
import KPZ.Proofs.SHF.Scaling

/-!
# Steps 1, 3 and 4 of Proposition 4.1 assembled

`paper-shf/sections/04-stationary.tex:121-170`. From the limit `(ν_0, Z)` of Step 1 (`start`),
the evolution maps `Ψ_t` of Step 3 (`exists_evolution`, one for each `t > 0`, `Ψ_0(μ, f) = μ`)
define `ν_t = Ψ_t(ν_0, Z)`; then (e.hypH) holds for all times (`hyp_univ`), the observables
converge jointly (P4.1(iii)), and Step 4 gives the first limit of P4.1(iv) (`flow_first`) and the
independence P4.1(v) (`past_indep`, with Lemma 2.3 `limitIndependence`).

* `hyp_of_start`: the conclusion of Step 1 as (e.hypH) at the time `0`;
* `core`: the limit data with P4.1(iii), the measurability, the independence of `ν_0` and `Z`,
  the evolution map, the first limit of (iv) and (v); also `IsRandomFlow Z`, local finiteness of
  every `ν_t` and (e.hypH) for all times, for the remaining steps.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

variable {η : Mollifier} {S : StationarySequence η (unitLength η (thetaStar η))} {φ : ℕ → ℕ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The conclusion of Step 1 as (e.hypH) at the time `0`, for any `ν` with `ν_0 = ν₀`. -/
public theorem hyp_of_start {ν₀ : Ω → Measure Plane} {Z : Flow Ω} {ν : ℝ≥0 → Ω → Measure Plane}
    (h0 : ν 0 = ν₀)
    (h : FddTendsto (fun k => S.P (φ k))
      (fun k => basicObsOn {0} (fun t => S.measure (φ k) t) (S.kernels (φ k))) P
      (basicObsOn {0} (fun _ => ν₀) Z)) :
    Hyp S φ {0} (J := Empty) (fun _ => Empty.elim) P ν Z Empty.elim := by
  have h' := PiecesProof.fddTendsto_comp h (Sum.elim Empty.elim id)
  have e1 : (fun k i => basicObsOn {0} (fun t => S.measure (φ k) t) (S.kernels (φ k))
      (Sum.elim Empty.elim id i)) = fun k => Sum.elim (Empty.elim : Empty → S.Ω (φ k) → ℝ)
        (basicObsOn {0} (fun t => S.measure (φ k) t) (S.kernels (φ k))) := by
    funext k i
    rcases i with e | i
    · exact e.elim
    · rfl
  have e2 : (fun i => basicObsOn {0} (fun _ => ν₀) Z (Sum.elim Empty.elim id i)) =
      Sum.elim Empty.elim (basicObsOn {0} ν Z) := by
    funext i ω
    rcases i with e | ((q | q))
    · exact e.elim
    · have hq : q.1.1 = 0 := q.2
      simp only [Sum.elim_inr, id, basicObsOn, Sum.elim_inl, hq, h0]
    · rfl
  rw [e1, e2] at h'
  exact h'

/-- The evolution maps of Step 3 at the positive times. -/
theorem exists_evolutions (hP : Pieces.Stmt) (hS : IsSeq S) (hφ : StrictMono φ)
    {ν₀ : Ω → Measure Plane} {Z : Flow Ω} (hZ : IsRandomFlow Z)
    (hlf : ∀ ω, IsLocallyFiniteMeasure (ν₀ ω))
    (hyp : Hyp S φ {0} (J := Empty) (fun _ => Empty.elim) P (fun _ => ν₀) Z Empty.elim) :
    ∃ Ψ' : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane, ∀ t : ℝ≥0, 0 < t →
      Measurable (Ψ' t) ∧
      (∀ μ (f f' : FlowTest → ℝ), (∀ q : FlowTest, 0 < q.1.1 → q.1.2.1 ≤ t → f q = f' q) →
        Ψ' t (μ, f) = Ψ' t (μ, f')) ∧
      (∀ x, IsLocallyFiniteMeasure (Ψ' t x)) ∧
      Measurable[gT ν₀ Z t] (fun ω => Ψ' t (ν₀ ω, fun q => flowPairings Z q ω)) ∧
      ∃ ς : ℕ → ℝ, (∀ m, 0 < ς m) ∧ (∀ m, ((0 : ℝ≥0) : ℝ) + ς m < t) ∧
        Tendsto ς atTop (𝓝 0) ∧ ∀ᵐ ω ∂P, ∀ g : C_c(Plane, ℝ),
        Tendsto (fun m => measurePairing (heatJoin (ν₀ ω) (ς m) (Z (0 + ς m) t ω)) g) atTop
          (𝓝 (measurePairing (Ψ' t (ν₀ ω, fun q => flowPairings Z q ω)) g)) := by
  have hex : ∀ t : ℝ≥0, 0 < t → ∃ Ψt : Measure Plane × (FlowTest → ℝ) → Measure Plane,
      Measurable Ψt ∧
      (∀ μ (f f' : FlowTest → ℝ), (∀ q : FlowTest, 0 < q.1.1 → q.1.2.1 ≤ t → f q = f' q) →
        Ψt (μ, f) = Ψt (μ, f')) ∧
      (∀ x, IsLocallyFiniteMeasure (Ψt x)) ∧
      Measurable[gT ν₀ Z t] (fun ω => Ψt (ν₀ ω, fun q => flowPairings Z q ω)) ∧
      ∃ ς : ℕ → ℝ, (∀ m, 0 < ς m) ∧ (∀ m, ((0 : ℝ≥0) : ℝ) + ς m < t) ∧
        Tendsto ς atTop (𝓝 0) ∧ ∀ᵐ ω ∂P, ∀ g : C_c(Plane, ℝ),
        Tendsto (fun m => measurePairing (heatJoin (ν₀ ω) (ς m) (Z (0 + ς m) t ω)) g) atTop
          (𝓝 (measurePairing (Ψt (ν₀ ω, fun q => flowPairings Z q ω)) g)) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    obtain ⟨ς, Ψt, hς0, hςt, hςlim, hm, hloc, hlf', hgT, hae⟩ :=
      exists_evolution (ν := fun _ => ν₀) hP hS hφ (mem_singleton 0) hZ hyp (fun ω => hlf ω) ht'
    refine ⟨Ψt, hm, hloc, hlf', hgT, ς, hς0, fun m => ?_, hςlim, hae⟩
    have := hςt m
    simp only [NNReal.coe_zero, zero_add]
    linarith
  choose! Ψ' hΨ' using hex
  exact ⟨Ψ', hΨ'⟩

/-- **Proposition 4.1, Steps 1, 3 and 4** (`04-stationary.tex:121-170`), conditional on
Lemma 4.5: along a further subsequence of every subsequence there are limit data `(ν, Z, Ψ)` with
P4.1(iii) (`IsStationaryLimitAlong`), measurable `ν_t`, `ν_0` independent of `Z`, an evolution
map `Ψ` with `ν_t = Ψ_t(ν_0, Z)`, the first limit of P4.1(iv) and P4.1(v); also `Z` is a random
flow, every `ν_t(ω)` is locally finite and (e.hypH) holds for all times. -/
public theorem core (hP : Pieces.Stmt) (hS : IsSeq S) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω)
      (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane),
      IsRandomFlow Z ∧ (∀ t ω, IsLocallyFiniteMeasure (ν t ω)) ∧
      Hyp S (φ ∘ ψ) univ (J := Empty) (fun _ => Empty.elim) P ν Z Empty.elim ∧
      IsStationaryLimitAlong η (thetaStar η) S (φ ∘ ψ) P ν Z ∧
      (∀ t, Measurable (ν t)) ∧
      Indep (measureSigma (ν 0)) (flowSigma Z univ) P ∧
      IsEvolutionMap Ψ ∧
      (∀ t, ν t =ᵐ[P] fun ω => Ψ t (ν 0 ω, fun q => flowPairings Z q ω)) ∧
      (∀ s t : ℝ≥0, s < t →
        VagueTendstoInProbability P (fun ς ω => heatJoin (ν s ω) ς (Z (s + ς) t ω)) (𝓝[>] 0)
          (ν t)) ∧
      (∀ s : ℝ≥0, Indep (⨆ u ≤ s, measureSigma (ν u)) (flowSigma Z {q | (s : ℝ) ≤ q.1.1}) P) := by
  classical
  obtain ⟨ψ, hψ, Ω, mΩ, P, hPr, ν₀, Z, hν₀, hlf₀, hZ, hlp, hla, hind, -, hfdd⟩ := start hS hφ
  have hφ' : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hyp₀ : Hyp S (φ ∘ ψ) {0} (J := Empty) (fun _ => Empty.elim) P (fun _ => ν₀) Z
      Empty.elim := hyp_of_start rfl hfdd
  obtain ⟨Ψ', hΨ'⟩ := exists_evolutions hP hS hφ' hZ hlf₀ hyp₀
  let Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane := fun t x =>
    if t = 0 then x.1 else Ψ' t x
  let rd : Ω → Measure Plane × (FlowTest → ℝ) := fun ω => (ν₀ ω, fun q => flowPairings Z q ω)
  have hrd : Measurable rd :=
    hν₀.prodMk (measurable_pi_iff.2 fun q => measurable_flowPairings hZ.measurable q)
  let ν : ℝ≥0 → Ω → Measure Plane := fun t ω => Ψ t (rd ω)
  have hν0 : ν 0 = ν₀ := by
    funext ω
    simp only [ν, Ψ, rd, ↓reduceIte]
  have hνt : ∀ t : ℝ≥0, 0 < t → ν t = fun ω => Ψ' t (ν₀ ω, fun q => flowPairings Z q ω) :=
    fun t ht => by
      funext ω
      simp only [ν, Ψ, rd, ht.ne', ↓reduceIte]
  have hlf : ∀ t ω, IsLocallyFiniteMeasure (ν t ω) := by
    intro t ω
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · rw [hν0]; exact hlf₀ ω
    · rw [hνt t ht]; exact (hΨ' t ht).2.2.1 _
  have hev : ∀ t : ℝ≥0, 0 < t → IsEvolAt P ν Z t := by
    intro t ht
    obtain ⟨ς, hς0, hςt, hςlim, hae⟩ := (hΨ' t ht).2.2.2.2
    refine ⟨ς, hς0, hςt, hςlim, ?_⟩
    filter_upwards [hae] with ω hω g
    have e1 : ∀ m, joinAt ν Z 0 (ς m) t ω = heatJoin (ν₀ ω) (ς m) (Z (0 + ς m) t ω) :=
      fun m => by rw [joinAt, hν0]; rfl
    simp only [e1, hνt t ht]
    exact hω g
  have hyp : Hyp S (φ ∘ ψ) univ (J := Empty) (fun _ => Empty.elim) P ν Z Empty.elim :=
    hyp_univ hP hS hφ' hZ hlf hev (hyp_of_start hν0 hfdd)
  have hΨev : IsEvolutionMap Ψ := by
    refine ⟨fun t => ?_, fun t μ f g hfg => ?_⟩
    · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
      · simp only [Ψ, ↓reduceIte]
        exact measurable_fst
      · simp only [Ψ, ht.ne', ↓reduceIte]
        exact (hΨ' t ht).1
    · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
      · simp only [Ψ, ↓reduceIte]
      · simp only [Ψ, ht.ne', ↓reduceIte]
        exact (hΨ' t ht).2.1 μ f g hfg
  have hZref : IsRefLimitPoint η P Z := by
    obtain ⟨Z₀, hZ₀, hZeq⟩ := hlp
    rw [unitLength_thetaStar, dilate_one] at hZeq
    rw [hZeq]
    exact hZ₀
  refine ⟨ψ, hψ, Ω, mΩ, P, hPr, ν, Z, Ψ, hZ, hlf, hyp,
    ⟨hlp, hla, stationaryObs_tendsto hP hS hφ' hZ hyp⟩, fun t => (hΨev.measurable t).comp hrd,
    ?_, hΨev, fun t => ae_of_all _ fun ω => ?_, fun s t hst => flow_first hP hS hφ' hZ hlf hyp hst,
    fun s => ?_⟩
  · rw [hν0]
    exact hind
  · show Ψ t (rd ω) = Ψ t (ν 0 ω, fun q => flowPairings Z q ω)
    rw [hν0]
  · refine past_indep hν₀ hZ hν0 (fun u hu => ?_) hind s (limitIndependence η Ω P Z hZref s)
    rw [hνt u hu]
    exact (hΨ' u hu).2.2.2.1

end KPZ.SHF.StationaryProof
