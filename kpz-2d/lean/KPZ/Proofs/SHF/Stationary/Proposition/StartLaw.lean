module

public import KPZ.Statements.SHF.Stationary
public import KPZ.Proofs.Foundations.RandomMeasure.GeneralBorel
import KPZ.Proofs.SHF.Stationary.Proposition.Tight
import KPZ.Proofs.Foundations.RandomMeasure.GeneralTightness
import KPZ.Proofs.Foundations.RandomMeasure.GeneralProduct
import KPZ.Proofs.Foundations.RandomMeasure.PlanePairInterface
import KPZ.Proofs.Foundations.RandomMeasure.VagueTopology

/-!
# Step 1 of Proposition 4.1: a limit in law of the initial measures

The measures `ν^{(k)}_0 = exp(H^{(k)}_0 - F_{R²}(H^{(k)}_0, 0)) dx` are functions of the initial
height (`heightNu`); as locally finite measures (`heightRadon`) their laws on the vague Polish
space are tight (the deterministic bound of `Tight.lean` on the mass of every disk), so a
subsequence converges in law (Prokhorov), and the pairings converge in finite-dimensional law
(`04-stationary.tex:136`).
-/

open MeasureTheory ProbabilityTheory Filter Topology KPZ.RandomMeasure
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

/-- The measure `exp(h(x) - F_{R²}(h, 0)) dx` of a height `h`. -/
@[expose] public noncomputable def heightNu (R : ℝ) (h : Height) : Measure Plane :=
  heightMeasure (fun _ (g : Height) => g) R 0 h

/-- `heightNu` is a measurable map to the measures. -/
public theorem measurable_heightNu (R : ℝ) : Measurable (heightNu R) :=
  measurable_heightMeasure (fun _ => measurable_id) R 0

/-- The measures `heightNu R h` are locally finite. -/
public theorem locallyFinite_heightNu (R : ℝ) (h : Height) : IsLocallyFiniteMeasure (heightNu R h) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (by fun_prop)

/-- The measure `heightNu R h` as a point of the vague space. -/
@[expose] public noncomputable def heightRadon (R : ℝ) (h : Height) : PlaneRadonMeasure :=
  ⟨heightNu R h, locallyFinite_heightNu R h⟩

/-- `heightRadon` is measurable (for the Borel σ-algebra of the vague topology). -/
public theorem measurable_heightRadon (R : ℝ) : Measurable (heightRadon R) :=
  (measurable_heightNu R).subtype_mk

variable {η : Mollifier} {R : ℝ}

/-- The initial measures are functions of the initial heights. -/
public theorem measure_zero_eq (S : StationarySequence η R) (k : ℕ) (ω : S.Ω k) :
    S.measure k 0 ω = heightNu R (S.H k 0 ω) := rfl

/-- The law of `ν^{(k)}_0` on the vague space. -/
@[expose] public noncomputable def lawRadon (S : StationarySequence η R) (k : ℕ) :
    ProbabilityMeasure PlaneRadonMeasure :=
  ⟨(S.P k).map (fun ω => heightRadon R (S.H k 0 ω)),
    (Measure.isProbabilityMeasure_map_iff ((measurable_heightRadon R).comp
      ((S.stationary k).measurable 0)).aemeasurable).2 inferInstance⟩

/-- The laws of `ν^{(k)}_0` are tight on the vague space. -/
public theorem isTight_lawRadon (hR : R ≠ 0) (S : StationarySequence η R)
    (hside : ∀ k, 0 < S.side k) :
    IsTightMeasureSet (Set.range fun k => (lawRadon S k : Measure PlaneRadonMeasure)) := by
  let K : CompactExhaustion Plane := CompactExhaustion.choice Plane
  have hR2 : 0 < R ^ 2 := by positivity
  have hExp : ∀ n : ℕ, ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ P ∈ Set.range (lawRadon S),
      (∫⁻ μ, vagueCompactWindowMass K n μ ∂(P : Measure PlaneRadonMeasure)) ≤ M := by
    intro n
    obtain ⟨q, hq⟩ := (K.isCompact n).isBounded.subset_closedBall 0
    refine ⟨ENNReal.ofReal (2 * Real.pi * R ^ 2 * Real.exp (q ^ 2 / (2 * R ^ 2))),
      ENNReal.ofReal_lt_top, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hm : Measurable fun ω => heightRadon R (S.H k 0 ω) :=
      (measurable_heightRadon R).comp ((S.stationary k).measurable 0)
    change ∫⁻ μ, vagueCompactWindowMass K n μ ∂((S.P k).map _) ≤ _
    rw [lintegral_map (measurable_vagueCompactWindowMass K n) hm]
    have hl : 0 < ENNReal.ofReal (S.side k) := ENNReal.ofReal_pos.2 (hside k)
    have hb : ∀ᵐ ω ∂(S.P k), vagueCompactWindowMass K n (heightRadon R (S.H k 0 ω)) ≤
        ENNReal.ofReal (2 * Real.pi * R ^ 2 * Real.exp (q ^ 2 / (2 * R ^ 2))) := by
      filter_upwards [heatMass_initial hl ENNReal.ofReal_lt_top (S.stationary k) hR] with ω hω
      change S.measure k 0 ω (K n) ≤ _
      calc S.measure k 0 ω (K n) ≤ S.measure k 0 ω (Metric.closedBall 0 q) := measure_mono hq
        _ ≤ _ := measure_closedBall_le hR2 q _
        _ = _ := by rw [StationarySequence.measure, hω, mul_one]
    calc ∫⁻ ω, vagueCompactWindowMass K n (heightRadon R (S.H k 0 ω)) ∂(S.P k)
        ≤ ∫⁻ _, ENNReal.ofReal (2 * Real.pi * R ^ 2 * Real.exp (q ^ 2 / (2 * R ^ 2))) ∂(S.P k) :=
          lintegral_mono_ae hb
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  have h := isTightMeasureSet_of_uniform_expected_compact_mass K (Set.range (lawRadon S)) hExp
  have hset : {((P : ProbabilityMeasure PlaneRadonMeasure) : Measure PlaneRadonMeasure) |
      P ∈ Set.range (lawRadon S)} =
      Set.range fun k => (lawRadon S k : Measure PlaneRadonMeasure) := by
    ext μ
    simp
  rwa [hset] at h

/-- **Prokhorov for the initial measures.** Along a further subsequence of every subsequence, the
laws of `ν^{(k)}_0` converge on the vague space. -/
public theorem exists_tendsto_lawRadon (hR : R ≠ 0) (S : StationarySequence η R)
    (hside : ∀ k, 0 < S.side k) (φ : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ μ : ProbabilityMeasure PlaneRadonMeasure,
      Tendsto (fun k => lawRadon S (φ (ψ k))) atTop (𝓝 μ) := by
  have := polishSpace_positiveRadonMeasure_plane
  have ht := (isTight_lawRadon hR S hside).subset (Set.range_comp_subset_range φ
    fun k => (lawRadon S k : Measure PlaneRadonMeasure))
  obtain ⟨ψ, μ, hψ, hlim⟩ := exists_subseq_tendsto_of_tight_probability_laws
    (fun k => lawRadon S (φ k)) ht
  exact ⟨ψ, hψ, μ, hlim⟩

/-- **The initial measures converge in law**: if the laws converge to `μ`, the pairings of
`ν^{(k)}_0` with compactly supported continuous tests converge in finite-dimensional law to the
pairings of the identity of the vague space under `μ`. -/
public theorem fddTendsto_initial {S : StationarySequence η R} {φ : ℕ → ℕ}
    {μ : ProbabilityMeasure PlaneRadonMeasure}
    (h : Tendsto (fun k => lawRadon S (φ k)) atTop (𝓝 μ)) :
    FddTendsto (fun k => S.P (φ k)) (fun k (g : C_c(Plane, ℝ)) ω =>
      measurePairing (S.measure (φ k) 0 ω) g) (μ : Measure PlaneRadonMeasure)
      (fun g ρ => vaguePairing ρ g) := by
  have hT : TendstoInDistribution (fun k ω => heightRadon R (S.H (φ k) 0 ω)) atTop id
      (fun k => S.P (φ k)) (μ : Measure PlaneRadonMeasure) := by
    refine ⟨fun k => ((measurable_heightRadon R).comp
      ((S.stationary (φ k)).measurable 0)).aemeasurable, measurable_id.aemeasurable, ?_⟩
    have e : (⟨(μ : Measure PlaneRadonMeasure).map id, inferInstance⟩ :
        ProbabilityMeasure PlaneRadonMeasure) = μ := by
      apply Subtype.ext
      exact Measure.map_id
    rw [e]
    exact h
  intro n g
  have hc : Continuous fun ρ : PlaneRadonMeasure => fun i => vaguePairing ρ (g i) :=
    continuous_pi fun i => continuous_vaguePairing (g i)
  exact hT.continuous_comp hc

end KPZ.SHF.StationaryProof
