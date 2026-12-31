module

public import KPZ.Proofs.SHF.Stationary.Proposition.EvolTests
public import KPZ.Proofs.SHF.Stationary.Proposition.EvolSetup
import Mathlib.MeasureTheory.Function.FactorsThrough
import KPZ.Proofs.Foundations.RandomMeasure.PlanePairInterface

/-!
# Step 3 of Proposition 4.1: the measure `ν_t = Ψ_t(ν_0, Z)`

`paper-shf/sections/04-stationary.tex:152-162`. Under (e.hypH) for a set `F ∋ 0` (with `ν_0`
measurable and locally finite), for `t > 0` there are a sequence `ς_m → 0` and a measurable map
`Ψ_t` of `(ν_0, (Z_q)_{0 < s_q, t_q ≤ t})` with locally finite values such that, almost surely,
`(ν_0 •_{ς_m} Z_{ς_m,t})(g) → Ψ_t(ν_0, Z)(g)` for every test `g` at once (`exists_evolution`).

Route (a departure from the printed construction through the Lusin–Souslin theorem, with the same
mathematics): for countably many nonnegative tests (the two parts of the countable readout tests
of the vague space, and its mass tests) the numbers `Γ_ς` are Cauchy in probability
(`cauchy_gam`), so along one fast sequence `ς_m` (`exists_fast_seq`) they are almost surely
Cauchy; then almost surely the joins are locally finite (Lemma 4.5(iii) with the mass tests),
their readouts converge, and the joins converge in the Polish vague space
(`exists_tendsto_of_readout`). The limit `ν̂_t` is measurable for the σ-algebra `gT` of
`(ν_0, (Z_q)_{q ∈ T_t})` (`measurable_join_gT`), and the Doob–Dynkin lemma
(`Measurable.exists_eq_measurable_comp`) factors it as `h_t ∘ readT`; `Ψ_t(μ, f) = h_t(μ, f|T_t)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set KPZ.RandomMeasure
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

/-- The index set of the nonnegative tests of the construction. -/
abbrev EvolIndex : Type := (((ℕ × ℕ) ⊕ ℕ) × Bool) ⊕ ℕ

/-- The nonnegative tests of the construction: the positive and negative parts of the countable
readout tests, and the mass tests. -/
noncomputable def evolTest (K : CompactExhaustion Plane) : EvolIndex → C_c(Plane, ℝ)
  | .inl (i, true) => posPart (countableVagueTest K i)
  | .inl (i, false) => posPart (-countableVagueTest K i)
  | .inr n => vagueMassTest K n

theorem evolTest_nonneg (K : CompactExhaustion Plane) (j : EvolIndex) (x : Plane) :
    0 ≤ evolTest K j x := by
  rcases j with ⟨i, _ | _⟩ | n
  · exact posPart_nonneg _ _
  · exact posPart_nonneg _ _
  · exact (vagueMassTest_spec K n).1 x

/-- The mass of a window is at most the integral of its mass test. -/
theorem measure_le_massTest (K : CompactExhaustion Plane) (μ : Measure Plane) (n : ℕ) :
    μ (K n) ≤ ∫⁻ x, ENNReal.ofReal (evolTest K (Sum.inr n) x) ∂μ := by
  have hK : MeasurableSet (K n) := (K.isCompact n).measurableSet
  rw [← lintegral_indicator_one hK]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ K n
  · simp [indicator_of_mem hx, evolTest, (vagueMassTest_spec K n).2.2.1 x hx]
  · simp [indicator_of_notMem hx]

variable {η : Mollifier} {S : StationarySequence η (unitLength η (thetaStar η))} {φ : ℕ → ℕ}
  {F : Set ℝ≥0} {J : Type} {Yk : ∀ k, J → S.Ω (φ k) → ℝ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω}
  {Y : J → Ω → ℝ}

/-- **Step 3, the measure `ν_t`** (`04-stationary.tex:152-162`). -/
public theorem exists_evolution (hP : Pieces.Stmt) (hS : IsSeq S) (hφ : StrictMono φ)
    (h0 : 0 ∈ F) (hZ : IsRandomFlow Z) (hyp : Hyp S φ F Yk P ν Z Y)
    (hlf : ∀ ω, IsLocallyFiniteMeasure (ν 0 ω)) {t : ℝ} (ht : 0 < t) :
    ∃ (ς : ℕ → ℝ) (Ψt : Measure Plane × (FlowTest → ℝ) → Measure Plane),
      (∀ m, 0 < ς m) ∧ (∀ m, ς m ≤ t / 2) ∧ Tendsto ς atTop (𝓝 0) ∧ Measurable Ψt ∧
      (∀ μ (f f' : FlowTest → ℝ), (∀ q : FlowTest, 0 < q.1.1 → q.1.2.1 ≤ t → f q = f' q) →
        Ψt (μ, f) = Ψt (μ, f')) ∧
      (∀ x, IsLocallyFiniteMeasure (Ψt x)) ∧
      Measurable[gT (ν 0) Z t] (fun ω => Ψt (ν 0 ω, fun q => flowPairings Z q ω)) ∧
      ∀ᵐ ω ∂P, ∀ g : C_c(Plane, ℝ),
        Tendsto (fun m => measurePairing (joinAt ν Z 0 (ς m) t ω) g) atTop
          (𝓝 (measurePairing (Ψt (ν 0 ω, fun q => flowPairings Z q ω)) g)) := by
  classical
  set K := CompactExhaustion.choice Plane with hKdef
  have ht0 : ((0 : ℝ≥0) : ℝ) < t := by simpa using ht
  -- the fast sequence
  obtain ⟨e, he⟩ := exists_surjective_nat EvolIndex
  obtain ⟨ς, hς0, hςt, -, hςlim, hcs⟩ := exists_fast_seq (P := P)
    (fun n ς => gam ν Z 0 ς t (evolTest K (e n)))
    (fun n => cauchy_gam hP hS hφ h0 hZ hyp ht0 _ (evolTest_nonneg K (e n))) (half_pos ht)
  have hlt : ∀ m, ((0 : ℝ≥0) : ℝ) + ς m < t := fun m => by
    have := hςt m
    simp only [NNReal.coe_zero, zero_add]
    linarith
  have hpos : ∀ m, 0 < ((0 : ℝ≥0) : ℝ) + ς m := fun m => by simpa using hς0 m
  -- the almost sure event
  have hE : ∀ᵐ ω ∂P, (∀ m j, piecesENN ν Z 0 [(ς m, ((0 : ℝ≥0) : ℝ) + ς m, t)]
      (evolTest K j) ω < ⊤) ∧ ∀ j, CauchySeq fun m => gam ν Z 0 (ς m) t (evolTest K j) ω := by
    refine (ae_all_iff.2 fun m => ae_all_iff.2 fun j =>
      (pieces_one hP hS hφ h0 hZ hyp (hς0 m) (hlt m) _ (evolTest_nonneg K j)).1).and
      (ae_all_iff.2 fun j => ?_)
    obtain ⟨n, rfl⟩ := he j
    exact hcs n
  -- the joins, and their locally finite modifications
  let μm : ℕ → Ω → Measure Plane := fun m => joinAt ν Z 0 (ς m) t
  let μh : ℕ → Ω → PlaneRadonMeasure := fun m =>
    @radonValuedModification Ω Plane (gT (ν 0) Z t) _ _ _ _ _ _ _ K (μm m)
  have hloc : ∀ ω, (∀ m j, piecesENN ν Z 0 [(ς m, ((0 : ℝ≥0) : ℝ) + ς m, t)]
      (evolTest K j) ω < ⊤) → ∀ m, IsLocallyFiniteMeasure (μm m ω) := by
    intro ω h m
    refine (locallyFinite_iff_finite_compactExhaustion K _).2 fun n => ?_
    have := h m (Sum.inr n)
    rw [piecesENN_one] at this
    exact (measure_le_massTest K _ n).trans_lt this
  have hval : ∀ ω m, IsLocallyFiniteMeasure (μm m ω) → (μh m ω).1 = μm m ω :=
    fun ω m h => radonMod_val K (μm m) ω h
  -- the readouts converge, hence so do the joins
  have hconv : ∀ ω, (∀ m j, piecesENN ν Z 0 [(ς m, ((0 : ℝ≥0) : ℝ) + ς m, t)]
      (evolTest K j) ω < ⊤) → (∀ j, CauchySeq fun m => gam ν Z 0 (ς m) t (evolTest K j) ω) →
      ∃ l, Tendsto (fun m => μh m ω) atTop (𝓝 l) := by
    intro ω h1 h2
    refine exists_tendsto_of_readout K _ fun i => ?_
    have e : ∀ m, vaguePairing (μh m ω) (countableVagueTest K i) =
        gam ν Z 0 (ς m) t (evolTest K (Sum.inl (i, true))) ω -
          gam ν Z 0 (ς m) t (evolTest K (Sum.inl (i, false))) ω := by
      intro m
      rw [vaguePairing, PositiveRadonMeasure.measure, hval ω m (hloc ω h1 m)]
      exact pairing_eq_gam_sub (h1 m (Sum.inl (i, true))) (h1 m (Sum.inl (i, false)))
    simp_rw [e]
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (h2 (Sum.inl (i, true)))
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (h2 (Sum.inl (i, false)))
    exact (ha.sub hb).cauchySeq
  -- the limit and its measurability for `gT`
  let νh : Ω → PlaneRadonMeasure := fun ω => limUnder atTop fun m => μh m ω
  have hμm : ∀ m, Measurable[gT (ν 0) Z t] (μm m) := fun m =>
    measurable_join_gT hlf hZ (ς m) (hpos m) (hlt m) le_rfl
  have hνh : Measurable[gT (ν 0) Z t] νh :=
    measurable_limUnder_radon fun m => measurable_radonMod K (hμm m)
  have : PolishSpace PlaneRadonMeasure := polishSpace_positiveRadonMeasure_plane
  obtain ⟨h, hh, hνh_eq⟩ := hνh.exists_eq_measurable_comp
  -- the evolution map
  let Ψt : Measure Plane × (FlowTest → ℝ) → Measure Plane := fun x =>
    (h (x.1, fun q : TestsIn t => x.2 q.1)).1
  have hΨ : ∀ ω, Ψt (ν 0 ω, fun q => flowPairings Z q ω) = (νh ω).1 := fun ω => by
    simp only [Ψt]
    rw [congrFun hνh_eq ω]
    rfl
  refine ⟨ς, Ψt, hς0, fun m => hςt m, hςlim, ?_, ?_, fun x => (h _).2, ?_, ?_⟩
  · exact measurable_subtype_coe.comp (hh.comp (measurable_fst.prodMk
      (measurable_pi_iff.2 fun q : TestsIn t => (measurable_pi_apply q.1).comp measurable_snd)))
  · intro μ f f' hff'
    have : (fun q : TestsIn t => f q.1) = fun q => f' q.1 :=
      funext fun q => hff' q.1 q.2.1 q.2.2
    simp only [Ψt, this]
  · rw [show (fun ω => Ψt (ν 0 ω, fun q => flowPairings Z q ω)) = fun ω => (νh ω).1 from
      funext hΨ]
    exact measurable_subtype_coe.comp hνh
  · filter_upwards [hE] with ω ⟨h1, h2⟩ g
    obtain ⟨l, hl⟩ := hconv ω h1 h2
    have hlim : Tendsto (fun m => μh m ω) atTop (𝓝 (νh ω)) := by
      simp only [νh]
      rw [hl.limUnder_eq]
      exact hl
    rw [hΨ]
    have := (tendsto_vague_iff_forall_test _ _).1 hlim g
    refine this.congr fun m => ?_
    rw [vaguePairing, PositiveRadonMeasure.measure, hval ω m (hloc ω h1 m)]
    rfl

end KPZ.SHF.StationaryProof
