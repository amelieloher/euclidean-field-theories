module

public import KPZ.Proofs.SHF.Stationary.Proposition.EvolNumbers
public import KPZ.Proofs.SHF.Stationary.Proposition.EvolSetup
public import KPZ.Proofs.SHF.Stationary.Proposition.EvolTests
import KPZ.Proofs.SHF.Stationary.Proposition.Cauchy
import Mathlib.MeasureTheory.Function.FactorsThrough
import KPZ.Proofs.Foundations.RandomMeasure.PlanePairInterface

/-!
# Corollary 4.2, Step 3 for two futures: one evolution map `Ψ_t`

`paper-shf/sections/04-stationary.tex:194`: "Steps 3 and 4 of the proof above, applied to the two
futures at once, give the joint convergence, with the limits `Ψ_t(ν_0, Z^i)`: the map `Ψ_t` is the
same for `i = 1, 2`, because the pairs `(ν^{(k)}_0, 𝒵^{pl,(k),i})` have the same law."

`exists_evolution_two`: under (e.hypH) at the time `0` for two stationary sequences along `φ`,
with the same `ν_0` and flows `Z¹`, `Z²`, there are one sequence `ς_m → 0` and one measurable map
`Ψ_t` of `(ν_0, (Z_q)_{0 < s_q, t_q ≤ t})` such that, almost surely, for `i = 1, 2`,
`(ν_0 •_{ς_m} Z^i_{ς_m,t})(g) → Ψ_t(ν_0, Z^i)(g)` for every test `g`.

Route: the construction of `StationaryProof.exists_evolution` (Step 3 of Proposition 4.1), run on
the doubled space `Ω × Bool` with the flow `Z¹` on `Ω × {true}` and `Z²` on `Ω × {false}`. The
fast sequence is chosen for both futures at once (`exists_fast_seq` with the tests of both), the
limit of the joins is measurable for the σ-algebra of `(ν_0, (Z_q)_{q ∈ T_t})` on the doubled
space, and one Doob–Dynkin factorisation gives `Ψ_t` for both futures. In the paper the same map
for both futures is justified by the equality of the laws; here it is built into the construction.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set KPZ.RandomMeasure
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.TwoFuturesProof

open StationaryProof

/-- The index set of the nonnegative tests of the construction (copied from `EvolMeasure.lean`,
private there). -/
abbrev EvolIndex : Type := (((ℕ × ℕ) ⊕ ℕ) × Bool) ⊕ ℕ

/-- The nonnegative tests of the construction: the two parts of the countable readout tests,
and the mass tests (copied from `EvolMeasure.lean`). -/
noncomputable def evolTest (K : CompactExhaustion Plane) : EvolIndex → C_c(Plane, ℝ)
  | .inl (i, true) => StationaryProof.posPart (countableVagueTest K i)
  | .inl (i, false) => StationaryProof.posPart (-countableVagueTest K i)
  | .inr n => vagueMassTest K n

theorem evolTest_nonneg (K : CompactExhaustion Plane) (j : EvolIndex) (x : Plane) :
    0 ≤ evolTest K j x := by
  rcases j with ⟨i, _ | _⟩ | n
  · exact StationaryProof.posPart_nonneg _ _
  · exact StationaryProof.posPart_nonneg _ _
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

/-- The flow `Z¹` on `Ω × {true}` and `Z²` on `Ω × {false}`. -/
@[expose] public def flowTwo {Ω : Type*} (Z1 Z2 : Flow Ω) : Flow (Ω × Bool) :=
  fun s t p => cond p.2 Z1 Z2 s t p.1

/-- The doubled flow is a random flow. -/
public theorem isRandomFlow_flowTwo {Ω : Type*} [MeasurableSpace Ω] {Z1 Z2 : Flow Ω}
    (hZ1 : IsRandomFlow Z1) (hZ2 : IsRandomFlow Z2) : IsRandomFlow (flowTwo Z1 Z2) where
  measurable s t := measurable_from_prod_countable_left fun b => by
    cases b
    · exact hZ2.measurable s t
    · exact hZ1.measurable s t
  locallyFinite s t hst p := by
    rcases p with ⟨ω, _ | _⟩
    · exact hZ2.locallyFinite s t hst ω
    · exact hZ1.locallyFinite s t hst ω

variable {η : Mollifier} {S₁ S₂ : StationarySequence η (unitLength η (thetaStar η))}
  {φ : ℕ → ℕ} {J₁ J₂ : Type} {Yk₁ : ∀ k, J₁ → S₁.Ω (φ k) → ℝ} {Yk₂ : ∀ k, J₂ → S₂.Ω (φ k) → ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : ℝ≥0 → Ω → Measure Plane} {Z1 Z2 : Flow Ω} {Y₁ : J₁ → Ω → ℝ} {Y₂ : J₂ → Ω → ℝ}

/-- **Step 3 for two futures, the measure `ν_t`**, with one map `Ψ_t` for both futures. -/
public theorem exists_evolution_two (hP : Pieces.Stmt) (hS₁ : IsSeq S₁) (hS₂ : IsSeq S₂)
    (hφ : StrictMono φ) (hZ1 : IsRandomFlow Z1) (hZ2 : IsRandomFlow Z2)
    (hyp1 : Hyp S₁ φ {0} Yk₁ P ν Z1 Y₁) (hyp2 : Hyp S₂ φ {0} Yk₂ P ν Z2 Y₂)
    (hlf : ∀ ω, IsLocallyFiniteMeasure (ν 0 ω)) {t : ℝ} (ht : 0 < t) :
    ∃ (ς : ℕ → ℝ) (Ψt : Measure Plane × (FlowTest → ℝ) → Measure Plane),
      (∀ m, 0 < ς m) ∧ (∀ m, ς m ≤ t / 2) ∧ Tendsto ς atTop (𝓝 0) ∧ Measurable Ψt ∧
      (∀ μ (f f' : FlowTest → ℝ), (∀ q : FlowTest, 0 < q.1.1 → q.1.2.1 ≤ t → f q = f' q) →
        Ψt (μ, f) = Ψt (μ, f')) ∧
      (∀ x, IsLocallyFiniteMeasure (Ψt x)) ∧
      (∀ Z : Flow Ω, Measurable[gT (ν 0) Z t] (fun ω => Ψt (ν 0 ω, fun q => flowPairings Z q ω))) ∧
      (∀ᵐ ω ∂P, ∀ g : C_c(Plane, ℝ),
        Tendsto (fun m => measurePairing (joinAt ν Z1 0 (ς m) t ω) g) atTop
          (𝓝 (measurePairing (Ψt (ν 0 ω, fun q => flowPairings Z1 q ω)) g))) ∧
      (∀ᵐ ω ∂P, ∀ g : C_c(Plane, ℝ),
        Tendsto (fun m => measurePairing (joinAt ν Z2 0 (ς m) t ω) g) atTop
          (𝓝 (measurePairing (Ψt (ν 0 ω, fun q => flowPairings Z2 q ω)) g))) := by
  classical
  set K := CompactExhaustion.choice Plane with hKdef
  have ht0 : ((0 : ℝ≥0) : ℝ) < t := by simpa using ht
  let Zb : Bool → Flow Ω := fun b => cond b Z1 Z2
  -- one fast sequence for the tests of both futures
  obtain ⟨e, he⟩ := exists_surjective_nat (Bool × EvolIndex)
  have hcau : ∀ n, CauchyInProb P (fun ς => gam ν (Zb (e n).1) 0 ς t (evolTest K (e n).2)) := by
    intro n
    generalize e n = p
    rcases p with ⟨_ | _, j⟩
    · exact cauchy_gam hP hS₂ hφ (mem_singleton 0) hZ2 hyp2 ht0 _ (evolTest_nonneg K j)
    · exact cauchy_gam hP hS₁ hφ (mem_singleton 0) hZ1 hyp1 ht0 _ (evolTest_nonneg K j)
  obtain ⟨ς, hς0, hςt, -, hςlim, hcs⟩ := exists_fast_seq (P := P)
    (fun n ς => gam ν (Zb (e n).1) 0 ς t (evolTest K (e n).2)) hcau (half_pos ht)
  have hlt : ∀ m, ((0 : ℝ≥0) : ℝ) + ς m < t := fun m => by
    have := hςt m
    simp only [NNReal.coe_zero, zero_add]
    linarith
  have hpos : ∀ m, 0 < ((0 : ℝ≥0) : ℝ) + ς m := fun m => by simpa using hς0 m
  -- the almost sure events, one for each future
  have hE : ∀ b : Bool, ∀ᵐ ω ∂P, (∀ m j, piecesENN ν (Zb b) 0
      [(ς m, ((0 : ℝ≥0) : ℝ) + ς m, t)] (evolTest K j) ω < ⊤) ∧
      ∀ j, CauchySeq fun m => gam ν (Zb b) 0 (ς m) t (evolTest K j) ω := by
    intro b
    refine (ae_all_iff.2 fun m => ae_all_iff.2 fun j => ?_).and (ae_all_iff.2 fun j => ?_)
    · cases b
      · exact (pieces_one hP hS₂ hφ (mem_singleton 0) hZ2 hyp2 (hς0 m) (hlt m) _
          (evolTest_nonneg K j)).1
      · exact (pieces_one hP hS₁ hφ (mem_singleton 0) hZ1 hyp1 (hς0 m) (hlt m) _
          (evolTest_nonneg K j)).1
    · obtain ⟨n, hn⟩ := he (b, j)
      have := hcs n
      rw [hn] at this
      exact this
  -- the doubled space
  let ν' : ℝ≥0 → Ω × Bool → Measure Plane := fun s p => ν s p.1
  let Z' : Flow (Ω × Bool) := flowTwo Z1 Z2
  have hZ' : IsRandomFlow Z' := isRandomFlow_flowTwo hZ1 hZ2
  have hlf' : ∀ p, IsLocallyFiniteMeasure (ν' 0 p) := fun p => hlf p.1
  have hpieces : ∀ (p : Ω × Bool) m j, piecesENN ν' Z' 0 [(ς m, ((0 : ℝ≥0) : ℝ) + ς m, t)]
      (evolTest K j) p = piecesENN ν (Zb p.2) 0 [(ς m, ((0 : ℝ≥0) : ℝ) + ς m, t)]
      (evolTest K j) p.1 := fun p m j => rfl
  have hgam : ∀ (p : Ω × Bool) m j, gam ν' Z' 0 (ς m) t (evolTest K j) p =
      gam ν (Zb p.2) 0 (ς m) t (evolTest K j) p.1 := fun p m j => rfl
  -- the joins on the doubled space, and their locally finite modifications
  let μm : ℕ → Ω × Bool → Measure Plane := fun m => joinAt ν' Z' 0 (ς m) t
  let μh : ℕ → Ω × Bool → PlaneRadonMeasure := fun m =>
    @radonValuedModification (Ω × Bool) Plane (gT (ν' 0) Z' t) _ _ _ _ _ _ _ K (μm m)
  have hloc : ∀ p : Ω × Bool, (∀ m j, piecesENN ν' Z' 0 [(ς m, ((0 : ℝ≥0) : ℝ) + ς m, t)]
      (evolTest K j) p < ⊤) → ∀ m, IsLocallyFiniteMeasure (μm m p) := by
    intro p h m
    refine (locallyFinite_iff_finite_compactExhaustion K _).2 fun n => ?_
    have := h m (Sum.inr n)
    rw [piecesENN_one] at this
    exact (measure_le_massTest K _ n).trans_lt this
  have hval : ∀ p m, IsLocallyFiniteMeasure (μm m p) → (μh m p).1 = μm m p :=
    fun p m h => radonMod_val K (μm m) p h
  have hconv : ∀ p : Ω × Bool, (∀ m j, piecesENN ν' Z' 0 [(ς m, ((0 : ℝ≥0) : ℝ) + ς m, t)]
      (evolTest K j) p < ⊤) → (∀ j, CauchySeq fun m => gam ν' Z' 0 (ς m) t (evolTest K j) p) →
      ∃ l, Tendsto (fun m => μh m p) atTop (𝓝 l) := by
    intro p h1 h2
    refine exists_tendsto_of_readout K _ fun i => ?_
    have e : ∀ m, vaguePairing (μh m p) (countableVagueTest K i) =
        gam ν' Z' 0 (ς m) t (evolTest K (Sum.inl (i, true))) p -
          gam ν' Z' 0 (ς m) t (evolTest K (Sum.inl (i, false))) p := by
      intro m
      rw [vaguePairing, PositiveRadonMeasure.measure, hval p m (hloc p h1 m)]
      exact pairing_eq_gam_sub (h1 m (Sum.inl (i, true))) (h1 m (Sum.inl (i, false)))
    simp_rw [e]
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (h2 (Sum.inl (i, true)))
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (h2 (Sum.inl (i, false)))
    exact (ha.sub hb).cauchySeq
  -- the limit, its measurability and the factorisation
  let νh : Ω × Bool → PlaneRadonMeasure := fun p => limUnder atTop fun m => μh m p
  have hμm : ∀ m, Measurable[gT (ν' 0) Z' t] (μm m) := fun m =>
    measurable_join_gT hlf' hZ' (ς m) (hpos m) (hlt m) le_rfl
  have hνh : Measurable[gT (ν' 0) Z' t] νh :=
    measurable_limUnder_radon fun m => measurable_radonMod K (hμm m)
  have : PolishSpace PlaneRadonMeasure := polishSpace_positiveRadonMeasure_plane
  obtain ⟨h, hh, hνh_eq⟩ := hνh.exists_eq_measurable_comp
  let Ψt : Measure Plane × (FlowTest → ℝ) → Measure Plane := fun x =>
    (h (x.1, fun q : TestsIn t => x.2 q.1)).1
  have hΨ : ∀ p : Ω × Bool, Ψt (ν 0 p.1, fun q => flowPairings (Zb p.2) q p.1) = (νh p).1 :=
    fun p => by
      simp only [Ψt]
      rw [congrFun hνh_eq p]
      rcases p with ⟨ω, _ | _⟩ <;> rfl
  -- the almost sure limits
  have hlim : ∀ b : Bool, ∀ᵐ ω ∂P, ∀ g : C_c(Plane, ℝ),
      Tendsto (fun m => measurePairing (joinAt ν (Zb b) 0 (ς m) t ω) g) atTop
        (𝓝 (measurePairing (Ψt (ν 0 ω, fun q => flowPairings (Zb b) q ω)) g)) := by
    intro b
    filter_upwards [hE b] with ω ⟨h1, h2⟩ g
    have h1' : ∀ m j, piecesENN ν' Z' 0 [(ς m, ((0 : ℝ≥0) : ℝ) + ς m, t)]
        (evolTest K j) (ω, b) < ⊤ := fun m j => by rw [hpieces]; exact h1 m j
    have h2' : ∀ j, CauchySeq fun m => gam ν' Z' 0 (ς m) t (evolTest K j) (ω, b) :=
      fun j => by simp only [hgam]; exact h2 j
    obtain ⟨l, hl⟩ := hconv (ω, b) h1' h2'
    have hlim : Tendsto (fun m => μh m (ω, b)) atTop (𝓝 (νh (ω, b))) := by
      simp only [νh]
      rw [hl.limUnder_eq]
      exact hl
    rw [hΨ (ω, b)]
    have := (tendsto_vague_iff_forall_test _ _).1 hlim g
    refine this.congr fun m => ?_
    rw [vaguePairing, PositiveRadonMeasure.measure, hval (ω, b) m (hloc (ω, b) h1' m)]
    rfl
  refine ⟨ς, Ψt, hς0, fun m => hςt m, hςlim, ?_, ?_, fun x => (h _).2, fun Z => ?_, hlim true,
    hlim false⟩
  · exact measurable_subtype_coe.comp (hh.comp (measurable_fst.prodMk
      (measurable_pi_iff.2 fun q : TestsIn t => (measurable_pi_apply q.1).comp measurable_snd)))
  · intro μ f f' hff'
    have : (fun q : TestsIn t => f q.1) = fun q => f' q.1 :=
      funext fun q => hff' q.1 q.2.1 q.2.2
    simp only [Ψt, this]
  · exact measurable_subtype_coe.comp (hh.comp (comap_measurable (readT (ν 0) Z t)))

end KPZ.SHF.TwoFuturesProof
