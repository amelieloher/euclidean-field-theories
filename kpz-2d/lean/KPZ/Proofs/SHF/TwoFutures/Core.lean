module

public import KPZ.Statements.SHF.Stationary
public import KPZ.Proofs.SHF.Stationary.Proposition.Basic
public import KPZ.Proofs.SHF.TwoFutures.Evolution
import KPZ.Proofs.SHF.TwoFutures.Start
import KPZ.Proofs.SHF.TwoFutures.Second
import KPZ.Proofs.SHF.TwoFutures.Hyp
import KPZ.Proofs.SHF.Stationary.Proposition.Assembly
import KPZ.Proofs.SHF.Stationary.Proposition.DelayedRemoval
import KPZ.Proofs.SHF.Stationary.Proposition.DelayedLimit
import KPZ.Proofs.SHF.Stationary.Proposition.Flow
import KPZ.Proofs.SHF.Stationary.Proposition.Past
import KPZ.Proofs.SHF.Stationary.Pieces
import KPZ.Proofs.SHF.LimitProps.Independence
import KPZ.Proofs.SHF.Scaling

/-!
# Corollary 4.2 at `θ_*`: Steps 3 and 4 for the two futures at once

`paper-shf/sections/04-stationary.tex:194-196` (proof of Corollary 4.2), in units of `R_*` with
(e.seq). From the joint limit `(ν_0, Z¹, Z²)` of Step 1 (`start_two`):
* `exists_evolutions_two`: for every `t > 0` one evolution map `Ψ_t` for both futures, with the
  joins `ν_0 •_{ς_m} Z^i_{ς_m,t}` converging to `Ψ_t(ν_0, Z^i)` (`exists_evolution_two`);
* `ν^i_t = Ψ_t(ν_0, Z^i)`; (e.hypH) for all times for the first future jointly with the kernels of
  the second (`hyp_univ`), then for the second future jointly with all the observables of the first,
  then all observables of both (`stationaryObs_tendsto_extra`);
* the conclusions of Proposition 4.1 for the first future as in `KPZ.SHF.stationary` (Step 4
  `flow_first`, Step 6 `second_limit_of`, (v) `past_indep`, Step 5 `step5`); `IsTwoFutures` from
  the independence of Step 1 and the single `Ψ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.TwoFuturesProof

open StationaryProof

variable {η : Mollifier} {S₁ S₂ : StationarySequence η (unitLength η (thetaStar η))}
  {φ : ℕ → ℕ} {J₁ J₂ : Type} {Yk₁ : ∀ k, J₁ → S₁.Ω (φ k) → ℝ} {Yk₂ : ∀ k, J₂ → S₂.Ω (φ k) → ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν₀ : Ω → Measure Plane} {Z1 Z2 : Flow Ω} {Y₁ : J₁ → Ω → ℝ} {Y₂ : J₂ → Ω → ℝ}

/-- The evolution maps of Step 3 at the positive times, one for both futures. -/
theorem exists_evolutions_two (hS₁ : IsSeq S₁) (hS₂ : IsSeq S₂) (hφ : StrictMono φ)
    (hZ1 : IsRandomFlow Z1) (hZ2 : IsRandomFlow Z2)
    (hyp1 : Hyp S₁ φ {0} Yk₁ P (fun _ => ν₀) Z1 Y₁)
    (hyp2 : Hyp S₂ φ {0} Yk₂ P (fun _ => ν₀) Z2 Y₂)
    (hlf : ∀ ω, IsLocallyFiniteMeasure (ν₀ ω)) :
    ∃ Ψ' : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane, ∀ t : ℝ≥0, 0 < t →
      Measurable (Ψ' t) ∧
      (∀ μ (f f' : FlowTest → ℝ), (∀ q : FlowTest, 0 < q.1.1 → q.1.2.1 ≤ t → f q = f' q) →
        Ψ' t (μ, f) = Ψ' t (μ, f')) ∧
      (∀ x, IsLocallyFiniteMeasure (Ψ' t x)) ∧
      Measurable[gT ν₀ Z1 t] (fun ω => Ψ' t (ν₀ ω, fun q => flowPairings Z1 q ω)) ∧
      ∃ ς : ℕ → ℝ, (∀ m, 0 < ς m) ∧ (∀ m, ((0 : ℝ≥0) : ℝ) + ς m < t) ∧
        Tendsto ς atTop (𝓝 0) ∧
        (∀ᵐ ω ∂P, ∀ g : C_c(Plane, ℝ),
          Tendsto (fun m => measurePairing (joinAt (fun _ => ν₀) Z1 0 (ς m) t ω) g) atTop
            (𝓝 (measurePairing (Ψ' t (ν₀ ω, fun q => flowPairings Z1 q ω)) g))) ∧
        (∀ᵐ ω ∂P, ∀ g : C_c(Plane, ℝ),
          Tendsto (fun m => measurePairing (joinAt (fun _ => ν₀) Z2 0 (ς m) t ω) g) atTop
            (𝓝 (measurePairing (Ψ' t (ν₀ ω, fun q => flowPairings Z2 q ω)) g))) := by
  have hex : ∀ t : ℝ≥0, 0 < t → ∃ Ψt : Measure Plane × (FlowTest → ℝ) → Measure Plane,
      Measurable Ψt ∧
      (∀ μ (f f' : FlowTest → ℝ), (∀ q : FlowTest, 0 < q.1.1 → q.1.2.1 ≤ t → f q = f' q) →
        Ψt (μ, f) = Ψt (μ, f')) ∧
      (∀ x, IsLocallyFiniteMeasure (Ψt x)) ∧
      Measurable[gT ν₀ Z1 t] (fun ω => Ψt (ν₀ ω, fun q => flowPairings Z1 q ω)) ∧
      ∃ ς : ℕ → ℝ, (∀ m, 0 < ς m) ∧ (∀ m, ((0 : ℝ≥0) : ℝ) + ς m < t) ∧
        Tendsto ς atTop (𝓝 0) ∧
        (∀ᵐ ω ∂P, ∀ g : C_c(Plane, ℝ),
          Tendsto (fun m => measurePairing (joinAt (fun _ => ν₀) Z1 0 (ς m) t ω) g) atTop
            (𝓝 (measurePairing (Ψt (ν₀ ω, fun q => flowPairings Z1 q ω)) g))) ∧
        (∀ᵐ ω ∂P, ∀ g : C_c(Plane, ℝ),
          Tendsto (fun m => measurePairing (joinAt (fun _ => ν₀) Z2 0 (ς m) t ω) g) atTop
            (𝓝 (measurePairing (Ψt (ν₀ ω, fun q => flowPairings Z2 q ω)) g))) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    obtain ⟨ς, Ψt, hς0, hςt, hςlim, hm, hloc, hlf', hgT, hae1, hae2⟩ :=
      exists_evolution_two pieces hS₁ hS₂ hφ hZ1 hZ2 hyp1 hyp2 hlf ht'
    refine ⟨Ψt, hm, hloc, hlf', hgT Z1, ς, hς0, fun m => ?_, hςlim, hae1, hae2⟩
    have := hςt m
    simp only [NNReal.coe_zero, zero_add]
    linarith
  choose! Ψ' hΨ' using hex
  exact ⟨Ψ', hΨ'⟩


section Start

variable {S : TwoFutureSequence η (unitLength η (thetaStar η))} (hdl : ∀ k, S.eps k ≤ S.side k)

/-- (e.hypH) at the time `0` for the first future, jointly with the kernels of the second. -/
theorem hyp_first_zero
    (hfdd : FddTendsto (fun k => S.P (φ k))
      (fun k => Sum.elim (basicObsOn {0} (fun t => S.measure (φ k) t) (S.kernels (φ k)))
        (fun q : FlowTestNonneg => flowPairings
          (kernelFlow η (S.eps (φ k)) (S.v (φ k)) (S.ξ' (φ k))) q.1))
      P (Sum.elim (basicObsOn {0} (fun _ => ν₀) Z1)
        (fun q : FlowTestNonneg => flowPairings Z2 q.1))) :
    Hyp S.toStationarySequence φ {0} (J := FlowTestNonneg)
      (fun k q => flowPairings ((secondSeq S hdl).kernels (φ k)) q.1) P (fun _ => ν₀) Z1
      (fun q => flowPairings Z2 q.1) := by
  refine fddTendsto_reindex hfdd Sum.swap (fun k j => ?_) fun j => ae_of_all _ fun ω => ?_
  · rcases j with q | b
    · filter_upwards [second_kernels S hdl (φ k)] with ω h
      simp only [Sum.swap_inl, Sum.elim_inr, Sum.elim_inl, flowPairings, pairing, h _ _ q.2]
    · exact ae_of_all _ fun ω => rfl
  · rcases j with q | b <;> rfl

/-- (e.hypH) at the time `0` for the second future, jointly with the kernels of the first. -/
theorem hyp_second_zero
    (hfdd : FddTendsto (fun k => S.P (φ k))
      (fun k => Sum.elim (basicObsOn {0} (fun t => S.measure (φ k) t) (S.kernels (φ k)))
        (fun q : FlowTestNonneg => flowPairings
          (kernelFlow η (S.eps (φ k)) (S.v (φ k)) (S.ξ' (φ k))) q.1))
      P (Sum.elim (basicObsOn {0} (fun _ => ν₀) Z1)
        (fun q : FlowTestNonneg => flowPairings Z2 q.1))) :
    Hyp (secondSeq S hdl) φ {0} (J := FlowTestNonneg)
      (fun k q => flowPairings (S.kernels (φ k)) q.1) P (fun _ => ν₀) Z2
      (fun q => flowPairings Z1 q.1) := by
  let σ : FlowTestNonneg ⊕ BasicObsOn {0} → BasicObsOn {0} ⊕ FlowTestNonneg :=
    Sum.elim (fun q => Sum.inl (Sum.inr q)) (Sum.elim (fun q => Sum.inl (Sum.inl q)) Sum.inr)
  refine fddTendsto_reindex hfdd σ (fun k j => ?_) fun j => ae_of_all _ fun ω => ?_
  · rcases j with q | q | q
    · exact ae_of_all _ fun ω => rfl
    · have hq : (q.1.1 : ℝ) = 0 := by rw [mem_singleton_iff.1 q.2, NNReal.coe_zero]
      filter_upwards [second_measure_zero S hdl (φ k)] with ω h
      simp only [σ, Sum.elim_inl, Sum.elim_inr, basicObsOn, hq]
      rw [h]
    · filter_upwards [second_kernels S hdl (φ k)] with ω h
      simp only [σ, Sum.elim_inr, basicObsOn, flowPairings, pairing, h _ _ q.2]
  · rcases j with q | q | q <;> rfl

end Start

/-- The evolution map: the identity at the time `0`, `Ψ'_t` at positive times. -/
@[expose] public noncomputable def evolOf
    (Ψ' : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane) :
    ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane :=
  fun t x => if t = 0 then x.1 else Ψ' t x

theorem evolOf_zero (Ψ' : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane) x :
    evolOf Ψ' 0 x = x.1 := by simp [evolOf]

theorem evolOf_pos (Ψ' : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane) {t : ℝ≥0}
    (ht : 0 < t) (x) : evolOf Ψ' t x = Ψ' t x := by simp [evolOf, ht.ne']

/-- The evolution map is an evolution map. -/
theorem isEvolutionMap_evolOf {Ψ' : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    (hm : ∀ t : ℝ≥0, 0 < t → Measurable (Ψ' t))
    (hloc : ∀ t : ℝ≥0, 0 < t → ∀ μ (f f' : FlowTest → ℝ),
      (∀ q : FlowTest, 0 < q.1.1 → q.1.2.1 ≤ t → f q = f' q) → Ψ' t (μ, f) = Ψ' t (μ, f')) :
    IsEvolutionMap (evolOf Ψ') := by
  refine ⟨fun t => ?_, fun t μ f g hfg => ?_⟩
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · rw [show evolOf Ψ' 0 = Prod.fst from funext (evolOf_zero Ψ')]
      exact measurable_fst
    · rw [show evolOf Ψ' t = Ψ' t from funext (evolOf_pos Ψ' ht)]
      exact hm t ht
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · rw [evolOf_zero, evolOf_zero]
    · rw [evolOf_pos Ψ' ht, evolOf_pos Ψ' ht]
      exact hloc t ht μ f g hfg

/-- The measures `ν_t = Ψ_t(ν_0, Z)`. -/
@[expose] public noncomputable def futureOf
    (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane) (ν₀ : Ω → Measure Plane)
    (Z : Flow Ω) : ℝ≥0 → Ω → Measure Plane :=
  fun t ω => Ψ t (ν₀ ω, fun q => flowPairings Z q ω)

omit [MeasurableSpace Ω] in
theorem futureOf_zero (Ψ' : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane)
    (ν₀ : Ω → Measure Plane) (Z : Flow Ω) : futureOf (evolOf Ψ') ν₀ Z 0 = ν₀ := by
  funext ω
  simp [futureOf, evolOf]

omit [MeasurableSpace Ω] in
theorem futureOf_pos {Ψ' : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    (Z : Flow Ω) {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    futureOf (evolOf Ψ') ν₀ Z t ω = Ψ' t (ν₀ ω, fun q => flowPairings Z q ω) :=
  evolOf_pos Ψ' ht _

omit [MeasurableSpace Ω] in
/-- The measures `ν_t = Ψ_t(ν_0, Z)` are locally finite. -/
theorem futureOf_lf {Ψ' : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    (hlf : ∀ ω, IsLocallyFiniteMeasure (ν₀ ω))
    (hΨ : ∀ t : ℝ≥0, 0 < t → ∀ x, IsLocallyFiniteMeasure (Ψ' t x)) (Z : Flow Ω) (t : ℝ≥0)
    (ω : Ω) : IsLocallyFiniteMeasure (futureOf (evolOf Ψ') ν₀ Z t ω) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · rw [futureOf_zero]
    exact hlf ω
  · rw [futureOf_pos Z ht]
    exact hΨ t ht _

omit [IsProbabilityMeasure P] in
/-- The evolution of Step 3 at a positive time for `ν_t = Ψ_t(ν_0, Z)`. -/
theorem isEvolAt_futureOf {Ψ' : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane}
    {Z : Flow Ω} {t : ℝ≥0} (ht : 0 < t)
    (h : ∃ ς : ℕ → ℝ, (∀ m, 0 < ς m) ∧ (∀ m, ((0 : ℝ≥0) : ℝ) + ς m < t) ∧
      Tendsto ς atTop (𝓝 0) ∧ ∀ᵐ ω ∂P, ∀ g : C_c(Plane, ℝ),
        Tendsto (fun m => measurePairing (joinAt (fun _ => ν₀) Z 0 (ς m) t ω) g) atTop
          (𝓝 (measurePairing (Ψ' t (ν₀ ω, fun q => flowPairings Z q ω)) g))) :
    IsEvolAt P (futureOf (evolOf Ψ') ν₀ Z) Z t := by
  obtain ⟨ς, h0, h1, h2, hae⟩ := h
  refine ⟨ς, h0, h1, h2, ?_⟩
  filter_upwards [hae] with ω hω g
  have e : ∀ m, joinAt (futureOf (evolOf Ψ') ν₀ Z) Z 0 (ς m) t ω =
      joinAt (fun _ => ν₀) Z 0 (ς m) t ω := fun m => by
    simp only [joinAt, futureOf_zero]
  simp only [e, futureOf_pos Z ht]
  exact hω g

/-- **Corollary 4.2 (two futures) at `θ_*`**, in units of `R_*` with (e.seq)
(`04-stationary.tex:57-63`, proof `:194-196`). -/
public theorem twoFutures_star {S : TwoFutureSequence η (unitLength η (thetaStar η))}
    (hS : IsSeq S.toStationarySequence) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (ν1 ν2 : ℝ≥0 → Ω → Measure Plane) (Z1 Z2 : Flow Ω)
        (Ψ : ℝ≥0 → Measure Plane × (FlowTest → ℝ) → Measure Plane),
        TwoFutureConclusions η (thetaStar η) S (φ ∘ ψ) P ν1 ν2 Z1 Z2 Ψ := by
  classical
  have hdl : ∀ k, S.eps k ≤ S.side k := fun k =>
    (eps_lt_one S.toStationarySequence k).le.trans (by linarith [hS.side_ge k])
  have hS₂ : IsSeq (secondSeq S hdl) := ⟨hS.v_le, hS.side_ge⟩
  obtain ⟨ψ, hψ, Ω, mΩ, P, hPr, ν₀, Z1, Z2, hν₀, hlf₀, hZ1, hZ2, hlp, hla, hind, hind12, hlaw,
    hfdd⟩ := start_two hS hφ
  have hφ' : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hyp1₀ := hyp_first_zero (φ := φ ∘ ψ) hdl hfdd
  have hyp2₀ := hyp_second_zero (φ := φ ∘ ψ) hdl hfdd
  obtain ⟨Ψ', hΨ'⟩ := exists_evolutions_two hS hS₂ hφ' hZ1 hZ2 hyp1₀ hyp2₀ hlf₀
  let Ψ := evolOf Ψ'
  let ν1 := futureOf Ψ ν₀ Z1
  let ν2 := futureOf Ψ ν₀ Z2
  have h10 : ν1 0 = ν₀ := futureOf_zero Ψ' ν₀ Z1
  have h20 : ν2 0 = ν₀ := futureOf_zero Ψ' ν₀ Z2
  have hlf1 : ∀ t ω, IsLocallyFiniteMeasure (ν1 t ω) :=
    futureOf_lf hlf₀ (fun t ht => (hΨ' t ht).2.2.1) Z1
  have hlf2 : ∀ t ω, IsLocallyFiniteMeasure (ν2 t ω) :=
    futureOf_lf hlf₀ (fun t ht => (hΨ' t ht).2.2.1) Z2
  have hev1 : ∀ t : ℝ≥0, 0 < t → IsEvolAt P ν1 Z1 t := fun t ht => by
    obtain ⟨ς, a, b, c, d, -⟩ := (hΨ' t ht).2.2.2.2
    exact isEvolAt_futureOf ht ⟨ς, a, b, c, d⟩
  have hev2 : ∀ t : ℝ≥0, 0 < t → IsEvolAt P ν2 Z2 t := fun t ht => by
    obtain ⟨ς, a, b, c, -, e⟩ := (hΨ' t ht).2.2.2.2
    exact isEvolAt_futureOf ht ⟨ς, a, b, c, e⟩
  have hΨev : IsEvolutionMap Ψ :=
    isEvolutionMap_evolOf (fun t ht => (hΨ' t ht).1) (fun t ht => (hΨ' t ht).2.1)
  -- (e.hypH) for all times: the first future jointly with the kernels of the second
  have hyp1 := hyp_univ pieces hS hφ' hZ1 hlf1 hev1 (hyp_congr_zero h10.symm hyp1₀)
  -- the second future jointly with the observables of (e.hypH) of the first
  have hyp2₀' : Hyp (secondSeq S hdl) (φ ∘ ψ) {0} (J := BasicObsOn univ)
      (fun k => basicObsOn univ (fun t => S.measure (φ (ψ k)) t) (S.kernels (φ (ψ k)))) P ν2 Z2
      (basicObsOn univ ν1 Z1) := by
    let σ : BasicObsOn univ ⊕ BasicObsOn {0} → FlowTestNonneg ⊕ BasicObsOn univ :=
      Sum.elim Sum.inr (Sum.elim (fun q => Sum.inr (Sum.inl ⟨q.1, mem_univ _⟩)) Sum.inl)
    refine fddTendsto_reindex hyp1 σ (fun k j => ?_) fun j => ae_of_all _ fun ω => ?_
    · rcases j with q | q | q
      · exact ae_of_all _ fun ω => rfl
      · have hq : (q.1.1 : ℝ) = 0 := by rw [mem_singleton_iff.1 q.2, NNReal.coe_zero]
        filter_upwards [second_measure_zero S hdl ((φ ∘ ψ) k)] with ω h
        simp only [σ, Sum.elim_inl, Sum.elim_inr, basicObsOn, hq]
        rw [h]
      · exact ae_of_all _ fun ω => rfl
    · rcases j with q | q | q
      · rfl
      · have hq : q.1.1 = 0 := q.2
        simp only [σ, Sum.elim_inl, Sum.elim_inr, basicObsOn, hq, h10, h20]
      · rfl
  have hyp2 := hyp_univ pieces hS₂ hφ' hZ2 hlf2 hev2 hyp2₀'
  have obs2 := stationaryObs_tendsto_extra pieces hS₂ hφ' hZ2 hyp2
  have obs12 := stationaryObs_tendsto_extra pieces hS hφ' hZ1 (fddTendsto_swap obs2)
  have obs1 : FddTendsto (fun k => S.P ((φ ∘ ψ) k))
      (fun k => stationaryObs (fun t => S.measure ((φ ∘ ψ) k) t) (S.kernels ((φ ∘ ψ) k))) P
      (stationaryObs ν1 Z1) :=
    fddTendsto_reindex obs12 Sum.inr (fun k j => ae_of_all _ fun ω => rfl)
      fun j => ae_of_all _ fun ω => rfl
  have hrd : Measurable fun ω => (ν₀ ω, fun q => flowPairings Z1 q ω) :=
    hν₀.prodMk (measurable_pi_iff.2 fun q => measurable_flowPairings hZ1.measurable q)
  have hind1 : Indep (measureSigma ν₀) (flowSigma Z1 univ) P :=
    indep_of_indep_of_le_right hind le_sup_left
  have hZref : IsRefLimitPoint η P Z1 := by
    obtain ⟨Z₀, hZ₀, hZeq⟩ := hlp
    rw [unitLength_thetaStar, dilate_one] at hZeq
    rw [hZeq]
    exact hZ₀
  have h5 := step5 hS hφ' obs1
  refine ⟨ψ, hψ, Ω, mΩ, P, hPr, ν1, ν2, Z1, Z2, Ψ, ⟨⟨hlp, hla, obs1⟩,
    fun t => (hΨev.measurable t).comp hrd, ?_, hΨev, fun t => ae_of_all _ fun ω => ?_,
    fun s t hst => ⟨flow_first pieces hS hφ' hZ1 hlf1 hyp1 hst,
      second_limit_of (delayedRemovalBound η) pieces hS hφ' (mem_univ s) (mem_univ t) hZ1 hyp1 hst
        (hlf1 t)⟩, fun s => ?_, h5.1, h5.2.1, h5.2.2⟩, ?_,
    ae_of_all _ fun ω => by rw [h10, h20], ?_⟩
  · rw [h10]
    exact hind1
  · show Ψ t (ν₀ ω, _) = Ψ t (ν1 0 ω, _)
    rw [h10]
  · refine past_indep hν₀ hZ1 h10 (fun u hu => ?_) hind1 s (limitIndependence η Ω P Z1 hZref s)
    rw [show ν1 u = fun ω => Ψ' u (ν₀ ω, fun q => flowPairings Z1 q ω) from
      funext (futureOf_pos Z1 hu)]
    exact (hΨ' u hu).2.2.2.1
  · refine ⟨rfl, fun n j => rfl, hlaw, hZ1, hZ2, h10 ▸ hν₀, h10 ▸ hind, hind12,
      fun t => ae_of_all _ fun ω => ?_, fun t => ae_of_all _ fun ω => ?_⟩
    · show Ψ t (ν₀ ω, _) = Ψ t (ν1 0 ω, _)
      rw [h10]
    · show Ψ t (ν₀ ω, _) = Ψ t (ν1 0 ω, _)
      rw [h10]
  · refine fddTendsto_reindex obs12 Sum.swap (fun k j => ?_) fun j => ae_of_all _ fun ω => ?_
    · rcases j with j | j
      · exact ae_of_all _ fun ω => rfl
      · exact second_obs S hdl (φ (ψ k)) j
    · rcases j with j | j <;> rfl

end KPZ.SHF.TwoFuturesProof
