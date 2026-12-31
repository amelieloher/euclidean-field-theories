module

public import Phi44Eps.Statements.S15.DynamicsStatements
import Phi44Eps.Proofs.S15.LocalLimits.Moments
import Phi44Eps.Proofs.S15.LocalLimits.Pairing
import Phi44Eps.Proofs.S15.LocalLimits.Source
import Phi44Eps.Proofs.S15.LocalLimits.Uniform
import Phi44Eps.Proofs.S5.FreeInequalities.Linear
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S5.Limits.Torus
import Phi44Eps.Proofs.S5.Sources.Local
import Phi44Eps.Proofs.S5.Threshold.Divergence

/-!
# The critical field is the critical limit of the fields on tori

Paper `paper/phi44eps.tex`, lines 5463–5468, with e.vol.l1. The target is `criticalLimitOfMoments`.

The susceptibility is infinite at `λ_c` without cutoff, so Lemma 5.8(ii) does not apply there. The critical limit is an iterated limit: at a fixed `λ > λ_c` the susceptibility is finite, and the laws on
the tori converge to the free state (Lemma 5.8(ii)); as `λ ↓ λ_c` the free states converge to the critical field (Lemma 5.8(i)). The second moments are bounded for all `λ ≥ λ_c`, so the sums over the
sites pass to the limit by dominated convergence.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace LocalLimits

variable {ε : ℝ} {g : ℝ≥0∞}

private theorem convergesLocally_critical (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) :
    ConvergesLocally (fun q : ℝ × ℕ+ => torusFieldLaw q.2 ε g q.1 ⊤ 0) (criticalLimit ε g) (criticalLaw ε g) := by
  have hgb := Threshold.isFerroParam_criticalMass hε hg
  have h := convergesLocally_mass hε hg
  rw [cutLawTop_top] at h
  refine convergesLocally_curry (μ := fun q : ℝ × ℕ+ => torusFieldLaw q.2 ε g q.1 ⊤ 0) ?_ h
  filter_upwards [nhdsWithin_le_nhds (Threshold.eventually_isFerroParam hgb), self_mem_nhdsWithin] with lam h1 h2
  have hχ : chiTop ε g lam ⊤ < ⊤ := by
    rw [chiTop_top]
    exact (susceptibilityThresholdDivergence ε hε g hg).2.1 lam h1 h2
  exact (((freeLawLimitsParameters ε g lam ⊤ hχ).1 ℕ+ atTop _ _ _ _ (paramsConverge_of_tendsto hε h1 ENNReal.zero_lt_top tendsto_const_nhds tendsto_const_nhds)).2.2.2
    (fun n => (n : ℕ)) tendsto_PNat_val_atTop_atTop).1

private theorem memLp_apply {X : Type*} [Countable X] {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (x : X) : MemLp (fun φ : X → ℝ => φ x) 2 μ :=
  (GrowingSource.isLocal_apply x).memLp hμ

private theorem measurable_periodic (n : ℕ) : Measurable fun (φ : TorusField n) (x : Site) => φ (torusProj n x) :=
  Measurable.of_eval fun x => measurable_pi_apply (torusProj n x)

/-- The law of the periodic field on `ℤ³`. -/
private noncomputable def periodicLaw (ε : ℝ) (g : ℝ≥0∞) (q : ℝ × ℕ+) : Measure Field := (torusLaw q.2 ε g q.1 0 0).map fun φ x => φ (torusProj q.2 x)

private theorem periodic_facts (hg : 0 < g) {M : ℝ} {q : ℝ × ℕ+} (h : ∀ x : TorusSite q.2, ∫ φ, φ x ^ 2 ∂torusLaw q.2 ε g q.1 0 0 ≤ M) :
    IsProbabilityMeasure (periodicLaw ε g q) ∧ SecondMomentsLe (periodicLaw ε g q) M := by
  have hE := hasExpMoments_torusLaw (ε := ε) hg q.2 q.1
  have hm := measurable_periodic (q.2 : ℕ)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hE.1, fun x => ⟨?_, ?_⟩⟩
  · exact (memLp_map_measure_iff (measurable_pi_apply x).aestronglyMeasurable hm.aemeasurable).2 (memLp_apply hE _)
  · rw [periodicLaw, integral_map hm.aemeasurable ((measurable_pi_apply x).pow_const 2).aestronglyMeasurable]
    exact h _

private theorem pairMoment_periodic {q : ℝ × ℕ+} {x y : Site} (hx : InTorusCube q.2 x) (hy : InTorusCube q.2 y) :
    pairMoment (torusFieldLaw q.2 ε g q.1 ⊤ 0) x y = pairMoment (periodicLaw ε g q) x y := by
  have hc : Measurable fun φ : Field => φ x * φ y := (measurable_pi_apply x).mul (measurable_pi_apply y)
  have h0 : restrictToTorus (q.2 : ℕ) 0 = 0 := rfl
  rw [pairMoment, pairMoment, periodicLaw, torusFieldLaw, h0, torusCutLawTop_top, integral_map (measurable_torusToField _).aemeasurable hc.aestronglyMeasurable,
    integral_map (measurable_periodic _).aemeasurable hc.aestronglyMeasurable]
  simp only [torusToField, hx, hy, ite_true]

private theorem tendsto_pairMoment_periodic (h : ConvergesLocally (fun q : ℝ × ℕ+ => torusFieldLaw q.2 ε g q.1 ⊤ 0) (criticalLimit ε g) (criticalLaw ε g)) (x y : Site) :
    Tendsto (fun q => pairMoment (periodicLaw ε g q) x y) (criticalLimit ε g) (𝓝 (pairMoment (criticalLaw ε g) x y)) := by
  classical
  have hx : x ∈ ({x, y} : Finset Site) := by simp
  have hy : y ∈ ({x, y} : Finset Site) := by simp
  have hl : GrowingSource.IsLocal fun z : ({x, y} : Finset Site) → ℝ => z ⟨x, hx⟩ * z ⟨y, hy⟩ := (GrowingSource.isLocal_apply _).mul (GrowingSource.isLocal_apply _)
  refine (h {x, y} _ hl.continuous hl.expBounded).2.2.congr' ?_
  filter_upwards [Limits.eventually_cube (tendsto_criticalLimit_snd (ε := ε) (g := g)) {x, y}] with q hq
  exact pairMoment_periodic (hq x hx) (hq y hy)

end LocalLimits

open LocalLimits

/-- **The critical field is the critical limit of the fields on tori** (lines 5463–5468, with e.vol.l1). -/
theorem criticalLimitOfMoments : Phi44Eps.CriticalLimitOfMoments.Stmt := by
  intro ε hε' g hg
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε'.1.le, hε'.2⟩
  have hgb := Threshold.isFerroParam_criticalMass hε hg
  have hloc := convergesLocally_critical hε hg
  obtain ⟨M, hM⟩ := exists_secondMoment_bound hε g
  have hcrit : cutLawTop ε g (criticalMass ε g) ⊤ 0 = criticalLaw ε g := cutLawTop_top ε g _ 0
  obtain ⟨hex, hE, -⟩ := freeState_facts hε hgb
  rw [hcrit] at hE
  have hP := hE.1
  have hbound : ∀ᶠ q : ℝ × ℕ+ in criticalLimit ε g, ∀ x : TorusSite q.2, ∫ φ, φ x ^ 2 ∂torusLaw q.2 ε g q.1 0 0 ≤ M := by
    filter_upwards [tendsto_criticalLimit_fst.eventually (nhdsWithin_le_nhds (Threshold.eventually_isFerroParam hgb)),
      tendsto_criticalLimit_fst.eventually self_mem_nhdsWithin] with q h1 h2
    exact (hM q.1 (le_of_lt h2) h1).1 q.2
  have hC : SecondMomentsLe (criticalLaw ε g) M := fun x => ⟨memLp_apply hE x, by
    have := (hM _ le_rfl hgb).2 x
    rwa [hcrit] at this⟩
  refine ⟨by simpa [CutLawTopExists, cutKernelTop] using hex, hloc, ⟨M, ?_⟩, fun v w hv hw => ⟨(linearObservables _ M v hP hC hv).2.1, (linearObservables _ M w hP hC hw).2.1, ?_⟩⟩
  · exact hbound.mono fun q hq x => ⟨(memLp_apply (hasExpMoments_torusLaw hg q.2 q.1) x).integrable_sq, hq x⟩
  · have hs := hbound.mono fun q hq => periodic_facts (q := q) hg hq
    refine (tendsto_pairing hs hC (tendsto_pairMoment_periodic hloc) hv hw).congr' (hs.mono fun q hq => ?_)
    have := hq.1
    have hmv := (linearObservables _ M v hq.1 hq.2 hv).2.1.aestronglyMeasurable
    have hmw := (linearObservables _ M w hq.1 hq.2 hw).2.1.aestronglyMeasurable
    have hmvw : AEStronglyMeasurable (fun φ : Field => fieldPairing v φ * fieldPairing w φ) (periodicLaw ε g q) := hmv.mul hmw
    rw [periodicLaw] at hmvw
    rw [periodicLaw, integral_map (measurable_periodic _).aemeasurable hmvw]
    simp only [fieldPairing_periodize _ hv, fieldPairing_periodize _ hw]

end Phi44Eps.Proofs
