module

public import Phi44Eps.Statements.S15.DynamicsStatements
import Phi44Eps.Proofs.Foundations.Noise.WithInitialField
import Phi44Eps.Proofs.S15.Dynamics.Sequences
import Phi44Eps.Proofs.S15.Langevin.Correlations
import Phi44Eps.Proofs.S15.Langevin.InitialLaw
import Phi44Eps.Proofs.S15.Langevin.Main
import Phi44Eps.Proofs.S15.LocalLimits.Main
import Phi44Eps.Proofs.S15.LocalLimits.Source
import Phi44Eps.Proofs.S5.SourceLimit.Torus

/-!
# The critical dynamics

Proposition 15.6 (`paper/phi44eps.tex`, p.vol.dynamics, line 5683). The targets are `criticalDynamicsConstructionSolution` and `criticalDynamicsConstructionLimit`. Both follow from
`langevinTorusLimit` along sequences `(λ_j, n_j)` along which the fields on the tori converge locally to the critical field. By `CriticalDynamics.exists_countable_filter` it is enough to consider
such sequences (Step 2 of the proof, lines 5696–5697).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs

namespace CriticalDynamics

variable {ε : ℝ} {g : ℝ≥0∞}

/-- The law of the paths of a well-posed equation is unique. -/
private theorem law_unique {m : ℝ} {μ : Measure Field} [IsProbabilityMeasure μ] {Q Q' : Measure C(ℝ≥0, Field)} (h : IsWellPosedLangevin ε g m μ Q)
    (h' : IsWellPosedLangevin ε g m μ Q') : Q = Q' := by
  obtain ⟨Ω, mΩ, P, W, φ₀, hP, hd⟩ := noiseWithInitialField Site μ
  obtain ⟨φ, h0, hφ⟩ := h.exists_solution Ω P W φ₀ hd
  obtain ⟨Z, hZ, hZφ⟩ := (h.law Ω P W φ₀ hd φ (h0 ▸ ae_eq_rfl) hφ).2.2
  obtain ⟨Z', hZ', hZφ'⟩ := (h'.law Ω P W φ₀ hd φ (h0 ▸ ae_eq_rfl) hφ).2.2
  rw [← hZ.map_eq, ← hZ'.map_eq]
  refine Measure.map_congr ?_
  filter_upwards [hZφ, hZφ'] with ω h1 h2
  exact ContinuousMap.ext fun t => (h1 t).trans (h2 t).symm

/-- It is enough to consider sequences of masses and sides along which the fields on the tori converge locally to the critical field. -/
private theorem exists_filter (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) [hP : IsProbabilityMeasure (criticalLaw ε g)] :
    ∃ l' : Filter (ℝ × ℕ+), l'.IsCountablyGenerated ∧ criticalLimit ε g ≤ l' ∧ ∀ q : ℕ → ℝ × ℕ+, Tendsto q atTop l' →
      Tendsto (fun j => (q j).1) atTop (𝓝 (criticalMass ε g)) ∧ Tendsto (fun j => (q j).2) atTop atTop ∧
        ConvergesLocally (fun j => torusFieldLaw (q j).2 ε g (q j).1 ⊤ 0) atTop (criticalLaw ε g) := by
  obtain ⟨l₁, hl₁, hle, H⟩ := exists_countable_filter hP (fun q : ℝ × ℕ+ => (SourceLimit.hasExpMoments_torusFieldLaw hg 0).1) (criticalLimitOfMoments ε hε g hg).2.1
  refine ⟨l₁ ⊓ (𝓝 (criticalMass ε g) ×ˢ atTop), inferInstance, le_inf hle (curry_le_prod.trans (prod_mono_left _ nhdsWithin_le_nhds)), fun q hq => ?_⟩
  obtain ⟨h1, h2⟩ := tendsto_inf.1 hq
  exact ⟨tendsto_fst.comp h2, tendsto_snd.comp h2, H q h1⟩

end CriticalDynamics

open CriticalDynamics

/-- **Proposition 15.6, the solution** (`Phi44Eps.CriticalDynamicsConstruction.partSolution.Stmt`; paper, line 5683). -/
theorem criticalDynamicsConstructionSolution : Phi44Eps.CriticalDynamicsConstruction.partSolution.Stmt := by
  intro ε hε g hg hg'
  have hex := (criticalLimitOfMoments ε hε g hg).1
  have hP : IsProbabilityMeasure (criticalLaw ε g) := hex.1
  obtain ⟨l', hl', hle, H⟩ := exists_filter hε hg
  have hne : l'.NeBot := neBot_of_le hle
  obtain ⟨q, hq⟩ := exists_seq_tendsto l'
  obtain ⟨h1, h2, h3⟩ := H q hq
  obtain ⟨Q, hQ, -⟩ := langevinTorusLimit ε hε g hg hg' _ _ _ _ hP h1 h2 h3
  exact ⟨hex, Q, hQ⟩

/-- **Proposition 15.6, the critical limit** (`Phi44Eps.CriticalDynamicsConstruction.partLimit.Stmt`; paper, lines 5683–5689). -/
theorem criticalDynamicsConstructionLimit : Phi44Eps.CriticalDynamicsConstruction.partLimit.Stmt := by
  intro ε hε g hg hg' Q Qtor hQ hQtor
  have hP : IsProbabilityMeasure (criticalLaw ε g) := (criticalLimitOfMoments ε hε g hg).1.1
  obtain ⟨l', hl', hle, H⟩ := exists_filter hε hg
  have hne : l'.NeBot := neBot_of_le hle
  -- the limit along sequences
  have key : ∀ q : ℕ → ℝ × ℕ+, Tendsto q atTop l' → (∀ v w : Field, Summable (fun x => |v x|) → Summable (fun x => |w x|) → ∀ t, HasPathCorr Q v w t) ∧
      Tendsto (fun j => Qtor (q j).1 (q j).2) atTop (𝓝 Q) ∧ ∀ v w : Field, Summable (fun x => |v x|) → Summable (fun x => |w x|) → ∀ t,
        Tendsto (fun j => pathCorr (Qtor (q j).1 (q j).2) v w t) atTop (𝓝 (pathCorr Q v w t)) := fun q hq => by
    obtain ⟨h1, h2, h3⟩ := H q hq
    obtain ⟨Q', hQ', hcorr, hlim⟩ := langevinTorusLimit ε hε g hg hg' _ _ _ _ hP h1 h2 h3
    obtain rfl : Q' = Q := Subtype.ext (law_unique hQ' hQ)
    obtain ⟨h4, h5⟩ := hlim (fun j => Qtor (q j).1 (q j).2) fun j => hQtor _ _
    exact ⟨hcorr, h4, fun v w hv hw t => (h5 v w hv hw t).2⟩
  obtain ⟨q, hq⟩ := exists_seq_tendsto l'
  refine ⟨(tendsto_of_seq_tendsto (f := fun q : ℝ × ℕ+ => Qtor q.1 q.2) fun q hq => (key q hq).2.1).mono_left hle, fun v w hv hw t => ⟨(key q hq).1 v w hv hw t, fun lam n => ?_,
    (tendsto_of_seq_tendsto (f := fun q : ℝ × ℕ+ => pathCorr (Qtor q.1 q.2) v w t) fun q hq => (key q hq).2.2 v w hv hw t).mono_left hle⟩⟩
  obtain ⟨M, -, hM⟩ := TorusLimit.fourthMoments_torus ⟨hε.1.le, hε.2⟩ hg hg' |lam|
  exact TorusLimit.hasPathCorr ((hM n lam le_rfl).2.2 _ (hQtor lam n)) hv hw t

end Phi44Eps.Proofs
