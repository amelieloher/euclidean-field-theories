module

public import Phi44Eps.Statements.P1b.CriticalDynamicsStmt
import Phi44Eps.Proofs.Foundations.InteractionWeight.Origin
import Phi44Eps.Proofs.Foundations.Noise.WithInitialField
import Phi44Eps.Proofs.S15.Dynamics.Main
import Phi44Eps.Proofs.S15.Langevin.Main
import Phi44Eps.Proofs.S15.Langevin.TorusLaw
import Phi44Eps.Proofs.S15.Spectrum.Mobility
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S8.CriticalMass.WellDefined

/-!
# Theorem F: the critical dynamics

`criticalDynamics` proves Theorem F (`paper/phi44eps.tex`, `t.dynamics`, lines 357–370; proof at lines 5790–5803), for `0 < ε < 1/10`. At a fixed mass `λ > λ_c` the dynamics on tori converges
(`langevinTorusLimit`, with the convergence of the initial laws from Lemma 5.8(ii)); the limit does not depend on the sequence of sides, since the equation and the initial law determine the law of the paths. The
limit `λ ↓ λ_c` is that of Proposition 15.6, taken after the limit of the sides; the mobility is that of Lemma 15.7.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace Phi44Eps.Proofs

namespace TheoremF

/-- The weak topology on probability measures is regular. -/
private theorem probabilityMeasure_regularSpace (E : Type*) [MeasurableSpace E] [TopologicalSpace E] [OpensMeasurableSpace E] : RegularSpace (ProbabilityMeasure E) := by
  have h1 : RegularSpace (WeakDual ℝ≥0 (BoundedContinuousFunction E ℝ≥0)) := regularSpace_induced _
  have h2 : RegularSpace (FiniteMeasure E) := Topology.IsInducing.regularSpace (f := FiniteMeasure.toWeakDualBCNN) ⟨rfl⟩
  exact (ProbabilityMeasure.toFiniteMeasure_isEmbedding E).isInducing.regularSpace

/-- Iterated limits (line 5795: "We let `n → ∞`."): if `f` converges along `l.curry l'` and every `f a` converges along `l'`, then the limits converge along `l`. -/
private theorem tendsto_of_tendsto_curry {α β E : Type*} [TopologicalSpace E] [RegularSpace E] {l : Filter α} {l' : Filter β} [NeBot l'] {f : α → β → E} {F : α → E} {a : E}
    (h : Tendsto (fun q : α × β => f q.1 q.2) (l.curry l') (𝓝 a)) (h' : ∀ᶠ x in l, Tendsto (f x) l' (𝓝 (F x))) : Tendsto F l (𝓝 a) := by
  refine (closed_nhds_basis a).tendsto_right_iff.2 fun U hU => ?_
  filter_upwards [eventually_curry_iff.1 (h.eventually hU.1), h'] with x h1 h2
  exact hU.2.mem_of_tendsto h2 h1

/-- A process has one law of its paths. -/
private theorem hasPathLaw_unique {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [TopologicalSpace E] {φ : ℝ≥0 → Ω → E} {P : Measure Ω} {Q Q' : Measure C(ℝ≥0, E)}
    (h : HasPathLaw φ P Q) (h' : HasPathLaw φ P Q') : Q = Q' := by
  obtain ⟨Z, hZ, h1⟩ := h
  obtain ⟨Z', hZ', h2⟩ := h'
  have : Z =ᵐ[P] Z' := by
    filter_upwards [h1, h2] with ω a b
    exact ContinuousMap.ext fun t => (a t).trans (b t).symm
  rw [← hZ.map_eq, ← hZ'.map_eq, Measure.map_congr this]

/-- The law of the dynamics is determined by the equation and the initial law. -/
private theorem wellPosed_unique_law {ε : ℝ} {g : ℝ≥0∞} {m : ℝ} {μ : Measure Field} [IsProbabilityMeasure μ] {Q Q' : Measure C(ℝ≥0, Field)}
    (h : IsWellPosedLangevin ε g m μ Q) (h' : IsWellPosedLangevin ε g m μ Q') : Q = Q' := by
  obtain ⟨Ω, _, P, W, φ₀, _, hd⟩ := noiseWithInitialField Site μ
  obtain ⟨φ, h0, hφ⟩ := h.exists_solution Ω P W φ₀ hd
  have e : φ 0 =ᵐ[P] φ₀ := by rw [h0]
  exact hasPathLaw_unique (h.law Ω P W φ₀ hd φ e hφ).2.2 (h'.law Ω P W φ₀ hd φ e hφ).2.2

end TheoremF

open TheoremF

/-- **Theorem F, Critical dynamics** (`t.dynamics`, line 357). -/
theorem criticalDynamics : Phi44Eps.CriticalDynamics.Stmt := by
  refine ⟨1 / 10, by norm_num, fun ε hε g hg hg' => ?_⟩
  have hε' : ε ∈ Set.Ioc (0 : ℝ) (1 / 5) := ⟨hε.1, hε.2.le.trans (by norm_num)⟩
  have ho := CriticalMassFlow.criticalObjectsWellDefined hε.1.le hε.2.le hg
  have hm : ∀ lam : ℝ, g = ⊤ → lam < 0 := fun _ h => (hg'.ne h).elim
  have pr : ∀ lam, IsProbabilityMeasure (latticeLaw ε g lam 0 0) := fun lam => (ho.latticeLawExists lam (hm lam)).1
  have : IsProbabilityMeasure (criticalLaw ε g) := pr _
  obtain ⟨-, Q, hQ⟩ := criticalDynamicsConstructionSolution ε hε' g hg hg'
  choose Qtor hQtor using fun lam n => (torusDynamicsLawUnique ε hε' g hg hg' lam n).1
  have hlaw : ∀ lam (n : ℕ+), IsTorusDynamicsLaw ε g lam n (Qtor lam n) := fun lam n => (hQtor lam n _).2 rfl
  have hloc : ∀ lam, criticalMass ε g < lam → ∀ ns : ℕ → ℕ+, Tendsto ns atTop atTop →
      ConvergesLocally (fun j => torusFieldLaw (ns j) ε g lam ⊤ 0) atTop (latticeLaw ε g lam 0 0) := fun lam hlam ns hns => by
    have hp : IsFerroParam g (-lam) := ⟨hg, fun h => (hg'.ne h).elim⟩
    have hchi : chiTop ε g lam ⊤ < ⊤ := by rw [chiTop_top]; exact (ho.susceptibility_lt_top_iff lam (hm lam)).2 hlam
    have hr : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε'.1.le, hε'.2⟩
    have key := (((freeLawLimitsParameters ε g lam ⊤ hchi).1 ℕ atTop (fun _ => ε) (fun _ => g) (fun _ => lam) (fun _ => ⊤)
      ⟨.of_forall fun _ => ⟨hr, hp, ENNReal.zero_lt_top⟩, ⟨hr, hp, ENNReal.zero_lt_top⟩, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds,
        fun _ => tendsto_const_nhds, fun h => (hg'.ne h).elim⟩).2.2.2 (fun j => ns j)
        (tendsto_atTop.2 fun b => (hns.eventually_ge_atTop b.succPNat).mono fun j hj => (Nat.le_succ b).trans hj)).1
    rwa [cutLawTop_top] at key
  have hlat : ∀ lam, criticalMass ε g < lam → ∃ Q' : ProbabilityMeasure C(ℝ≥0, Field), Tendsto (Qtor lam) atTop (𝓝 Q') := fun lam hlam => by
    have := pr lam
    have step := fun ns hns => langevinTorusLimit ε hε' g hg hg' (fun _ => lam) ns lam (latticeLaw ε g lam 0 0) (pr lam) tendsto_const_nhds hns (hloc lam hlam ns hns)
    obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter ℕ+)
    obtain ⟨Q', hQ', -, -⟩ := step u hu
    refine ⟨Q', tendsto_of_seq_tendsto fun ns hns => ?_⟩
    obtain ⟨Q'', hQ'', -, h⟩ := step ns hns
    have e : Q'' = Q' := Subtype.ext (wellPosed_unique_law hQ'' hQ')
    exact e ▸ (h (fun j => Qtor lam (ns j)) fun j => hlaw lam (ns j)).1
  choose! Qlat hQlat using hlat
  have := probabilityMeasure_regularSpace C(ℝ≥0, Field)
  refine ⟨ho, interactionClassAtOrigin ε hε'.1.le (hε'.2.trans_lt (by norm_num)), noiseWithInitialField Site _, Q, Qlat, Qtor, fun lam _ n => hQtor lam n, hQlat,
    tendsto_of_tendsto_curry (criticalDynamicsConstructionLimit ε hε' g hg hg' Q Qtor hQ hlaw).1 (eventually_nhdsWithin_of_forall hQlat), fun Ω _ P _ W φ₀ hd =>
    ⟨hQ.exists_solution Ω P W φ₀ hd, hQ.unique Ω P W φ₀ hd, fun φ h0 hφ => ?_⟩⟩
  obtain ⟨a, b, c⟩ := hQ.law Ω P W φ₀ hd φ h0 hφ
  exact ⟨a, b, c, fun κ hκ => (mobilityOfResponse ε hε' g hg hg' Ω P W φ ⟨⟨hd.noise, hd.initial_law.congr h0, hd.indep.congr h0.symm .rfl⟩, hφ⟩ κ hκ).1⟩

end Phi44Eps.Proofs
