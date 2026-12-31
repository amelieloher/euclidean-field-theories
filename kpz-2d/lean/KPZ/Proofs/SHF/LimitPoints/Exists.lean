module

public import KPZ.Statements.SHF.Setting
public import KPZ.Defs.RandomMeasure.Carrier
import KPZ.Proofs.SHF.LimitPoints.ExistsApprox
import KPZ.Proofs.Foundations.LimitExtraction
import KPZ.Proofs.Foundations.RandomMeasure.VagueTopology

/-!
# Existence of limit points at all real times

`KPZ.SHF.refLimitExists : RefLimitExists.Stmt` (replacing (T2)): for strengths
`v_k → 0` and plane noises, a subsequence of the kernel flows in units of `R_*` converges in law,
at all real times, to a random flow.

Proof: `Foundations.finiteListLimits` with index set the ordered time pairs `TimePair`, state space
`PlanePairRadonMeasure` with the vague metric `pairMetric` (complete, separable, Borel), countable
set the rational pairs, and coordinates the locally finite modifications `coord` of the kernel
flows. The coordinates are tight (`isTight_coord`) and are approximated by those at rational
times (`approx_coord`, from the time modulus `KPZ.SHF.timeModulus`). The limit law `ν` lives on
`TimePair → PlanePairRadonMeasure`; the limit flow is the coordinate flow `coordFlow` on this
space, a random flow by construction. Its pairings are continuous functions of finitely many
coordinates (`continuous_vaguePairing`), so they converge by the continuous mapping theorem; the
pairings of `coord` are those of the kernel flows almost surely (`ae_vaguePairing_coord`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal CompactlySupported

namespace KPZ.SHF.LimitPointsProof

open KPZ.RandomMeasure

/-- The ordered time pairs `s < t`. -/
public abbrev TimePair : Type := {p : ℝ × ℝ // p.1 < p.2}

/-- The coordinate flow on the path space `TimePair → PlanePairRadonMeasure`: `Z_{s,t}(ω)` is the
coordinate of `ω` at `(s, t)` for `s < t`, and `0` otherwise. -/
@[expose] public noncomputable def coordFlow : Flow (TimePair → PlanePairRadonMeasure) :=
  fun s t ω => if h : s < t then (ω ⟨(s, t), h⟩).measure else 0

theorem coordFlow_of_lt {s t : ℝ} (h : s < t) :
    coordFlow s t = fun ω => (ω ⟨(s, t), h⟩).measure :=
  funext fun _ => dite_eq_left h

/-- The coordinate flow is a random flow. -/
public theorem isRandomFlow_coordFlow : IsRandomFlow coordFlow where
  measurable s t := by
    by_cases h : s < t
    · rw [coordFlow_of_lt h]
      exact measurable_subtype_coe.comp (measurable_pi_apply _)
    · have : coordFlow s t = fun _ => 0 := funext fun _ => dite_eq_right h
      rw [this]
      exact measurable_const
  locallyFinite s t h ω := by
    rw [coordFlow_of_lt h]
    exact (ω _).2

/-- The pairings of the coordinate flow are the vague pairings of the coordinates. -/
theorem flowPairings_coordFlow (q : FlowTest) (ω : TimePair → PlanePairRadonMeasure) :
    flowPairings coordFlow q ω = vaguePairing (ω ⟨(q.1.1, q.1.2.1), q.2⟩) q.1.2.2 := by
  unfold flowPairings pairing vaguePairing
  rw [coordFlow_of_lt q.2]

/-- The rational time pairs. -/
@[expose] public def rationalPairs : Set TimePair :=
  Subtype.val ⁻¹' range fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))

theorem countable_rationalPairs : rationalPairs.Countable :=
  (countable_range _).preimage Subtype.val_injective

/-- Every time pair is a limit of rational time pairs. -/
theorem exists_rational_approx (i : TimePair) : ∃ j : ℕ → rationalPairs,
    Tendsto (fun a => (j a : TimePair).1.1) atTop (𝓝 i.1.1) ∧
      Tendsto (fun a => (j a : TimePair).1.2) atTop (𝓝 i.1.2) := by
  have hpos : ∀ a : ℕ, (0 : ℝ) < 1 / ((a : ℝ) + 1) := fun a => by positivity
  choose q₁ hq₁ using fun a : ℕ => exists_rat_btwn (sub_lt_self i.1.1 (hpos a))
  choose q₂ hq₂ using fun a : ℕ => exists_rat_btwn (lt_add_of_pos_right i.1.2 (hpos a))
  have hlt : ∀ a, ((q₁ a : ℝ), (q₂ a : ℝ)).1 < ((q₁ a : ℝ), (q₂ a : ℝ)).2 := fun a =>
    ((hq₁ a).2.trans i.2).trans (hq₂ a).1
  refine ⟨fun a => ⟨⟨((q₁ a : ℝ), (q₂ a : ℝ)), hlt a⟩, ⟨(q₁ a, q₂ a), rfl⟩⟩, ?_, ?_⟩
  · have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h1 : Tendsto (fun a : ℕ => i.1.1 - 1 / ((a : ℝ) + 1)) atTop (𝓝 i.1.1) := by
      simpa using (tendsto_const_nhds (x := i.1.1)).sub h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun a => (hq₁ a).1.le) (fun a => (hq₁ a).2.le)
  · have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun a : ℕ => i.1.2 + 1 / ((a : ℝ) + 1)) atTop (𝓝 i.1.2) := by
      simpa using (tendsto_const_nhds (x := i.1.2)).add h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun a => (hq₂ a).1.le) (fun a => (hq₂ a).2.le)

/-- **Existence of limit points along a sequence of strengths.** -/
public theorem refLimitExists_of (η : Mollifier) {v : ℕ → ℝ} (hv : ∀ k, 0 < v k)
    (hv0 : Tendsto v atTop (𝓝 0)) (N : NoiseSequence) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Flow Ω), IsRandomFlow Z ∧
      FlowTendsto (fun k => N.P (φ k))
        (fun k => kernelFlow η (refCutoff (v (φ k))) (v (φ k)) (N.ξ (φ k))) P Z := by
  let _ := pairMetric
  have _ := pairMetric_complete
  have hd : ∀ n, 0 < refCutoff (v n) := fun n => Real.exp_pos _
  let X : ∀ n, N.Ω n → TimePair → PlanePairRadonMeasure := fun n ω i =>
    coord η (refCutoff (v n)) (v n) (N.ξ n) i.1.1 i.1.2 ω
  obtain ⟨φ, hφ, ν, hν, hlim⟩ := KPZ.Foundations.finiteListLimits TimePair
    PlanePairRadonMeasure N.Ω N.P X
    (fun n i => measurable_coord (hd n) (hv n).le (N.white n).toIsWhiteNoise i.2)
    (fun i => isTight_coord η hd (fun n => (hv n).le) N i.2)
    rationalPairs countable_rationalPairs (fun i => by
      obtain ⟨j, hs, ht⟩ := exists_rational_approx i
      exact ⟨j, fun ε hε => approx_coord η hv hv0 N i.2 hs ht (fun a => (j a : TimePair).2) hε⟩)
  refine ⟨φ, hφ, TimePair → PlanePairRadonMeasure, inferInstance, ν, hν, coordFlow,
    isRandomFlow_coordFlow, ?_⟩
  intro n j
  let i : Fin n → TimePair := fun l => ⟨((j l).1.1, (j l).1.2.1), (j l).2⟩
  have hg : Continuous fun (μ : Fin n → PlanePairRadonMeasure) (l : Fin n) =>
      vaguePairing (μ l) (j l).1.2.2 :=
    continuous_pi fun l => (continuous_vaguePairing _).comp (continuous_apply l)
  refine ((hlim n i).continuous_comp hg).congr (fun k => ?_) (Eventually.of_forall fun ω => ?_)
  · have hξ := (N.white (φ k)).toIsWhiteNoise
    filter_upwards [ae_all_iff.2 fun l => ae_vaguePairing_coord (hd (φ k)) (hv (φ k)).le hξ
      (j l).2 (j l).1.2.2] with ω hω
    funext l
    exact hω l
  · funext l
    exact (flowPairings_coordFlow (j l) ω).symm

end KPZ.SHF.LimitPointsProof

namespace KPZ.SHF

/-- **Existence of limit points at all real times**. -/
public theorem refLimitExists : RefLimitExists.Stmt := by
  intro η v hv hv0 N
  exact LimitPointsProof.refLimitExists_of η hv hv0 N

end KPZ.SHF
