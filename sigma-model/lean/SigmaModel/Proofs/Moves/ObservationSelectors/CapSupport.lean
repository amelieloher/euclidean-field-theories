module

public import SigmaModel.Proofs.Moves.ObservationSelectors.Smoothing
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Support of smoothed tests for CompactObservationSelectors
P2:L1736–1738.

A positive smoothed indicator has a witness in the product of closed caps.
Closedness of the raw test makes this true on the closure of the positive set.
-/

public section

open MeasureTheory Set SigmaModel.Compact

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {X : Type} [Fintype X] {n : ℕ}

omit [Fintype X] in
/-- The closed-cap enlargement of a closed test, with unperturbed parameters. -/
theorem isClosed_capEnlargement {Z : Type*} [TopologicalSpace Z] (ε : ℝ)
    {A : Set (Config X n × Z)} (hA : IsClosed A) :
    IsClosed {p : Config X n × Z | ∃ v : Config X n,
      (∀ x, dist (p.1 x) (v x) ≤ 2 * ε) ∧ (v, p.2) ∈ A} := by
  let B : Set ((Config X n × Z) × Config X n) := {p |
    (∀ x, dist (p.1.1 x) (p.2 x) ≤ 2 * ε) ∧ (p.2, p.1.2) ∈ A}
  have hB₁ : IsClosed {p : (Config X n × Z) × Config X n |
      ∀ x, dist (p.1.1 x) (p.2 x) ≤ 2 * ε} := by
    rw [show {p : (Config X n × Z) × Config X n | ∀ x, dist (p.1.1 x) (p.2 x) ≤ 2 * ε} =
        ⋂ x, {p : (Config X n × Z) × Config X n | dist (p.1.1 x) (p.2 x) ≤ 2 * ε}
      by ext p; simp]
    exact isClosed_iInter fun x =>
      isClosed_le (((continuous_apply x).comp (continuous_fst.comp continuous_fst)).dist
        ((continuous_apply x).comp continuous_snd)) continuous_const
  have hB₂ : IsClosed {p : (Config X n × Z) × Config X n | (p.2, p.1.2) ∈ A} :=
    hA.preimage (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hB : IsClosed B := hB₁.inter hB₂
  have h : IsClosed (Prod.fst '' B) := isClosedMap_fst_of_compactSpace _ hB
  convert h using 1
  ext p
  constructor
  · rintro ⟨v, hv, hw⟩
    exact ⟨(p, v), ⟨hv, hw⟩, rfl⟩
  · rintro ⟨⟨p', v⟩, ⟨hv, hw⟩, rfl⟩
    exact ⟨v, hv, hw⟩

/-- Any state in the closed support of a smoothed indicator has a raw witness in its caps.
The maps to the spin coordinates and test parameter can come from a larger state space. -/
theorem exists_capWitness_of_mem_closure (hn : 0 < n) {Z W : Type*}
    [TopologicalSpace Z] [TopologicalSpace W] [MeasurableSpace Z] [BorelSpace Z]
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    {A : Set (Config X n × Z)} (hA : IsClosed A)
    {q : W → Config X n} {z : W → Z} (hq : Continuous q) (hz : Continuous z)
    {u : W}
    (hu : u ∈ closure {a | 0 < Bg.zonalAverage ε
      (fun v => A.indicator (fun _ => (1 : ℝ)) (v, z a)) (q a)}) :
    ∃ v : Config X n, (∀ x, dist (q u x) (v x) ≤ 2 * ε) ∧ (v, z u) ∈ A := by
  classical
  refine closure_minimal ?_ ((isClosed_capEnlargement ε hA).preimage (hq.prodMk hz)) hu
  intro a ha
  change ∃ v : Config X n, (∀ x, dist (q a x) (v x) ≤ 2 * ε) ∧ (v, z a) ∈ A
  by_contra! h
  let F (v : Config X n) := A.indicator (fun _ => (1 : ℝ)) (v, z a)
  have hF : StronglyMeasurable F :=
    ((measurable_const.indicator hA.measurableSet).comp
      (measurable_id.prodMk measurable_const)).stronglyMeasurable
  have hb (v : Config X n) : ‖F v‖ ≤ 1 := by
    by_cases hv : (v, z a) ∈ A <;> simp [F, hv]
  have h0 (v : Config X n) (hv : ∀ x, dist (q a x) (v x) ≤ 2 * ε) : 0 ≤ F v ∧ F v ≤ 0 := by
    simp [F, h v hv]
  change 0 < Bg.zonalAverage ε F (q a) at ha
  exact (not_lt_of_ge (zonalAverage_bounds hn hε hε' hF hb (q a) h0).2) ha

end
end SigmaModel.CompactObservationSelectors
