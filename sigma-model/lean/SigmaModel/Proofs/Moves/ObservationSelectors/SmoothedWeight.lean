module

public import SigmaModel.Proofs.Moves.ObservationSelectors.ReadWeight
public import SigmaModel.Proofs.Moves.ObservationSelectors.Candidate

/-!
# Smoothed spin weights for CompactObservationSelectors
P2:L1736–1738, L1746–1760.

Smoothing takes place only on the read square. The test of the extended field
is independent of the filler spin by locality.
-/

public section

open Set MeasureTheory SigmaModel.Compact SigmaModel.Bg SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors.WeightData

noncomputable section

variable {R n : ℕ} [NeZero R] (P : WeightData R n) (hn : 3 ≤ n)

/-- Extend the coordinates read by the test using a constant outside the square. -/
@[expose] def extendRead (o : Sph n) (q : Config P.readSet n) : Config (Site R R) n :=
  fun x => if hx : x ∈ P.readSet then q ⟨x, hx⟩ else o

theorem extendRead_inside (o : Sph n) (q : Config P.readSet n) (x : P.readSet) :
    P.extendRead o q x.val = q x := dite_eq_left x.2

theorem continuous_extendRead (o : Sph n) : Continuous (P.extendRead o) := by
  refine continuous_pi fun x => ?_
  by_cases hx : x ∈ P.readSet
  · simpa only [extendRead, dite_eq_left hx] using
      (continuous_apply (⟨x, hx⟩ : P.readSet) : Continuous fun q : Config P.readSet n => q ⟨x, hx⟩)
  · simp only [extendRead, dite_eq_right hx]
    exact continuous_const

/-- The accepted local fields and marks. -/
@[expose] def rawSet (o : Sph n) : Set (Config P.readSet n × Sph n) :=
  {v | P.Accept hn (P.extendRead o v.1) v.2}

theorem isClosed_rawSet (o : Sph n)
    (h : IsClosed {p : Config (Site R R) n × Sph n | P.Accept hn p.1 p.2}) :
    IsClosed (P.rawSet hn o) :=
  h.preimage (((P.continuous_extendRead o).comp continuous_fst).prodMk continuous_snd)

/-- Average the acceptance test over a product of zonal caps about the read field. -/
@[expose] def weight (ε : ℝ) (o : Sph n) (q : Config (Site R R) n) (z : Sph n) : ℝ :=
  zonalAverage ε (fun v => (P.rawSet hn o).indicator (fun _ => 1) (v, z)) (q ∘ Subtype.val)

theorem weight_congr (ε : ℝ) (o : Sph n) {q v : Config (Site R R) n}
    (h : ∀ x ∈ P.readSet, q x = v x) (z : Sph n) :
    P.weight hn ε o q z = P.weight hn ε o v z := by
  unfold weight
  rw [show q ∘ (Subtype.val : P.readSet → Site R R) = v ∘ Subtype.val from
    funext fun x => h x.val x.2]

private theorem raw_measurable (o : Sph n) (hc : IsClosed (P.rawSet hn o)) :
    Measurable ((P.rawSet hn o).indicator (fun _ => (1 : ℝ))) :=
  measurable_const.indicator hc.measurableSet

private theorem raw_bound (o : Sph n) (v : Config P.readSet n × Sph n) :
    0 ≤ (P.rawSet hn o).indicator (fun _ => (1 : ℝ)) v ∧
      (P.rawSet hn o).indicator (fun _ => (1 : ℝ)) v ≤ 1 := by
  classical
  by_cases hv : v ∈ P.rawSet hn o <;> simp [hv]

theorem measurable_weight {ε : ℝ} (hε : 0 < ε) (o : Sph n)
    (hc : IsClosed (P.rawSet hn o)) :
    Measurable fun p : Config (Site R R) n × Sph n => P.weight hn ε o p.1 p.2 := by
  let F := (P.rawSet hn o).indicator (fun _ => (1 : ℝ))
  have h := zonalAverage_measurable (X := P.readSet) (Z := Sph n) hε o
    (F := F) (P.raw_measurable hn o hc)
  let read (p : Config (Site R R) n × Sph n) : Config P.readSet n × Sph n :=
    (p.1 ∘ Subtype.val, p.2)
  have hread₁ : Continuous (fun p : Config (Site R R) n × Sph n =>
      p.1 ∘ (Subtype.val : P.readSet → Site R R)) :=
    continuous_pi fun x => (continuous_apply x.val).comp continuous_fst
  have hread : Continuous read := hread₁.prodMk continuous_snd
  change Measurable ((fun a : Config P.readSet n × Sph n =>
    zonalAverage ε (fun v => F (v, a.2)) a.1) ∘ read)
  exact h.comp hread.measurable

theorem weight_bounds {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (o : Sph n)
    (hc : IsClosed (P.rawSet hn o)) (q : Config (Site R R) n) (z : Sph n) :
    0 ≤ P.weight hn ε o q z ∧ P.weight hn ε o q z ≤ 1 := by
  let F (v : Config P.readSet n) := (P.rawSet hn o).indicator (fun _ => (1 : ℝ)) (v, z)
  have h : Measurable F :=
    (P.raw_measurable hn o hc).comp (measurable_id.prodMk measurable_const)
  have hbound (v : Config P.readSet n) : ‖F v‖ ≤ 1 :=
    (Real.norm_of_nonneg (P.raw_bound hn o (v, z)).1).le.trans (P.raw_bound hn o (v, z)).2
  exact zonalAverage_bounds (by omega : 0 < n) hε hε' h.stronglyMeasurable hbound
    (q ∘ Subtype.val) (fun v _ => P.raw_bound hn o (v, z))

/-- Acceptance on the whole smoothing cap makes the weight one. -/
theorem weight_one {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (o : Sph n)
    (hc : IsClosed (P.rawSet hn o)) (q : Config (Site R R) n) (z : Sph n)
    (h : ∀ v : Config P.readSet n, (∀ x, dist (q x.val) (v x) ≤ 2 * ε) →
      P.Accept hn (P.extendRead o v) z) :
    P.weight hn ε o q z = 1 := by
  let F (v : Config P.readSet n) := (P.rawSet hn o).indicator (fun _ => (1 : ℝ)) (v, z)
  have hm : Measurable F :=
    (P.raw_measurable hn o hc).comp (measurable_id.prodMk measurable_const)
  have hw (v : Config P.readSet n) : ‖F v‖ ≤ 1 :=
    (Real.norm_of_nonneg (P.raw_bound hn o (v, z)).1).le.trans (P.raw_bound hn o (v, z)).2
  refine le_antisymm (P.weight_bounds hn hε hε' o hc q z).2 ?_
  exact (zonalAverage_bounds (by omega : 0 < n) hε hε' hm.stronglyMeasurable hw
    (q ∘ Subtype.val) (a := 1) (b := 1) fun v hv => by
      have ha : (v, z) ∈ P.rawSet hn o := h v hv
      have hf : F v = 1 := Set.indicator_of_mem ha _
      rw [hf]
      exact ⟨le_rfl, le_rfl⟩).1

/-- A closed-support witness for the actual rule weight. -/
theorem exists_raw_of_support {g : Grid} (P : WeightData g.fine n) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (o : Sph n) (hc : IsClosed (P.rawSet hn o))
    (M : MeanTransport n) (φ : ℝ → ℝ) (c : g.Y) (moving patch : Finset g.Y)
    {r : State g n} {z : Sph n}
    (hs : (r, z) ∈ (flowCandidate M φ hn P.cutoff P.time
      (fun a => P.weight hn ε o a.1.1 a.2) c moving patch).support) :
    ∃ v : Config g.X n, (∀ x ∈ P.readSet, ‖(v x : Amb n) - r.1 x‖ ≤ 2 * ε) ∧ P.Accept hn v z := by
  let Q : State g n × Sph n → Config P.readSet n := fun a => a.1.1 ∘ Subtype.val
  have hQ : Continuous Q :=
    continuous_pi fun x => (continuous_apply x.val).comp (continuous_fst.comp continuous_fst)
  obtain ⟨u, hu, ha⟩ := exists_capWitness_of_mem_closure (by omega : 0 < n) hε hε' hc
    hQ continuous_snd hs
  refine ⟨P.extendRead o u, fun x hx => ?_, ha⟩
  have h := hu ⟨x, hx⟩
  rw [dist_comm, Subtype.dist_eq, dist_eq_norm] at h
  rw [P.extendRead_inside o u ⟨x, hx⟩]
  exact h

/-- Uniform jets of the smoothed weight. -/
theorem exists_weight_jets {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (P : WeightData R n) (o : Sph n),
      IsClosed (P.rawSet hn o) → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∀ (Z : Type) [Fintype Z] (i : Site R R → Z) (z : Sph n),
      smoothBound (fun q : Config Z n => P.weight hn ε o (q ∘ i) z) k
        (C * (1 + P.readSet.card) ^ k / ε ^ k) := by
  obtain ⟨C, hC, h⟩ := zonalAverage_smoothBound (by omega : 0 < n) k
  refine ⟨C, hC, fun R _ P o hc ε hε hε' Z _ i z => ?_⟩
  classical
  let F (v : Config P.readSet n) := (P.rawSet hn o).indicator (fun _ => (1 : ℝ)) (v, z)
  have hF : Measurable F :=
    (P.raw_measurable hn o hc).comp (measurable_id.prodMk measurable_const)
  have hb (v : Config P.readSet n) : ‖F v‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (P.raw_bound hn o (v, z)).1]
    exact (P.raw_bound hn o (v, z)).2
  have hsm := h P.readSet ε 1 F hε hε' zero_le_one hF.stronglyMeasurable hb
  rw [mul_one, Fintype.card_coe] at hsm
  exact smoothBound_read (i ∘ Subtype.val) hsm

end
end SigmaModel.CompactObservationSelectors.WeightData


