module

public import SigmaModel.Proofs.Moves.ObservationSelectors.TestMargins
public import SigmaModel.Proofs.Moves.ObservationSelectors.SpinAssembly

/-!
# Spin candidate support and mass in CompactObservationSelectors
P2:L1594–1598, L1640–1649, L1686–1714, L1736–1754.

A closed-support witness passes the weak tests at the original field.
At a running field all directions of a strict cap have weight one.
-/

public section

open Set MeasureTheory SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors.SpinParameters

noncomputable section

variable {n : ℕ} {g : Grid} {P : SpinParameters} {d : Tests}
variable {U : Config g.X n → ℝ}
variable {Δ : Finset g.X → Config g.X n → Config g.X n → ℝ}
variable {step ε E : ℝ} {r : ℕ} {p : Bounds} {hn : 3 ≤ n}

/-- The data on one volume required by the tests of all its spin candidates. -/
structure WeightSetup (P : SpinParameters) (d : Tests) (U : Config g.X n → ℝ)
    (Δ : Finset g.X → Config g.X n → Config g.X n → ℝ)
    (hn : 3 ≤ n) (p : Bounds) (step ε E : ℝ) (r : ℕ) : Prop where
  side : 3 ≤ g.fine
  tests : P.TestsOn d U p.b
  valid : P.Valid
  positive : 0 < d.τ
  tau_lt : d.τ < 1
  T_pos : 0 < d.T
  rate_nonneg : 0 ≤ d.rate
  strength : 1 ≤ p.b
  small_time : |step| ≤ d.τ / 64
  eps_pos : 0 < ε
  eps_le : ε ≤ 1 / 2
  margin : PowerMargin P d E
  k_le : P.k ≤ p.kf
  drop_le : p.c₀ ≤ P.pathDrop / 2
  path_le : p.cpath ≤ P.pathDrop
  rise_le : P.pathRise ≤ p.B
  inc : ∃ C agr : ℝ, ∃ s : ℕ, LocalIncrement d.τ C agr s P.k r U Δ
  range : 1 ≤ r
  near : ∀ high y (q v : Config g.X n) (z : Sph n),
    (∀ x ∈ (P.weightData d p.b step r p.Dsw Δ high y).readSet,
      ‖(v x : Amb n) - q x‖ ≤ 2 * ε) →
    Nearby (P := P) (d := d) (U := U) (Δ := Δ) (b := p.b) (step := step)
      (r := r) (Dsw := p.Dsw) (high := high) (y := y) (hn := hn) q v z E

variable (S : WeightSetup P d U Δ hn p step ε E r)

variable (M : MeanTransport n) (φ : ℝ → ℝ) (o : Sph n)

@[expose] def spinRule (P : SpinParameters) (d : Tests) (p : Bounds)
    (step ε : ℝ) (r : ℕ) (Δ : Finset g.X → Config g.X n → Config g.X n → ℝ)
    (hn : 3 ≤ n) (high : Bool) (y : g.X) : MoveRule g.X g.Y g.Y g.index id n :=
  let W := P.weightData d p.b step r p.Dsw Δ high y
  flowCandidate M φ hn W.cutoff W.time (fun a => W.weight hn ε o a.1.1 a.2)
    (g.index y) (W.supportSites.image g.index) (W.readSet.image g.index)

variable (high : Bool) (y : g.X)

local notation "W" => P.weightData d p.b step r p.Dsw Δ high y
local notation "rule" => spinRule M φ o P d p step ε r Δ hn high y

include S in
/-- The raw acceptance test has a closed graph in the read field and mark. -/
theorem rawSet_closed : IsClosed ((W).rawSet hn o) := by
  obtain ⟨C, agr, s, hinc⟩ := S.inc
  have hA : (W).supportSites ⊆ ball y P.k := Replace.Compare.ball_mono (P.radius_le S.valid high)
  refine (W).isClosed_rawSet hn o ((W).isClosed_accept_of_continuousOn hn fun t ht => ?_)
  refine (W).energy_continuousOn_buffer hn hinc hA rfl S.positive
    (P.cutoff_bounds high y) (P.cutoff_eq_zero S.valid high y) t ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · change |-step| ≤ d.τ / 64
    rw [abs_neg]
    exact S.small_time
  · rw [abs_zero]
    exact div_nonneg S.positive.le (by norm_num)
  · exact S.small_time

include S in
theorem guarded_spinRule :
    GuardedFlow (M := M) (φ := φ) (hn := hn) (η := (W).cutoff) (t₀ := (W).time)
      (w := fun a => (W).weight hn ε o a.1.1 a.2) (centre := g.index y)
      (moving := (W).supportSites.image g.index) (patch := (W).readSet.image g.index)
      d U y (P.radius high) p := by
  have hcut := P.cutoff_eq_zero S.valid high y
  have hraw (q : State g n) (z : Sph n) (hs : (q, z) ∈ (rule).support) :=
    WeightData.exists_raw_of_support hn W S.eps_pos S.eps_le o
      (rawSet_closed S o high y) M φ (g.index y) _ _ hs
  refine ⟨Finset.mem_image_of_mem _ ((CompactPass.mem_ball_iff _ _ _).mpr ?_), hcut,
    (P.radius_le S.valid high).trans S.k_le, ?_, ?_, ?_⟩
  · change siteMaxDist y y ≤ P.radius high
    rw [siteMaxDist_self]
    exact Nat.zero_le _
  · intro q (z : Sph n) hs e he
    obtain ⟨v, hv, hacc⟩ := hraw q z hs
    exact (guards_of_accept S.positive (S.near high y q.1 v z hv) hacc ⟨e, he⟩).1
  · intro q (z : Sph n) hs e he
    obtain ⟨v, hv, hacc⟩ := hraw q z hs
    exact (guards_of_accept S.positive (S.near high y q.1 v z hv) hacc ⟨e, he⟩).2
  · intro q (z : Sph n) hs hq
    obtain ⟨v, hv, hacc⟩ := hraw q z hs
    have hh := S.near high y q.1 v z hv
    have hg e := (guards_of_accept S.positive hh hacc e).1
    obtain ⟨hm, hsw, h₁, h₂⟩ := weak_of_accept S.valid S.margin S.positive hq hh hacc
    let Q : ℝ → Config g.X n := fun t => fineFlow hn (W).cutoff z t q.1
    obtain ⟨hpath, hdrop, hrise, hvar⟩ := S.tests.weak q.1 hq y high
      (fun e he => (hg ⟨e, he⟩).trans (by linarith [S.positive])) hm z h₁ h₂ Q
      (fineFlow_isProjected hn (W).cutoff z q.1)
    dsimp only
    refine ⟨fun t ht ht' => ?_, ?_, hrise, ?_⟩
    · exact ⟨(hpath t ht ht').1.trans (sub_le_sub
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right S.rise_le
          (Real.rpow_nonneg (by linarith [S.strength]) _)) ht)
        (mul_le_mul_of_nonneg_right S.path_le (sq_nonneg _))), (hpath t ht ht').2⟩
    · rw [mul_one]
      exact hdrop.trans (by linarith [S.drop_le])
    · rcases high with _ | _
      · exact Or.inl ⟨hsw rfl, hrise 1 zero_le_one le_rfl⟩
      · refine Or.inr (high_flow_weighted_decrease S.side S.rate_nonneg
          (y := y) (k := P.radius true) (fun x hx => ?_) ?_)
        · exact fineFlow_fixed hn z _ _ (hcut x hx)
        · rwa [mul_one]

include S in
/-- A strict direction has full weight on the original field. -/
theorem weight_one_of_strict {q : Config g.X n} {z : Sph n}
    (hq : ∀ e : Bond g.fine, chord q e ≤ d.τ / 32)
    (hM : high = true → P.StrictMass d q y)
    (hSw : high = false → ∀ x, siteDist x y ≤ p.Dsw → d.Ezero q x ≤ 16 / 5 * d.T)
    (hz : z ∈ P.strictDirections d U q high y) : (W).weight hn ε o q z = 1 := by
  refine (W).weight_one hn S.eps_pos S.eps_le o (rawSet_closed S o high y) q z ?_
  intro v hv
  have hv' : ∀ x ∈ (W).readSet, ‖((W).extendRead o v x : Amb n) - q x‖ ≤ 2 * ε := by
    intro x hx
    have h := hv ⟨x, hx⟩
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm] at h
    rw [(W).extendRead_inside o v ⟨x, hx⟩]
    exact h
  exact accept_of_strict S.valid S.margin S.positive S.T_pos (by linarith [S.strength])
    S.tests hq hM hSw hz (S.near high y q ((W).extendRead o v) z hv')

include S in
/-- The mass lower bound from the strict direction set. -/
theorem spinRule_mass {q : State g n}
    (hq : ∀ e : Bond g.fine, chord q.1 e ≤ d.τ / 32)
    (hM : high = true → P.StrictMass d q.1 y)
    (hSw : high = false → ∀ x, siteDist x y ≤ p.Dsw → d.Ezero q.1 x ≤ 16 / 5 * d.T)
    (hprob : MeasurableSet (P.strictDirections d U q.1 high y) ∧
      ENNReal.ofReal P.directionMass ≤ sphUnif n (P.strictDirections d U q.1 high y)) :
    P.directionMass ≤ (rule).mass q := by
  have hc := rawSet_closed S o high y
  have hbd (a : State g n × Sph n) := (W).weight_bounds hn S.eps_pos S.eps_le o hc a.1.1 a.2
  let read : State g n × Sph n → Config g.X n × Sph n := fun a => (a.1.1, a.2)
  have hread : Continuous read := (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hw := ((W).measurable_weight hn S.eps_pos o hc).comp hread.measurable
  have h := mass_of_direction_set (M := M) (φ := φ) (centre := g.index y)
    (moving := (W).supportSites.image g.index) (patch := (W).readSet.image g.index)
    (η := (W).cutoff) (t₀ := (W).time) (hn := hn)
    (fun a => (hbd a).1) hw (fun a => (hbd a).2) q hprob.1 zero_le_one
    S.valid.mass_pos.le hprob.2 (fun z hz => (weight_one_of_strict S o high y hq hM hSw hz).ge)
  rwa [one_mul] at h

end
end SigmaModel.CompactObservationSelectors.SpinParameters
