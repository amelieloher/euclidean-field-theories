module

public import SigmaModel.Defs.Del.Slice
public import SigmaModel.Proofs.Join.PathCalculus.SphereArc
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Common tools for l.del.balls, the path envelopes (P2:L3927, L3943)

A set with a relative neighbourhood reserve inside a closed relation is separated from its
complement by a measurable set; spins that are close are joined by short arcs, sitewise; and a
function continuous on an open set is uniformly stable near a compact subset.
-/

public section

namespace SigmaModel.DelPathEnvelope

open Compact Del InnerProductGeometry MeasureTheory Set Metric
open scoped Topology

/-- If every point of `A` has a neighbourhood relative to the closed set `C ⊇ A` contained in
`B`, then a measurable set lies between `A` and `B`. No choice of witnesses is made. -/
theorem exists_measurable_between {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (A B C : Set α) (hC : IsClosed C) (hAC : A ⊆ C)
    (h : ∀ a ∈ A, ∀ᶠ z in 𝓝 a, z ∈ C → z ∈ B) :
    ∃ S : Set α, MeasurableSet S ∧ A ⊆ S ∧ S ⊆ B := by
  refine ⟨C ∩ interior {z | z ∈ C → z ∈ B},
    hC.measurableSet.inter isOpen_interior.measurableSet, ?_, ?_⟩
  · exact fun a ha => ⟨hAC ha, mem_interior_iff_mem_nhds.2 (h a ha)⟩
  · intro z hz
    have hz' : z ∈ C → z ∈ B := interior_subset (s := {z | z ∈ C → z ∈ B}) hz.2
    exact hz' hz.1

/-- Pairs of configurations with a common exterior form a closed set. -/
theorem isClosed_agreesOff {R n : ℕ} (P : Finset (Site R R)) :
    IsClosed {z : Spins R n × Spins R n | agreesOff P z.1 z.2} := by
  have h : {z : Spins R n × Spins R n | agreesOff P z.1 z.2} =
      ⋂ x ∈ {x : Site R R | x ∉ P}, {z | z.1 x = z.2 x} := by
    ext z
    simp [agreesOff]
  rw [h]
  exact isClosed_biInter fun x _ => isClosed_eq
    ((continuous_apply x).comp continuous_fst) ((continuous_apply x).comp continuous_snd)

/-- Spins which are close in chord distance are close in angle, uniformly. -/
theorem exists_angle_lt {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u v : Sph n, dist u v < ρ → angle (u : Amb n) (v : Amb n) < ε := by
  have hc : Continuous fun z : Sph n × Sph n => angle (z.1 : Amb n) (z.2 : Amb n) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    have h1 : (z.1 : Amb n) ≠ 0 := ne_zero_of_mem_unit_sphere z.1
    have h2 : (z.2 : Amb n) ≠ 0 := ne_zero_of_mem_unit_sphere z.2
    exact (InnerProductGeometry.continuousAt_angle
      (x := ((z.1 : Amb n), (z.2 : Amb n))) h1 h2).comp_of_eq
        (f := fun z : Sph n × Sph n => ((z.1 : Amb n), (z.2 : Amb n))) (by fun_prop) rfl
  obtain ⟨ρ, hρ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hc) ε hε
  refine ⟨ρ, hρ, fun u v huv => ?_⟩
  have hd : dist (u, u) (u, v) < ρ := by
    rw [Prod.dist_eq]
    exact max_lt (by rw [dist_self]; exact hρ) huv
  have h' := h hd
  have h0 : angle (u : Amb n) (u : Amb n) = 0 :=
    angle_self (ne_zero_of_mem_unit_sphere u)
  rw [Real.dist_eq, h0, zero_sub, abs_neg] at h'
  exact (le_abs_self _).trans_lt h'

/-- Simultaneous arcs of angular speed at most one which keep the exterior of `P` fixed and
stay within the duration of their starting point. -/
theorem exists_config_arc {R : ℕ} [NeZero R] (P : Finset (Site R R)) (a b : Spins R 3)
    {d : ℝ} (hd : 0 ≤ d) (hab : agreesOff P a b)
    (hangle : ∀ x, angle (a x : Amb 3) (b x : Amb 3) ≤ d) :
    ∃ f : ℝ → Spins R 3, f 0 = a ∧ f d = b ∧
      (∀ t ∈ Icc 0 d, agreesOff P a (f t)) ∧
      (∀ s ∈ Icc 0 d, ∀ t ∈ Icc 0 d, ∀ x,
        angle (f s x : Amb 3) (f t x : Amb 3) ≤ |s - t|) ∧
      ∀ t ∈ Icc 0 d, dist a (f t) ≤ d := by
  have hdim : 1 < Module.finrank ℝ (Amb 3) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    decide
  have hex (x : Site R R) :
      ∃ f : ℝ → Sph 3, f 0 = a x ∧ f d = b x ∧ (x ∉ P → ∀ t, f t = a x) ∧
        ∀ s ∈ Icc 0 d, ∀ t ∈ Icc 0 d, angle (f s : Amb 3) (f t : Amb 3) ≤ |s - t| := by
    by_cases hx : x ∈ P
    · obtain ⟨f, f0, f1, ha⟩ :=
        JoinPathCalculus.exists_sphere_arc hdim (a x) (b x) d (hangle x)
      exact ⟨f, f0, f1, fun h => False.elim (h hx), ha⟩
    · refine ⟨fun _ => a x, rfl, hab x hx, fun _ _ => rfl, fun s _ t _ => ?_⟩
      rw [angle_self (ne_zero_of_mem_unit_sphere (a x))]
      exact abs_nonneg _
  choose f f0 f1 hf ha using hex
  refine ⟨fun t x => f x t, funext f0, funext f1, fun t _ x hx => (hf x hx t).symm,
    fun s hs t ht x => ha x s hs t ht, fun t ht => (dist_pi_le_iff hd).2 fun x => ?_⟩
  have hu : ‖(f x t : Amb 3)‖ = 1 := by simp
  have hv : ‖(a x : Amb 3)‖ = 1 := by simp
  have h := ha x t ht 0 ⟨le_rfl, hd⟩
  rw [f0 x, sub_zero, abs_of_nonneg ht.1] at h
  change dist (a x : Amb 3) (f x t : Amb 3) ≤ d
  rw [dist_comm, dist_eq_norm]
  exact ((JoinPathCalculus.unit_chord_le_angle hu hv).trans h).trans ht.2

/-- A function continuous on an open set varies little near a compact subset of that set. -/
theorem exists_radius_of_compact {α : Type*} [PseudoMetricSpace α] {K O : Set α}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) {E : α → ℝ} (hE : ContinuousOn E O)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ y, dist x y < ρ → |E y - E x| < ε := by
  have h := hK.uniformContinuousAt_of_continuousAt E
    (fun a ha => hE.continuousAt (hO.mem_nhds (hKO ha))) (Metric.dist_mem_uniformity hε)
  obtain ⟨ρ, hρ, h'⟩ := Metric.mem_uniformity_dist.1 h
  refine ⟨ρ, hρ, fun x hx y hxy => ?_⟩
  have := h' hxy hx
  change dist (E x) (E y) < ε at this
  rw [dist_comm, Real.dist_eq] at this
  exact this

/-- Replacing the exterior of `v` by that of `p` moves it by at most `dist q p`, when `v` has
the exterior of `q`. -/
theorem dist_glue_le {R : ℕ} [NeZero R] (P : Finset (Site R R)) {p q v : Spins R 3}
    (h : agreesOff P q v) : dist v (Del.glue P p v) ≤ dist q p := by
  refine (dist_pi_le_iff dist_nonneg).2 fun x => ?_
  by_cases hx : x ∈ P
  · simp [Del.glue, hx]
  · rw [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx, ← h x hx]
    exact dist_le_pi_dist q p x

end SigmaModel.DelPathEnvelope
