module

public import SigmaModel.Statements.Del.Balls
public import SigmaModel.Proofs.Del.PathEnvelopes.Common
public import SigmaModel.Proofs.Join.PathCalculus.Calculus

/-!
# `DelMicroscopicPathEnvelope.proof` (P2:L3927, L3943)

The representative path is kept inside `P`, the exterior of the nearby pair is attached to it,
and two short arcs join the nearby endpoints to it.  The strict joining paths therefore have
relative neighbourhoods of admissible pairs, and no path is selected measurably.
-/

public section

namespace SigmaModel

namespace DelMicroscopicPathEnvelope

open Compact Del InnerProductGeometry Set
open DelPathEnvelope
open scoped Topology

/-- The total normalized energy is continuous. -/
private theorem continuous_energy {R : ℕ} [NeZero R] :
    Continuous (fun q : Spins R 3 => energyOn 1 Finset.univ q) := by
  unfold energyOn bondEnergy
  fun_prop

/-- Every strict joining path has a relative neighbourhood of pairs with a weaker one. -/
private theorem eventually_joinPath {R : ℕ} [NeZero R] (P : Finset (Site R R))
    (eps length : ℝ) (heps : 0 < eps) (q q' : Spins R 3)
    (h : JoinPath Finset.univ P q q' length
      (max (torusEnergy 1 q) (torusEnergy 1 q') + eps)) :
    ∀ᶠ z in 𝓝 (q, q'), agreesOff P z.1 z.2 → JoinPath Finset.univ P z.1 z.2 (length + 1)
      (max (torusEnergy 1 z.1) (torusEnergy 1 z.2) + 4 * eps) := by
  set E : Spins R 3 → ℝ := fun v => energyOn 1 Finset.univ v with hEdef
  have hT : ∀ v : Spins R 3, torusEnergy 1 v = E v := fun _ => rfl
  simp only [hT] at h ⊢
  obtain ⟨hlen, v, v0, v1, hfix, hang, hen⟩ := h
  obtain ⟨ρ₁, hρ₁, hE⟩ := exists_radius_of_compact (K := (univ : Set (Spins R 3)))
    isCompact_univ isOpen_univ (subset_univ _) continuous_energy.continuousOn heps
  set e₀ : ℝ := min (1 / 2) (ρ₁ / 2) with he₀
  have he₀pos : 0 < e₀ := lt_min (by norm_num) (half_pos hρ₁)
  have he₀le : e₀ ≤ 1 / 2 := min_le_left _ _
  have he₀ρ : e₀ ≤ ρ₁ / 2 := min_le_right _ _
  obtain ⟨ρ₂, hρ₂, hang₂⟩ := exists_angle_lt (n := 3) he₀pos
  set ρ : ℝ := min ρ₂ (ρ₁ / 2) with hρdef
  have hρ : 0 < ρ := lt_min hρ₂ (half_pos hρ₁)
  refine Metric.eventually_nhds_iff.2 ⟨ρ, hρ, ?_⟩
  rintro ⟨p, p'⟩ hz hpp
  rw [Prod.dist_eq, max_lt_iff] at hz
  obtain ⟨hp, hp'⟩ := hz
  simp only at hp hp' hpp ⊢
  have hρρ₁ : ρ ≤ ρ₁ / 2 := min_le_right _ _
  have hρρ₂ : ρ ≤ ρ₂ := min_le_left _ _
  have hqp : dist q p < ρ := by rwa [dist_comm]
  have hqp' : dist q' p' < ρ := by rwa [dist_comm]
  -- the energy near a point
  have hnear : ∀ c w : Spins R 3, dist c w < ρ₁ → E w ≤ E c + eps ∧ E c ≤ E w + eps := by
    intro c w hcw
    have := abs_lt.1 (hE c (mem_univ _) w hcw)
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hEq : E q ≤ E p + eps := (hnear q p (by linarith)).2
  have hEq' : E q' ≤ E p' + eps := (hnear q' p' (by linarith)).2
  have hmax : max (E q) (E q') ≤ max (E p) (E p') + eps := by
    refine max_le (hEq.trans ?_) (hEq'.trans ?_)
    · linarith [le_max_left (E p) (E p')]
    · linarith [le_max_right (E p) (E p')]
  set H : ℝ := max (E p) (E p') + 4 * eps with hH
  -- the short arcs
  have harc : ∀ a b c : Spins R 3, agreesOff P a b →
      (∀ x, angle (a x : Amb 3) (b x : Amb 3) ≤ e₀) → dist c a < ρ →
      E c ≤ max (E q) (E q') → JoinPath Finset.univ P a b e₀ H := by
    intro a b c hab hangle hca hEc
    obtain ⟨f, f0, f1, hf, ha, hd⟩ := exists_config_arc P a b he₀pos.le hab hangle
    refine ⟨he₀pos.le, f, f0, f1, fun t ht x hx => (hf t ht x hx).symm, ha, fun t ht => ?_⟩
    have hct : dist c (f t) < ρ₁ := by
      have := dist_triangle c a (f t)
      linarith [hd t ht]
    change E (f t) ≤ H
    linarith [(hnear c (f t) hct).1]
  have hangle : ∀ a b : Sph 3, dist a b < ρ → angle (a : Amb 3) (b : Amb 3) ≤ e₀ :=
    fun a b hab => (hang₂ a b (hab.trans_le hρρ₂)).le
  have hself : ∀ a : Sph 3, angle (a : Amb 3) (a : Amb 3) ≤ e₀ := by
    intro a
    rw [angle_self (ne_zero_of_mem_unit_sphere a)]
    exact he₀pos.le
  -- the vertices of the attached path
  have hagq : ∀ t ∈ Icc 0 length, agreesOff P q (v t) :=
    fun t ht x hx => (hfix t ht x hx).symm
  have h0 : (0 : ℝ) ∈ Icc 0 length := ⟨le_rfl, hlen⟩
  have h1 : length ∈ Icc 0 length := ⟨hlen, le_rfl⟩
  have hagq' : agreesOff P q q' := v1 ▸ hagq length h1
  have hfirst : JoinPath Finset.univ P p (Del.glue P p q) e₀ H := by
    refine harc p (Del.glue P p q) q ?_ (fun x => ?_) hqp (le_max_left _ _)
    · intro x hx
      rw [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx]
    · by_cases hx : x ∈ P
      · rw [Del.glue, Finset.piecewise_eq_of_mem _ _ _ hx]
        exact hangle _ _ ((dist_le_pi_dist p q x).trans_lt hp)
      · rw [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx]
        exact hself _
  have hmid : JoinPath Finset.univ P (Del.glue P p q) (Del.glue P p q') length H := by
    refine ⟨hlen, fun t => Del.glue P p (v t), by simp only [v0], by simp only [v1],
      fun t _ x hx => ?_, fun s hs t ht x => ?_, fun t ht => ?_⟩
    · simp only [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx]
    · by_cases hx : x ∈ P
      · simp only [Del.glue, Finset.piecewise_eq_of_mem _ _ _ hx]
        exact hang s hs t ht x
      · simp only [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx]
        rw [angle_self (ne_zero_of_mem_unit_sphere (p x))]
        exact abs_nonneg _
    · have hd : dist (v t) (Del.glue P p (v t)) < ρ₁ :=
        (dist_glue_le P (hagq t ht)).trans_lt (by linarith)
      have hw := (hnear _ _ hd).1
      have hv : E (v t) ≤ max (E q) (E q') + eps := hen t ht
      change E (Del.glue P p (v t)) ≤ H
      linarith
  have hlast : JoinPath Finset.univ P (Del.glue P p q') p' e₀ H := by
    refine harc (Del.glue P p q') p' q' ?_ (fun x => ?_) ?_ (le_max_right _ _)
    · intro x hx
      rw [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx]
      exact hpp x hx
    · by_cases hx : x ∈ P
      · rw [Del.glue, Finset.piecewise_eq_of_mem _ _ _ hx]
        exact hangle _ _ ((dist_le_pi_dist q' p' x).trans_lt hqp')
      · rw [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx, ← hpp x hx]
        exact hself _
    · exact (dist_glue_le P hagq').trans_lt hqp
  have hcalc := JoinPathCalculus.proof R Finset.univ P
  have h12 := (hcalc p (Del.glue P p q) (Del.glue P p q') e₀ length H H).2.1 hfirst hmid
  have h123 := (hcalc p (Del.glue P p q') p' (e₀ + length) e₀ H H).2.1 h12 hlast
  exact (hcalc p p' p' (e₀ + length + e₀) (length + 1) H H).2.2 h123 (by linarith) le_rfl
    P subset_rfl

/-- The measurable envelope of the microscopic joining paths. -/
theorem proof : DelMicroscopicPathEnvelope.Stmt := by
  intro R _ P eps length heps _
  obtain ⟨S, hS, hA, hB⟩ := exists_measurable_between
    {z : Spins R 3 × Spins R 3 | JoinPath Finset.univ P z.1 z.2 length
      (max (torusEnergy 1 z.1) (torusEnergy 1 z.2) + eps)}
    {z | JoinPath Finset.univ P z.1 z.2 (length + 1)
      (max (torusEnergy 1 z.1) (torusEnergy 1 z.2) + 4 * eps)}
    {z | agreesOff P z.1 z.2} (isClosed_agreesOff P)
    (by
      rintro ⟨q, q'⟩ ⟨hlen, v, _, v1, hfix, -, -⟩ x hx
      exact (hfix length ⟨hlen, le_rfl⟩ x hx).symm.trans (congrFun v1 x))
    (fun z hz => eventually_joinPath P eps length heps z.1 z.2 hz)
  exact ⟨S, hS, fun q q' h => hA h, fun z hz => hB hz⟩

end DelMicroscopicPathEnvelope

end SigmaModel
