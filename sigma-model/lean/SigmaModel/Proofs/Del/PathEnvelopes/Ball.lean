module

public import SigmaModel.Statements.Del.Balls
public import SigmaModel.Proofs.Del.PathEnvelopes.Common
public import SigmaModel.Proofs.Del.PathEnvelopes.Insertion
public import SigmaModel.Proofs.Compact.Laws.WeightSupport

/-!
# `DelBallPathEnvelope.proof` (P2:L3927, L3943)

A path with the strict reserves `eps/2` and `2δ` is kept inside `P`, the exterior of a nearby
admissible pair is attached to all of its points, and two short arcs join the nearby endpoints
to it.  Arcs stay arcs and prescribed profile jumps stay exact jumps.  Hence the strict paths
have relative neighbourhoods of pairs with a path of the weaker kind, and no path is selected
measurably.
-/

public section

namespace SigmaModel

namespace DelBallPathEnvelope

open Compact Del InnerProductGeometry Set
open DelPathEnvelope
open scoped Topology

/-- Adding one vertex and one step at each end of a finite chain. -/
private theorem chain_extend {α : Type*} {m : ℕ} (V : α → Prop) (S : ℝ → α → α → Prop)
    (w : Fin (m + 1) → α) (len : Fin m → ℝ) (a b : α) (la lb : ℝ)
    (hla : 0 ≤ la) (hlb : 0 ≤ lb) (hlen : ∀ j, 0 ≤ len j)
    (hVa : V a) (hVw : ∀ j, V (w j)) (hVb : V b)
    (hSa : S la a (w 0)) (hS : ∀ j, S (len j) (w j.castSucc) (w j.succ))
    (hSb : S lb (w (Fin.last m)) b) :
    ∃ v : Fin (m + 2 + 1) → α, ∃ l : Fin (m + 2) → ℝ,
      v 0 = a ∧ v (Fin.last (m + 2)) = b ∧ (∀ j, 0 ≤ l j) ∧
      ∑ j, l j = la + ∑ j, len j + lb ∧ (∀ j, V (v j)) ∧
      ∀ j, S (l j) (v j.castSucc) (v j.succ) := by
  set w' : Fin (m + 1 + 1) → α := Fin.snoc w b with hw'
  set len' : Fin (m + 1) → ℝ := Fin.snoc len lb with hlen'
  have hw'0 : w' 0 = w 0 := by
    rw [hw', ← Fin.castSucc_zero, Fin.snoc_castSucc]
  have hV' : ∀ j, V (w' j) := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa [hw'] using hVb
    | cast i => simpa [hw'] using hVw i
  have hS' : ∀ j, S (len' j) (w' j.castSucc) (w' j.succ) := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      simp only [hw', hlen', Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last]
      exact hSb
    | cast i =>
      simp only [hw', hlen', Fin.snoc_castSucc, Fin.succ_castSucc]
      exact hS i
  have hl' : ∀ j, 0 ≤ len' j := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa [hlen'] using hlb
    | cast i => simpa [hlen'] using hlen i
  refine ⟨Fin.cons a w', Fin.cons la len', rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Fin.succ_last, Fin.cons_succ, hw', Fin.snoc_last]
  · exact Fin.cases (by simpa using hla) (fun i => by simpa using hl' i)
  · rw [Fin.sum_cons, hlen', Fin.sum_snoc, add_assoc]
  · exact Fin.cases (by simpa using hVa) (fun i => by simpa using hV' i)
  · refine Fin.cases ?_ (fun i => ?_)
    · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, hw'0]
      exact hSa
    · simp only [← Fin.succ_castSucc, Fin.cons_succ]
      exact hS' i

/-- A profile jump with strict reserves stays an exact profile jump when both ends receive a
nearby common exterior, provided the energy varies by at most `eps/2` there. -/
private theorem profileJump_glue {R : ℕ} [NeZero R] (P faces : Finset (Site R R))
    (ψ : ℝ → ℝ) (hψ : InsertionCutoff ψ) (D s : ℝ) (hD : 1 ≤ D) (hs : 1 ≤ s)
    (hR : 100000 * (D * s + 1) < R) (frame : Sph 3 → Sph 3)
    (hfaces : ∀ p ∈ faces, testSquare D s p ⊆ P) (E : Spins R 3 → ℝ) (M M' eps δ : ℝ)
    (heps : 0 < eps) (hM : M ≤ M' + eps / 2) (p a b : Spins R 3)
    (hnear : ∀ u : Spins R 3, u = a ∨ u = b →
      dist u (Del.glue P p u) < δ ∧ E (Del.glue P p u) ≤ E u + eps / 2)
    (h : profileJump ψ D s frame faces E M (eps / 2) (2 * δ) a b) :
    profileJump ψ D s frame faces E M' eps δ (Del.glue P p a) (Del.glue P p b) := by
  obtain ⟨p₀, hp₀, phase, sign, flat, high, hor, hhigh, hmar, hEflat⟩ := h
  obtain ⟨hd, hEl⟩ := hnear flat
    (hor.imp (fun h => h.1.symm) (fun h => h.1.symm))
  refine ⟨p₀, hp₀, phase, sign, Del.glue P p flat, Del.glue P p high, ?_, ?_, ?_, ?_⟩
  · rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
    · exact Or.inr ⟨by rw [h1], by rw [h2]⟩
  · rw [hhigh]
    exact (insertionMap_glue hψ hD hs hR frame (hfaces p₀ hp₀) phase sign p flat).symm
  · intro u hu
    refine hmar u ?_
    have := dist_triangle flat (Del.glue P p flat) u
    linarith
  · linarith

/-- Every strict ball path has a relative neighbourhood of pairs with a weaker one. -/
private theorem eventually_ballPath {R : ℕ} [NeZero R] (t : Tests)
    (P faces : Finset (Site R R)) (U : Spins R 3 → ℝ) (hU : ContinuousOn U (chart t.τ))
    (ψ : ℝ → ℝ) (hψ : InsertionCutoff ψ) (D s : ℝ) (hD : 1 ≤ D) (hs : 1 ≤ s)
    (hR : 100000 * (D * s + 1) < R) (frame : Sph 3 → Sph 3)
    (hfaces : ∀ p ∈ faces, testSquare D s p ⊆ P)
    (eps δ length : ℝ) (N : ℕ) (heps : 0 < eps) (hδ : 0 < δ) (q q' : Spins R 3)
    (h : BallPath t P faces U ψ D s frame (eps / 2) (2 * δ) length N q q') :
    ∀ᶠ z in 𝓝 (q, q'), agreesOff P z.1 z.2 →
      BallPath t P faces U ψ D s frame eps δ (length + 1) (N + 2) z.1 z.2 := by
  set E : Spins R 3 → ℝ := spinEnergy t U with hEdef
  -- the reserves, chosen independently of the path
  set A : Set (Spins R 3) := {v | marginAt t P (2 * δ) v} with hAdef
  have hAchart : closure A ⊆ chart t.τ := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := Metric.mem_closure_iff.1 hx (2 * δ) (by linarith)
    exact (hv x (by rwa [dist_comm])).1
  have hEc : ContinuousOn E (chart t.τ) := hU.add (CompactLaws.continuous_V t).continuousOn
  obtain ⟨ρ₁, hρ₁, hE⟩ := exists_radius_of_compact (K := closure A)
    isClosed_closure.isCompact (CompactLaws.isOpen_chart t.τ) hAchart hEc (half_pos heps)
  set σ : ℝ := min δ ρ₁ with hσdef
  have hσ : 0 < σ := lt_min hδ hρ₁
  have hσδ : σ ≤ δ := min_le_left _ _
  have hσρ : σ ≤ ρ₁ := min_le_right _ _
  set e₀ : ℝ := min (1 / 2) (σ / 2) with he₀
  have he₀pos : 0 < e₀ := lt_min (by norm_num) (half_pos hσ)
  have he₀le : e₀ ≤ 1 / 2 := min_le_left _ _
  have he₀σ : e₀ ≤ σ / 2 := min_le_right _ _
  obtain ⟨ρ₂, hρ₂, hang₂⟩ := exists_angle_lt (n := 3) he₀pos
  set ρ : ℝ := min ρ₂ (σ / 2) with hρdef
  have hρ : 0 < ρ := lt_min hρ₂ (half_pos hσ)
  have hρρ₂ : ρ ≤ ρ₂ := min_le_left _ _
  have hρσ : ρ ≤ σ / 2 := min_le_right _ _
  have hnear : ∀ c w : Spins R 3, marginAt t P (2 * δ) c → dist c w < σ →
      marginAt t P δ w ∧ E w ≤ E c + eps / 2 ∧ E c ≤ E w + eps / 2 := by
    intro c w hc hcw
    have h' := abs_lt.1 (hE c (subset_closure hc) w (hcw.trans_le hσρ))
    refine ⟨fun u hu => hc u ?_, by linarith [h'.2], by linarith [h'.1]⟩
    have := dist_triangle c w u
    linarith
  -- the given path and the nearby pair
  obtain ⟨m, hm, v, len, v0, v1, hlen, hsum, hv, hstep⟩ := h
  change (∑ j, len j) ≤ length at hsum
  have hq : marginAt t P (2 * δ) q := v0 ▸ (hv 0).2.1
  have hq' : marginAt t P (2 * δ) q' := v1 ▸ (hv (Fin.last m)).2.1
  have hagq' : agreesOff P q q' := v1 ▸ (hv (Fin.last m)).1
  refine Metric.eventually_nhds_iff.2 ⟨ρ, hρ, ?_⟩
  rintro ⟨p, p'⟩ hz hpp
  rw [Prod.dist_eq, max_lt_iff] at hz
  obtain ⟨hp, hp'⟩ := hz
  simp only at hp hp' hpp ⊢
  have hqp : dist q p < ρ := by rwa [dist_comm]
  have hqp' : dist q' p' < ρ := by rwa [dist_comm]
  set M : ℝ := max (E q) (E q') with hM
  set H : ℝ := max (E p) (E p') + 4 * eps with hH
  have hEq : E q ≤ E p + eps / 2 := (hnear q p hq (by linarith)).2.2
  have hEq' : E q' ≤ E p' + eps / 2 := (hnear q' p' hq' (by linarith)).2.2
  have hMp : M ≤ max (E p) (E p') + eps / 2 := by
    refine max_le (hEq.trans ?_) (hEq'.trans ?_)
    · linarith [le_max_left (E p) (E p')]
    · linarith [le_max_right (E p) (E p')]
  -- attaching the new exterior to a point of the path
  have hlift : ∀ u : Spins R 3, agreesOff P q u → marginAt t P (2 * δ) u →
      agreesOff P p (Del.glue P p u) ∧ marginAt t P δ (Del.glue P p u) ∧
        dist u (Del.glue P p u) < σ ∧ E (Del.glue P p u) ≤ E u + eps / 2 := by
    intro u hag hu
    have hd : dist u (Del.glue P p u) < σ := (dist_glue_le P hag).trans_lt (by linarith)
    refine ⟨fun x hx => ?_, (hnear _ _ hu hd).1, hd, (hnear _ _ hu hd).2.1⟩
    rw [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx]
  have hpoint : ∀ u : Spins R 3, agreesOff P q u → marginAt t P (2 * δ) u →
      E u ≤ M + 4 * (eps / 2) → agreesOff P p (Del.glue P p u) ∧
        marginAt t P δ (Del.glue P p u) ∧ E (Del.glue P p u) ≤ H := by
    intro u hag hu hEu
    obtain ⟨h1, h2, -, h4⟩ := hlift u hag hu
    exact ⟨h1, h2, by linarith⟩
  -- the two short arcs
  have harc : ∀ a b c : Spins R 3, agreesOff P a b →
      (∀ x, angle (a x : Amb 3) (b x : Amb 3) ≤ e₀) → dist c a < ρ →
      marginAt t P (2 * δ) c → E c ≤ M → compactArc t P E H δ e₀ a b := by
    intro a b c hab hangle hca hc hEcM
    obtain ⟨f, f0, f1, hf, ha, hd⟩ := exists_config_arc P a b he₀pos.le hab hangle
    refine ⟨he₀pos.le, f, f0, f1, fun τ hτ => ⟨hf τ hτ, ?_⟩, ha⟩
    have hct : dist c (f τ) < σ := by
      have := dist_triangle c a (f τ)
      linarith [hd τ hτ]
    obtain ⟨h1, h2, -⟩ := hnear c (f τ) hc hct
    exact ⟨h1, by linarith⟩
  have hangle : ∀ a b : Sph 3, dist a b < ρ → angle (a : Amb 3) (b : Amb 3) ≤ e₀ :=
    fun a b hab => (hang₂ a b (hab.trans_le hρρ₂)).le
  have hself : ∀ a : Sph 3, angle (a : Amb 3) (a : Amb 3) ≤ e₀ := by
    intro a
    rw [angle_self (ne_zero_of_mem_unit_sphere a)]
    exact he₀pos.le
  have hfirst : compactArc t P E H δ e₀ p (Del.glue P p (v 0)) := by
    rw [v0]
    refine harc p (Del.glue P p q) q ?_ (fun x => ?_) hqp hq (le_max_left _ _)
    · intro x hx
      rw [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx]
    · by_cases hx : x ∈ P
      · rw [Del.glue, Finset.piecewise_eq_of_mem _ _ _ hx]
        exact hangle _ _ ((dist_le_pi_dist p q x).trans_lt hp)
      · rw [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx]
        exact hself _
  have hlast : compactArc t P E H δ e₀ (Del.glue P p (v (Fin.last m))) p' := by
    rw [v1]
    refine harc (Del.glue P p q') p' q' ?_ (fun x => ?_) ?_ hq' (le_max_right _ _)
    · intro x hx
      rw [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx]
      exact hpp x hx
    · by_cases hx : x ∈ P
      · rw [Del.glue, Finset.piecewise_eq_of_mem _ _ _ hx]
        exact hangle _ _ ((dist_le_pi_dist q' p' x).trans_lt hqp')
      · rw [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx, ← hpp x hx]
        exact hself _
    · exact (dist_glue_le P hagq').trans_lt hqp
  -- the steps of the given path with the new exterior
  have hmid : ∀ j : Fin m,
      compactArc t P E H δ (len j) (Del.glue P p (v j.castSucc)) (Del.glue P p (v j.succ)) ∨
      profileJump ψ D s frame faces E (max (E p) (E p')) eps δ
        (Del.glue P p (v j.castSucc)) (Del.glue P p (v j.succ)) := by
    intro j
    rcases hstep j with harcj | hjump
    · refine Or.inl ?_
      obtain ⟨hl, f, f0, f1, hf, ha⟩ := harcj
      refine ⟨hl, fun τ => Del.glue P p (f τ), by simp only [f0], by simp only [f1],
        fun τ hτ => ?_, fun a ha' b hb x => ?_⟩
      · obtain ⟨hag, hmar, hEf⟩ := hf τ hτ
        have hagq : agreesOff P q (f τ) :=
          fun x hx => ((hv j.castSucc).1 x hx).trans (hag x hx)
        obtain ⟨-, h2, h3⟩ := hpoint (f τ) hagq hmar hEf
        refine ⟨fun x hx => ?_, h2, h3⟩
        simp only [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx]
      · by_cases hx : x ∈ P
        · simp only [Del.glue, Finset.piecewise_eq_of_mem _ _ _ hx]
          exact ha a ha' b hb x
        · simp only [Del.glue, Finset.piecewise_eq_of_notMem _ _ _ hx]
          rw [angle_self (ne_zero_of_mem_unit_sphere (p x))]
          exact abs_nonneg _
    · refine Or.inr (profileJump_glue P faces ψ hψ D s hD hs hR frame hfaces E M _ eps δ
        heps hMp p _ _ (fun u hu => ?_) hjump)
      have hu' : agreesOff P q u ∧ marginAt t P (2 * δ) u := by
        rcases hu with rfl | rfl
        · exact ⟨(hv j.castSucc).1, (hv j.castSucc).2.1⟩
        · exact ⟨(hv j.succ).1, (hv j.succ).2.1⟩
      obtain ⟨-, -, hd, hEl⟩ := hlift u hu'.1 hu'.2
      exact ⟨hd.trans_le hσδ, hEl⟩
  -- assembly
  have hVp : agreesOff P p p ∧ marginAt t P δ p ∧ E p ≤ H :=
    ⟨fun _ _ => rfl, (hnear q p hq (by linarith)).1, by linarith [le_max_left (E p) (E p')]⟩
  have hVp' : agreesOff P p p' ∧ marginAt t P δ p' ∧ E p' ≤ H :=
    ⟨hpp, (hnear q' p' hq' (by linarith)).1, by linarith [le_max_right (E p) (E p')]⟩
  obtain ⟨v', l', h0, h1, hl', hs', hV', hS'⟩ := chain_extend
    (fun w => agreesOff P p w ∧ marginAt t P δ w ∧ E w ≤ H)
    (fun l a b => compactArc t P E H δ l a b ∨
      profileJump ψ D s frame faces E (max (E p) (E p')) eps δ a b)
    (fun j => Del.glue P p (v j)) len p p' e₀ e₀ he₀pos.le he₀pos.le hlen hVp
    (fun j => hpoint (v j) (hv j).1 (hv j).2.1 (hv j).2.2) hVp'
    (Or.inl hfirst) hmid (Or.inl hlast)
  refine ⟨m + 2, by omega, v', l', h0, h1, hl', ?_, hV', hS'⟩
  linarith

/-- The measurable envelope of the ball paths. -/
theorem proof : DelBallPathEnvelope.Stmt := by
  intro R _ t _ P faces U hU ψ hψ D s hD hs hR frame _ hfaces eps δ length N heps hδ _
  obtain ⟨S, hS, hA, hB⟩ := exists_measurable_between
    {z : Spins R 3 × Spins R 3 |
      BallPath t P faces U ψ D s frame (eps / 2) (2 * δ) length N z.1 z.2}
    {z | BallPath t P faces U ψ D s frame eps δ (length + 1) (N + 2) z.1 z.2}
    {z | agreesOff P z.1 z.2} (isClosed_agreesOff P)
    (by
      rintro ⟨q, q'⟩ ⟨m, -, v, len, -, v1, -, -, hv, -⟩
      have h : agreesOff P q (v (Fin.last m)) := (hv (Fin.last m)).1
      rwa [v1] at h)
    (fun z hz => eventually_ballPath t P faces U hU ψ hψ D s hD hs hR frame hfaces
      eps δ length N heps hδ z.1 z.2 hz)
  exact ⟨S, hS, fun q q' h => hA h, fun z hz => hB hz⟩

end DelBallPathEnvelope

end SigmaModel
