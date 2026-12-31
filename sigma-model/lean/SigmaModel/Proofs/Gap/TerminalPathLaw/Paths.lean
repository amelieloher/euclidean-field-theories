module

public import SigmaModel.Proofs.Gap.TerminalPathLaw.Geometry
public import SigmaModel.Defs.Del.Costs
public import SigmaModel.Defs.Compact.Tests

/-!
# The two kinds of motion in the path of `GapTerminalPathLaw` (P2:L6209–6216)

`spread` places the path of `ProbRectSpinPath` on the four faces, leaving all other spins at
their values. `turn` rotates the spins of a set of sites by independent small rotations.
-/

public section

open MeasureTheory
open scoped NNReal

namespace SigmaModel.GapTerminalPathLaw

open Compact Del

variable {R n : ℕ}

/-- Rotate the spins of the sites of `I`, each by its own rotation, to time `t`. -/
@[expose] def turn {O : Type*} (act : ℝ × (O × Sph n) → Sph n) (I : Finset (Site R R)) (t : ℝ)
    (o : I → O) (q : Config (Site R R) n) : Config (Site R R) n :=
  fun x => if h : x ∈ I then act (t, (o ⟨x, h⟩, q x)) else q x

theorem turn_of_notMem {O : Type*} (act : ℝ × (O × Sph n) → Sph n) {I : Finset (Site R R)}
    (t : ℝ) (o : I → O) (q : Config (Site R R) n) {x : Site R R} (hx : x ∉ I) :
    turn act I t o q x = q x := by
  simp [turn, hx]

theorem turn_zero {O : Type*} {act : ℝ × (O × Sph n) → Sph n}
    (h0 : ∀ o q, act (0, (o, q)) = q) (I : Finset (Site R R)) (o : I → O)
    (q : Config (Site R R) n) : turn act I 0 o q = q := by
  funext x
  unfold turn
  split_ifs
  · exact h0 _ _
  · rfl

theorem measurable_turn {O Ω : Type*} [MeasurableSpace O] [MeasurableSpace Ω]
    {act : ℝ × (O × Sph n) → Sph n} (hact : Measurable act) (I : Finset (Site R R))
    {t : Ω → ℝ} {o : Ω → I → O} {q : Ω → Config (Site R R) n} (ht : Measurable t)
    (ho : Measurable o) (hq : Measurable q) :
    Measurable (fun w => turn act I (t w) (o w) (q w)) := by
  refine Measurable.of_eval fun x => ?_
  unfold turn
  have hqx : Measurable (fun w => q w x) := (measurable_pi_apply x).comp hq
  by_cases h : x ∈ I
  · simp only [dite_eq_left h]
    exact hact.comp (ht.prodMk (((measurable_pi_apply _).comp ho).prodMk hqx))
  · simp only [dite_eq_right h]
    exact hqx

/-- A rotation which is slow on the set `B` moves every chord by at most twice its speed. -/
theorem chord_turn_le {O : Type*} {act : ℝ × (O × Sph n) → Sph n} {B : Set O} {ε : ℝ}
    (hε : 0 ≤ ε) (h0 : ∀ o q, act (0, (o, q)) = q)
    (hlip : ∀ o ∈ B, ∀ q, LipschitzOnWith ε.toNNReal (fun t => act (t, (o, q))) (Set.Icc 0 1))
    {I : Finset (Site R R)} {o : I → O} (ho : ∀ i, o i ∈ B) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (q : Config (Site R R) n) (e : Bond R) :
    chord (turn act I t o q) e ≤ chord q e + 2 * ε := by
  have move (x : Site R R) : dist (turn act I t o q x) (q x) ≤ ε := by
    unfold turn
    split_ifs with h
    · have := (hlip _ (ho ⟨x, h⟩) (q x)).dist_le_mul t ht 0 (Set.left_mem_Icc.2 zero_le_one)
      rw [h0, Real.coe_toNNReal _ hε, Real.dist_0_eq_abs, abs_of_nonneg ht.1] at this
      exact this.trans (mul_le_of_le_one_right hε ht.2)
    · simpa using hε
  unfold chord
  rw [← dist_eq_norm, ← dist_eq_norm, ← Subtype.dist_eq, ← Subtype.dist_eq]
  have h1 := dist_triangle4 (turn act I t o q e.1) (q e.1) (q e.tip) (turn act I t o q e.tip)
  have h2 := move e.1
  have h3 := move e.tip
  rw [dist_comm (q e.tip)] at h1
  linarith

open Classical in
/-- The path `F` of the rectangle, placed at the origin `o`. -/
@[expose] noncomputable def spread {a b : ℕ}
    (F : (Config (ProbRect a b) n × Config (ProbRect a b) n) × ℝ → Config (ProbRect a b) n)
    (o : Site R R) (q q' : Config (Site R R) n) (t : ℝ) : Config (Site R R) n :=
  fun x => if h : ∃ p : ProbRect a b, emb o p = x then
    F ((q ∘ emb o, q' ∘ emb o), t) h.choose else q x

theorem measurable_spread {Ω : Type*} [MeasurableSpace Ω] {a b : ℕ}
    {F : (Config (ProbRect a b) n × Config (ProbRect a b) n) × ℝ → Config (ProbRect a b) n}
    (hF : Measurable F) (o : Site R R) {q q' : Ω → Config (Site R R) n} {t : Ω → ℝ}
    (hq : Measurable q) (hq' : Measurable q') (ht : Measurable t) :
    Measurable (fun w => spread F o (q w) (q' w) (t w)) := by
  refine Measurable.of_eval fun x => ?_
  unfold spread
  by_cases h : ∃ p : ProbRect a b, emb o p = x
  · simp only [dite_eq_left h]
    have h1 : Measurable (fun w => (q w ∘ emb (a := a) (b := b) o)) :=
      Measurable.of_eval fun p => (measurable_pi_apply _).comp hq
    have h2 : Measurable (fun w => (q' w ∘ emb (a := a) (b := b) o)) :=
      Measurable.of_eval fun p => (measurable_pi_apply _).comp hq'
    exact (measurable_pi_apply _).comp (hF.comp ((h1.prodMk h2).prodMk ht))
  · simp only [dite_eq_right h]
    exact (measurable_pi_apply _).comp hq

private theorem step_of_edge {a b : ℕ} (o : Site R R) {p p' : ProbRect a b}
    (h : probRectEdge p p') : ∃ μ : Fin 2, emb o p + step R R μ = emb o p' := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨0, ?_⟩
    unfold emb
    rw [add_assoc, ← h1, ← h2]
    congr 1
    exact Prod.ext (by simp [step]) (by simp [step])
  · refine ⟨1, ?_⟩
    unfold emb
    rw [add_assoc, ← h1, ← h2]
    congr 1
    exact Prod.ext (by simp [step]) (by simp [step])

private theorem chord_eq_dist (q : Config (Site R R) n) (e : Bond R) :
    chord q e = dist (q e.1) (q e.tip) := by
  rw [Subtype.dist_eq, dist_eq_norm]
  rfl

/-- The path on the four faces joins two fields which agree off the interior, keeps the chords
short and moves only interior spins. P2:L6209–6210. -/
theorem spread_facts [NeZero R] {a b : ℕ} (ha : a + 2 ≤ R) (hb : b + 2 ≤ R) (hR : 3 ≤ R)
    (o : Site R R) {K D : ℝ} (hK0 : 0 < K) {C : ℝ≥0}
    {F : (Config (ProbRect a b) n × Config (ProbRect a b) n) × ℝ → Config (ProbRect a b) n}
    (hF : ∀ q q' : Config (ProbRect a b) n,
      (∀ x y, probRectEdge x y → dist (q x) (q y) ≤ D / K ∧ dist (q' x) (q' y) ≤ D / K) →
      (∀ x, probRectBoundary x → q x = q' x) →
      F ((q, q'), 0) = q ∧ F ((q, q'), 1) = q' ∧
      (∀ x, LipschitzOnWith C (fun t => F ((q, q'), t) x) (Set.Icc 0 1)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∀ x, probRectBoundary x → F ((q, q'), t) x = q x) ∧
        ∀ x y, probRectEdge x y → dist (F ((q, q'), t) x) (F ((q, q'), t) y) ≤ (C : ℝ) / K)
    (I : Finset (Site R R)) (hI : I = box o a b \ Gap.boundary (box o a b))
    {q q' : Config (Site R R) n} (hq : ∀ e, chord q e ≤ D / K) (hq' : ∀ e, chord q' e ≤ D / K)
    (hag : agreesOff I q q') :
    spread F o q q' 0 = q ∧ spread F o q q' 1 = q' ∧
      (∀ x, LipschitzOnWith C (fun t => spread F o q q' t x) (Set.Icc 0 1)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ x ∉ I, spread F o q q' t x = q x) ∧
        ∀ e, chord (spread F o q q' t) e ≤ max (C : ℝ) D / K := by
  classical
  have hinj := emb_injective o ha hb
  have hin : ∀ (q'' : Config (Site R R) n), (∀ e, chord q'' e ≤ D / K) →
      ∀ p p' : ProbRect a b, probRectEdge p p' →
        dist (q'' (emb o p)) (q'' (emb o p')) ≤ D / K := by
    intro q'' h p p' he
    obtain ⟨μ, hμ⟩ := step_of_edge o he
    have := h (emb o p, μ)
    rw [chord_eq_dist] at this
    exact hμ ▸ this
  have hbd : ∀ p : ProbRect a b, probRectBoundary p → q (emb o p) = q' (emb o p) := by
    intro p hp
    refine hag _ ?_
    rw [hI, Finset.mem_sdiff, not_and, not_not]
    exact fun _ => perimeter_mem_boundary o ha hb hR hp
  obtain ⟨h0, h1, hlip, ht⟩ := hF (q ∘ emb o) (q' ∘ emb o)
    (fun p p' he => ⟨hin q hq p p' he, hin q' hq' p p' he⟩) hbd
  have on (t : ℝ) (p : ProbRect a b) :
      spread F o q q' t (emb o p) = F ((q ∘ emb o, q' ∘ emb o), t) p := by
    have h : ∃ p' : ProbRect a b, emb o p' = emb o p := ⟨p, rfl⟩
    rw [spread, dite_eq_left h, hinj h.choose_spec]
  have off (t : ℝ) {x : Site R R} (hx : x ∉ box o a b) : spread F o q q' t x = q x := by
    rw [spread, dite_eq_right (mt mem_box.2 hx)]
  have keep : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∉ I, spread F o q q' t x = q x := by
    intro t htt x hx
    by_cases h : x ∈ box o a b
    · rw [hI, Finset.mem_sdiff, not_and, not_not] at hx
      obtain ⟨p, rfl⟩ := mem_box.1 h
      rw [on]
      exact (ht t htt).1 p (perimeter_of_boundary o (hx h))
    · exact off t h
  have zero : spread F o q q' 0 = q := by
    funext x
    by_cases h : x ∈ box o a b
    · obtain ⟨p, rfl⟩ := mem_box.1 h
      rw [on, h0]
      rfl
    · exact off 0 h
  have one : spread F o q q' 1 = q' := by
    funext x
    by_cases h : x ∈ box o a b
    · obtain ⟨p, rfl⟩ := mem_box.1 h
      rw [on, h1]
      rfl
    · rw [off 1 h]
      refine hag x ?_
      rw [hI, Finset.mem_sdiff]
      exact fun h' => h h'.1
  refine ⟨zero, one, fun x => ?_, fun t htt => ⟨keep t htt, fun e => ?_⟩⟩
  · by_cases h : x ∈ box o a b
    · obtain ⟨p, rfl⟩ := mem_box.1 h
      simp only [on]
      exact hlip p
    · simp only [off _ h]
      exact (LipschitzWith.const' (q x)).lipschitzOnWith
  have hC : (C : ℝ) / K ≤ max (C : ℝ) D / K ∧ D / K ≤ max (C : ℝ) D / K :=
    ⟨div_le_div_of_nonneg_right (le_max_left _ _) hK0.le,
      div_le_div_of_nonneg_right (le_max_right _ _) hK0.le⟩
  have out (x : Site R R) (hx : x ∉ box o a b) := off t hx
  have mixed (x y : Site R R) (μ : Fin 2) (hx : x ∈ box o a b) (hy : y ∉ box o a b)
      (h : y = x + step R R μ ∨ y + step R R μ = x) : spread F o q q' t x = q x := by
    obtain ⟨p, rfl⟩ := mem_box.1 hx
    rw [on]
    exact (ht t htt).1 p (perimeter_of_bond o hy μ h)
  rw [chord_eq_dist]
  by_cases h1 : e.1 ∈ box o a b
  · by_cases h2 : e.tip ∈ box o a b
    · obtain ⟨p, hp⟩ := mem_box.1 h1
      obtain ⟨p', hp'⟩ := mem_box.1 h2
      have he : probRectEdge p p' := by
        refine edge_of_step o ha hb e.2 ?_
        rw [hp, hp']
        rfl
      rw [← hp, ← hp', on, on]
      exact ((ht t htt).2 p p' he).trans hC.1
    · rw [mixed e.1 e.tip e.2 h1 h2 (Or.inl rfl), out e.tip h2, ← chord_eq_dist]
      exact (hq e).trans hC.2
  · by_cases h2 : e.tip ∈ box o a b
    · rw [mixed e.tip e.1 e.2 h2 h1 (Or.inr rfl), out e.1 h1, ← chord_eq_dist]
      exact (hq e).trans hC.2
    · rw [out e.1 h1, out e.tip h2, ← chord_eq_dist]
      exact (hq e).trans hC.2

end SigmaModel.GapTerminalPathLaw
