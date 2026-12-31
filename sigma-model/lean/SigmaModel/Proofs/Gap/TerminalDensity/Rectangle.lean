module

public import SigmaModel.Defs.Gap.Last
public import SigmaModel.Statements.Prob.Path

/-!
# A rectangle containing the four incident faces
Geometry for `GapTerminalDensity`, P2:L6187, L6209–6216.
-/

public section

namespace SigmaModel.GapTerminalDensity

open Compact Gap Del Set
open scoped NNReal

private def coord {R : ℕ} (o x : Site R R) : ℕ × ℕ :=
  ((x - o).1.val, (x - o).2.val)

private def embed {R a : ℕ} (o : Site R R) (p : ProbRect a a) : Site R R :=
  o + ((p.1.val : ZMod R), (p.2.val : ZMod R))

private def interior {R : ℕ} [NeZero R] (o : Site R R) (a : ℕ) : Finset (Site R R) :=
  Finset.univ.filter fun x =>
    0 < (coord o x).1 ∧ (coord o x).1 < a ∧ 0 < (coord o x).2 ∧ (coord o x).2 < a

private theorem coord_embed {R a : ℕ} [NeZero R] (ha : a < R)
    (o : Site R R) (p : ProbRect a a) :
    coord o (embed o p) = (p.1.val, p.2.val) := by
  unfold coord embed
  rw [add_comm o, add_sub_cancel_right]
  exact Prod.ext (ZMod.val_natCast_of_lt (by omega : p.1.val < R))
    (ZMod.val_natCast_of_lt (by omega : p.2.val < R))

private theorem embed_coord {R a : ℕ} [NeZero R] {o x : Site R R}
    (h₁ : (coord o x).1 ≤ a) (h₂ : (coord o x).2 ≤ a) :
    embed o (⟨_, Nat.lt_succ_of_le h₁⟩, ⟨_, Nat.lt_succ_of_le h₂⟩) = x := by
  unfold embed coord
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  change o + (x - o) = x
  abel

private theorem card_interior {R a : ℕ} [NeZero R] (o : Site R R) :
    (interior o a).card ≤ (a + 1)^2 := by
  refine (Finset.card_le_card (t := Finset.univ.image (embed (a := a) o)) ?_).trans ?_
  · intro x hx
    obtain ⟨_, h₁, _, h₂⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, embed_coord h₁.le h₂.le⟩
  · exact Finset.card_image_le.trans (by simp [Fintype.card_prod, sq])

private theorem axisWidth_le {R K : ℕ} (hK : 0 < K) (j : ℕ) :
    Cal.axisWidth K R j < 2 * K := by
  have := Nat.mod_lt R hK
  unfold Cal.axisWidth
  split_ifs <;> omega

private theorem start_next {R K : ℕ} [NeZero (R / K)] (hw : 2 ≤ R / K)
    (c : ZMod (R / K)) :
    (terminalStart K R c.val : ZMod R) + (Cal.axisWidth K R c.val : ZMod R) =
      (terminalStart K R (c + 1).val : ZMod R) := by
  have : Fact (1 < R / K) := ⟨by omega⟩
  have hc := c.val_lt
  rw [ZMod.val_add, ZMod.val_one]
  by_cases h : c.val + 1 < R / K
  · rw [Nat.mod_eq_of_lt h, ← Nat.cast_add]
    congr 1
    unfold terminalStart Cal.axisWidth
    rw [Nat.mul_succ]
    simp only [Nat.add_one_ne_zero, ite_false]
    by_cases hz : c.val = 0
    · simp [hz]
    · simp [hz, add_comm, add_left_comm]
  · have e : c.val + 1 = R / K := by omega
    rw [e, Nat.mod_self, ← Nat.cast_add]
    have hne : c.val ≠ 0 := by omega
    have he : terminalStart K R c.val + Cal.axisWidth K R c.val = R := by
      have hm := Nat.div_add_mod R K
      have hmul := congrArg (K * ·) e
      rw [Nat.mul_succ] at hmul
      simp [terminalStart, Cal.axisWidth, hne]
      omega
    rw [he, ZMod.natCast_self]
    norm_num [terminalStart]

private theorem axis_inside {R K : ℕ} [NeZero R] [NeZero (R / K)]
    (hK : 0 < K) (hR : 4 * K + 1 < R) (hw : 2 ≤ R / K) (c j : ZMod (R / K))
    (hj : j = c ∨ j = c + 1) {i : ℕ} (hi : i ≤ Cal.axisWidth K R j.val) :
    let u := ((terminalStart K R j.val : ZMod R) + (i : ZMod R) -
      ((terminalStart K R c.val : ZMod R) - 1)).val
    0 < u ∧ u < 4 * K := by
  have hc := axisWidth_le (R := R) hK c.val
  have hjw := axisWidth_le (R := R) hK j.val
  rcases hj with hj | hj <;> subst j
  · have e : (terminalStart K R c.val : ZMod R) + (i : ZMod R) -
        ((terminalStart K R c.val : ZMod R) - 1) = ((i + 1 : ℕ) : ZMod R) := by
      push_cast
      abel
    dsimp only
    rw [e, ZMod.val_natCast_of_lt (by omega)]
    omega
  · have e : (terminalStart K R (c + 1).val : ZMod R) + (i : ZMod R) -
        ((terminalStart K R c.val : ZMod R) - 1) =
        ((Cal.axisWidth K R c.val + i + 1 : ℕ) : ZMod R) := by
      rw [← start_next hw c]
      push_cast
      abel
    dsimp only
    rw [e, ZMod.val_natCast_of_lt (by omega)]
    omega

private def origin {R K : ℕ} (z : Site (R / K) (R / K)) : Site R R :=
  ((terminalStart K R (z.1 - 1).val : ZMod R) - 1,
   (terminalStart K R (z.2 - 1).val : ZMod R) - 1)

private theorem face_inside {R K : ℕ} [NeZero R] [NeZero (R / K)] (hK : 0 < K)
    (hR : 4 * K + 1 < R) (hw : 2 ≤ R / K) {z y : Site (R / K) (R / K)}
    (h₁ : y.1 = z.1 - 1 ∨ y.1 = z.1) (h₂ : y.2 = z.2 - 1 ∨ y.2 = z.2) :
    Cal.faceSites (R := R) (K := K) y ⊆ interior (origin z) (4 * K) := by
  intro x hx
  obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hx
  have hi : ij.1.val ≤ Cal.axisWidth K R y.1.val := by simpa [Cal.sideLen] using ij.1.isLt
  have hj : ij.2.val ≤ Cal.axisWidth K R y.2.val := by
    simpa [Cal.sideLen, show (1 : Fin 2) ≠ 0 by decide] using ij.2.isLt
  have h₁' := axis_inside hK hR hw (z.1 - 1) y.1 (by simpa using h₁) hi
  have h₂' := axis_inside hK hR hw (z.2 - 1) y.2 (by simpa using h₂) hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁'.1, h₁'.2, h₂'.1, h₂'.2⟩

private theorem incident_inside {R K : ℕ} [NeZero R] [NeZero (R / K)] (hK : 0 < K)
    (hR : 4 * K + 1 < R) (hw : 2 ≤ R / K) (z : Site (R / K) (R / K)) :
    Cal.incident (R := R) (K := K) z ⊆ interior (origin z) (4 * K) := by
  intro x hx
  simp only [Cal.incident, Finset.mem_union] at hx
  rcases hx with (((h | h) | h) | h)
  · exact face_inside hK hR hw (Or.inr rfl) (Or.inr rfl) h
  · exact face_inside hK hR hw (Or.inl rfl)
      (Or.inr (by simp [step])) h
  · exact face_inside hK hR hw (Or.inr (by simp [step])) (Or.inl rfl) h
  · exact face_inside hK hR hw (Or.inl (by simp [step]))
      (Or.inl (by simp [step])) h

private theorem successor_val {R a : ℕ} [NeZero R] (ha : a + 1 < R) (x : ZMod R)
    (h : (0 < x.val ∧ x.val < a) ∨ (0 < (x + 1).val ∧ (x + 1).val < a)) :
    (x + 1).val = x.val + 1 ∧ (x + 1).val ≤ a := by
  have : Fact (1 < R) := ⟨by omega⟩
  have hx := x.val_lt
  have e : (x + 1).val = (x.val + 1) % R := by rw [ZMod.val_add, ZMod.val_one]
  by_cases hlt : x.val + 1 < R
  · rw [Nat.mod_eq_of_lt hlt] at e
    omega
  · have he : x.val + 1 = R := by omega
    rw [he, Nat.mod_self] at e
    omega

private theorem edge_embed {R a : ℕ} (o : Site R R) {p p' : ProbRect a a}
    (he : probRectEdge p p') : ∃ i : Fin 2, Bond.tip (embed o p, i) = embed o p' := by
  rcases he with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
  · refine ⟨0, ?_⟩
    change (embed o p) + step R R 0 = embed o p'
    simp [embed, ← h₁, ← h₂, step, add_assoc]
  · refine ⟨1, ?_⟩
    change (embed o p) + step R R 1 = embed o p'
    simp [embed, ← h₁, ← h₂, step, add_assoc]

private theorem edge_coords {R a : ℕ} [NeZero R] (ha : a + 1 < R)
    (o : Site R R) (e : Bond R) (he : e.1 ∈ interior o a ∨ e.tip ∈ interior o a) :
    ∃ p p' : ProbRect a a, (p.1.val, p.2.val) = coord o e.1 ∧
      (p'.1.val, p'.2.val) = coord o e.tip ∧ probRectEdge p p' := by
  obtain ⟨x, i⟩ := e
  have hh : (0 < (coord o x).1 ∧ (coord o x).1 < a ∧
      0 < (coord o x).2 ∧ (coord o x).2 < a) ∨
      (0 < (coord o (x + step R R i)).1 ∧ (coord o (x + step R R i)).1 < a ∧
      0 < (coord o (x + step R R i)).2 ∧ (coord o (x + step R R i)).2 < a) := by
    simpa only [interior, Finset.mem_filter, Finset.mem_univ, true_and, Bond.tip] using he
  have hd : x + step R R i - o = (x - o) + step R R i := by abel
  simp only [Bond.tip, coord, hd] at hh ⊢
  set u := (x - o).1
  set v := (x - o).2
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have hstep : step R R 0 = (1, 0) := rfl
    simp only [hstep, Prod.fst_add, Prod.snd_add, add_zero] at hh ⊢
    have hs := successor_val ha u (by rcases hh with h | h <;> tauto)
    have hb : v.val ≤ a := by
      rcases hh with h | h
      · exact h.2.2.2.le
      · exact h.2.2.2.le
    refine ⟨(⟨u.val, by omega⟩, ⟨v.val, by omega⟩),
      (⟨(u + 1).val, by omega⟩, ⟨v.val, by omega⟩), rfl, rfl, Or.inl ⟨hs.1.symm, rfl⟩⟩
  · have hstep : step R R 1 = (0, 1) := rfl
    simp only [hstep, Prod.fst_add, Prod.snd_add, add_zero] at hh ⊢
    have hs := successor_val ha v (by rcases hh with h | h <;> tauto)
    have hb : u.val ≤ a := by
      rcases hh with h | h
      · exact h.2.1.le
      · exact h.2.1.le
    refine ⟨(⟨u.val, by omega⟩, ⟨v.val, by omega⟩),
      (⟨u.val, by omega⟩, ⟨(v + 1).val, by omega⟩), rfl, rfl, Or.inr ⟨hs.1.symm, rfl⟩⟩

private theorem spread_path {R a n K : ℕ} [NeZero R]
    (ha : a + 1 < R) (o : Site R R) {D : ℝ} {V : ℝ≥0}
    (extend : ∀ q q' : Config (ProbRect a a) n,
      (∀ x y, probRectEdge x y → dist (q x) (q y) ≤ D / K ∧ dist (q' x) (q' y) ≤ D / K) →
      (∀ x, probRectBoundary x → q x = q' x) →
      ∃ γ : ℝ → Config (ProbRect a a) n,
        γ 0 = q ∧ γ 1 = q' ∧ (∀ x, LipschitzOnWith V (fun t => γ t x) (Icc 0 1)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (∀ x, probRectBoundary x → γ t x = q x) ∧
          ∀ x y, probRectEdge x y → dist (γ t x) (γ t y) ≤ (V : ℝ) / K)
    {q v : Config (Site R R) n} (hq : ∀ e, chord q e ≤ D / K)
    (hv : ∀ e, chord v e ≤ D / K) (hag : agreesOff (interior o a) q v) :
    ∃ γ : ℝ → Config (Site R R) n, γ 0 = q ∧ γ 1 = v ∧
      (∀ x, LipschitzOnWith V (fun t => γ t x) (Icc 0 1)) ∧
      (∀ x ∉ interior o a, ∀ t ∈ Icc (0 : ℝ) 1, γ t x = q x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ e, chord (γ t) e ≤ max D (V : ℝ) / K := by
  have hdist (w : Config (Site R R) n) (e : Bond R) :
      dist (w e.1) (w e.tip) = chord w e := rfl
  have hbound (p : ProbRect a a) (hp : probRectBoundary p) : embed o p ∉ interior o a := by
    have ha' : a < R := by omega
    simp only [interior, Finset.mem_filter, Finset.mem_univ, true_and, coord_embed ha']
    unfold probRectBoundary at hp
    rcases hp with h | h | h | h <;> omega
  obtain ⟨g, h0, h1, hL, hg⟩ := extend (q ∘ embed o) (v ∘ embed o)
    (fun p p' he => by
      obtain ⟨i, hi⟩ := edge_embed o he
      have hq' := hq (embed o p, i)
      have hv' := hv (embed o p, i)
      rw [← hdist, hi] at hq' hv'
      exact ⟨hq', hv'⟩)
    (fun p hp => hag _ (hbound p hp))
  let γ (t : ℝ) (x : Site R R) :=
    if h : (coord o x).1 ≤ a ∧ (coord o x).2 ≤ a then
      g t (⟨_, Nat.lt_succ_of_le h.1⟩, ⟨_, Nat.lt_succ_of_le h.2⟩)
    else q x
  have read (t : ℝ) (p : ProbRect a a) (x : Site R R)
      (hp : (p.1.val, p.2.val) = coord o x) : γ t x = g t p := by
    have h : (coord o x).1 ≤ a ∧ (coord o x).2 ≤ a := by
      rw [← hp]
      exact ⟨Nat.le_of_lt_succ p.1.isLt, Nat.le_of_lt_succ p.2.isLt⟩
    unfold γ
    rw [dite_eq_left h]
    congr 1
    exact Prod.ext (Fin.ext (congrArg Prod.fst hp).symm) (Fin.ext (congrArg Prod.snd hp).symm)
  have hfixed (x : Site R R) (hx : x ∉ interior o a) (t : ℝ) (ht : t ∈ Icc 0 1) :
      γ t x = q x := by
    unfold γ
    split_ifs with h
    · let p : ProbRect a a := (⟨_, Nat.lt_succ_of_le h.1⟩, ⟨_, Nat.lt_succ_of_le h.2⟩)
      have hp : probRectBoundary p := by
        simp only [interior, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        unfold probRectBoundary
        dsimp only [p]
        omega
      exact ((hg t ht).1 p hp).trans (congrArg q (embed_coord h.1 h.2))
    · rfl
  refine ⟨γ, ?_, ?_, ?_, hfixed, ?_⟩
  · funext x
    unfold γ
    split_ifs with h
    · rw [h0]
      exact congrArg q (embed_coord h.1 h.2)
    · rfl
  · funext x
    unfold γ
    split_ifs with h
    · rw [h1]
      exact congrArg v (embed_coord h.1 h.2)
    · exact hag x fun hx => by
        have hh := (Finset.mem_filter.mp hx).2
        exact h ⟨hh.2.1.le, hh.2.2.2.le⟩
  · intro x
    dsimp only [γ]
    split_ifs
    · exact hL _
    · exact LipschitzOnWith.of_dist_le_mul (fun _ _ _ _ => by rw [dist_self]; positivity)
  · intro t ht e
    by_cases he : e.1 ∈ interior o a ∨ e.tip ∈ interior o a
    · obtain ⟨p, p', hp, hp', he'⟩ := edge_coords ha o e he
      rw [← hdist, read t p _ hp, read t p' _ hp']
      exact ((hg t ht).2 p p' he').trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    · push Not at he
      rw [← hdist, hfixed _ he.1 t ht, hfixed _ he.2 t ht, hdist]
      exact (hq e).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Enclose the four faces in a square of side four mesh lengths and extend the rectangular
spin path by the fixed exterior. -/
theorem incident_path {R K n : ℕ} [NeZero R] {D : ℝ} {V : ℝ≥0}
    (hK : 0 < K) (hR : 4 * K + 1 < R)
    (F : (Config (ProbRect (4 * K) (4 * K)) n × Config (ProbRect (4 * K) (4 * K)) n) × ℝ →
      Config (ProbRect (4 * K) (4 * K)) n)
    (hF : ∀ q q' : Config (ProbRect (4 * K) (4 * K)) n,
      (∀ x y, probRectEdge x y → dist (q x) (q y) ≤ D / K ∧ dist (q' x) (q' y) ≤ D / K) →
      (∀ x, probRectBoundary x → q x = q' x) →
      F ((q, q'), 0) = q ∧ F ((q, q'), 1) = q' ∧
      (∀ x, LipschitzOnWith V (fun t => F ((q, q'), t) x) (Icc 0 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (∀ x, probRectBoundary x → F ((q, q'), t) x = q x) ∧
        ∀ x y, probRectEdge x y → dist (F ((q, q'), t) x) (F ((q, q'), t) y) ≤ (V : ℝ) / K)
    (z : Site (R / K) (R / K)) {q v : Config (Site R R) n}
    (hq : ∀ e, chord q e ≤ D / K) (hv : ∀ e, chord v e ≤ D / K)
    (hag : agreesOff (incidentInterior (R := R) (K := K) z) q v) :
    ∃ (I : Finset (Site R R)) (γ : ℝ → Config (Site R R) n),
      I.card ≤ (4 * K + 1)^2 ∧ γ 0 = q ∧ γ 1 = v ∧
      (∀ x, LipschitzOnWith V (fun t => γ t x) (Icc 0 1)) ∧
      (∀ x ∉ I, ∀ t ∈ Icc (0 : ℝ) 1, γ t x = q x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ e, chord (γ t) e ≤ max D (V : ℝ) / K := by
  have hw : 2 ≤ R / K := (Nat.le_div_iff_mul_le hK).2 (by omega)
  have : NeZero (R / K) := ⟨by omega⟩
  have hin := incident_inside hK hR hw z
  refine ⟨interior (origin z) (4 * K), ?_⟩
  obtain ⟨γ, hγ⟩ := spread_path hR (origin z)
    (fun p p' he hb => ⟨fun t => F ((p, p'), t), hF p p' he hb⟩) hq hv
    (fun x hx => hag x fun hxI => hx (hin (Finset.mem_sdiff.mp hxI).1))
  exact ⟨γ, card_interior _, hγ⟩

end SigmaModel.GapTerminalDensity
