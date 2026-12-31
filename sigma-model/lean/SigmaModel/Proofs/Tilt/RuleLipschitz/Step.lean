module

public import SigmaModel.Proofs.Hist.InverseSupport.Maps
public import SigmaModel.Proofs.Tilt.RuleLipschitz.Sphere

/-!
# One-attempt bounds for `TiltRuleLipschitz` (P2:L5668–5669, L5681–5684)

The weights read their patch, and each moved block reads only its own spins.
-/

public section

open SigmaModel.Compact SigmaModel.Hist MeasureTheory
open SigmaModel.HistoryInverseSupport (join_split)

namespace SigmaModel.TiltRuleLipschitz

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n P : ℕ} [NeZero R] {C c₀ cPath : ℝ}
  {d : StepData X Y (Site R R) J n}

/-- Sum of chords on the fine and observation sites of a set of blocks. -/
noncomputable abbrev chordSum (d : StepData X Y (Site R R) J n) (D : Finset (Site R R))
    (r r' : State X Y n) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : X ⊕ Y => d.blockOf z ∈ D),
    dist (joinState r z) (joinState r' z)

omit [Fintype J] [LinearOrder J] [NeZero R] in
private theorem state_norm_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : 3 ≤ n) (D : Finset (Site R R)) {f : State X Y n → E}
    (hf : ContDiffOn ℝ 1 (normalizedExtension (f ∘ splitState)) (ambientChart Set.univ))
    (hloc : ∀ r r', d.Agree D r r' → f r = f r') {M : ℝ} (hM : 0 ≤ M)
    (hjet : ∀ (r : State X Y n) (z : X ⊕ Y) (v : Amb n), ‖v‖ ≤ 1 →
      ‖jet (f ∘ splitState) (joinState r) (fun _ : Fin 1 => z) (fun _ => v)‖ ≤ M)
    (r r' : State X Y n) : ‖f r - f r'‖ ≤ 2 * M * chordSum d D r r' := by
  refine norm_sub_le_sum_chord (by omega) (f ∘ splitState) hf
    (Finset.univ.filter fun z : X ⊕ Y => d.blockOf z ∈ D) ?_ hM ?_ (joinState r) (joinState r')
  · intro q q' h
    exact hloc _ _ fun z hz => by
      rw [join_split, join_split]
      exact h z (by simp [hz])
  · intro q z _ v hv
    have h := hjet (splitState q) z v hv
    simpa only [join_split, jet, iteratedFDeriv_one_apply] using h

/-- The pass and marked failure weights are Lipschitz in the chords of their patch. -/
theorem weights (hn : 3 ≤ n) (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (j : J) (r r' : State X Y n) :
    |(d.rules j).pass r - (d.rules j).pass r'| ≤
        (2 * C) * d.b ^ P * chordSum d (d.rules j).patch r r' ∧
    ∀ mark, |(d.rules j).fail (r, mark) - (d.rules j).fail (r', mark)| ≤
        (2 * C) * d.b ^ P * chordSum d (d.rules j).patch r r' := by
  have hlocal (s s' : State X Y n) (ha : d.Agree (d.rules j).patch s s') :=
    (h.locality j).2.2.2 s s' (fun x hx => ha (.inl x) hx) (fun y hy => ha (.inr y) hy)
  have hbound {f : State X Y n → ℝ} (hf : Hist.SmoothOn f Set.univ)
      (hloc : ∀ s s', d.Agree (d.rules j).patch s s' → f s = f s')
      (hjet : ∀ (s : State X Y n) (z : X ⊕ Y) (v : Amb n), ‖v‖ ≤ 1 →
        |jointJet f s (fun _ : Fin 1 => z) (fun _ => v)| ≤ C * d.b ^ P) :
      |f r - f r'| ≤ (2 * C) * d.b ^ P * chordSum d (d.rules j).patch r r' := by
    unfold Hist.SmoothOn at hf
    rw [Set.preimage_univ] at hf
    have hM := mul_nonneg (zero_le_one.trans h.positive.1)
      (pow_nonneg (zero_le_one.trans h.positive.2.1) P)
    simpa only [Real.norm_eq_abs, mul_assoc] using
      state_norm_sub_le hn (d := d) (d.rules j).patch (hf.of_le (by simp)) hloc hM
        (fun s z v hv => by simpa only [jointJet, Real.norm_eq_abs] using hjet s z v hv) r r'
  have := (h.normalized j).1
  obtain ⟨m⟩ := nonempty_of_isProbabilityMeasure (d.rules j).reference
  refine ⟨hbound (hs.factors j m).1 (fun s s' ha => (hlocal s s' ha).1) ?_, ?_⟩
  · intro s z v hv
    exact ((hs.quantitative 1 (fun _ => z) (fun _ => v) s le_rfl (by decide)
      (fun _ => hv)).2 j m).1
  · intro mark
    refine hbound (hs.factors j mark).2.1 (fun s s' ha => (hlocal s s' ha).2.1 mark) ?_
    intro s z v hv
    exact ((hs.quantitative 1 (fun _ => z) (fun _ => v) s le_rfl (by decide)
      (fun _ => hv)).2 j mark).2.1

/-- A mark has a Lipschitz bound on each block, uniform in the size of its patch. -/
theorem mark_chord (hn : 3 ≤ n) (h : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (j : J) (mark : (d.rules j).Mark) (o : Site R R) (r r' : State X Y n) :
    chordSum d {o} ((d.rules j).map mark r) ((d.rules j).map mark r') ≤
      (2 * C * C) * chordSum d {o} r r' := by
  have hC : 0 ≤ C := zero_le_one.trans h.positive.1
  let K := Finset.univ.filter (fun z : X ⊕ Y => d.blockOf z ∈ ({o} : Finset (Site R R)))
  have hcoord (z : X ⊕ Y) (hz : z ∈ K) :
      dist (joinState ((d.rules j).map mark r) z) (joinState ((d.rules j).map mark r') z) ≤
        (2 * C) * chordSum d {o} r r' := by
    have hz' : d.blockOf z = o := by simpa [K] using hz
    change ‖(joinState ((d.rules j).map mark r) z : Amb n) -
        (joinState ((d.rules j).map mark r') z : Amb n)‖ ≤ _
    refine state_norm_sub_le hn (d := d) {o}
      (f := fun s => (joinState ((d.rules j).map mark s) z : Amb n))
      ((hs.maps j mark z _ (Or.inl rfl)).of_le (by simp)) ?_ hC ?_ r r'
    · intro s s' ha
      have hb := (h.blockMap j mark).1 o s s'
        (fun x hx => ha (.inl x) (Finset.mem_singleton.mpr hx))
        (fun y hy => ha (.inr y) (Finset.mem_singleton.mpr hy))
      cases z with
      | inl x => exact congrArg Subtype.val (hb.1 x hz')
      | inr y => exact congrArg Subtype.val (hb.2 y hz')
    · intro s w v hv
      exact (hs.mapBound 1 (fun _ => w) (fun _ => v) s le_rfl (by decide)
        (fun _ => hv) j mark z).1
  have hcard : (K.card : ℝ) ≤ C := by simpa only [K, Finset.mem_singleton] using h.blockSize o
  calc
    chordSum d {o} ((d.rules j).map mark r) ((d.rules j).map mark r') ≤
        ∑ _ ∈ K, (2 * C) * chordSum d {o} r r' := Finset.sum_le_sum hcoord
    _ = (K.card : ℝ) * ((2 * C) * chordSum d {o} r r') := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ C * ((2 * C) * chordSum d {o} r r') :=
      mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => dist_nonneg))
    _ = (2 * C * C) * chordSum d {o} r r' := by ring

end SigmaModel.TiltRuleLipschitz
