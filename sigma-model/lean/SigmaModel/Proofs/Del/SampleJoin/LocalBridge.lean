module

public import SigmaModel.Statements.Del.Refinement
public import SigmaModel.Proofs.Del.SampleJoin.Arc
public import SigmaModel.Proofs.Del.SampleJoin.Blend

/-!
# The endpoint bridge in DelSampleJoin

The short normalized interpolation is an arc once its local chord and gradient
budget is supplied to DelLocalIncrement, P2:L4476–4479 and P2:L4500–4507.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact Stiff

/-- Data needed by the localized increment along a normalized bridge. -/
structure LocalBridgeBudget {R : ℕ} [NeZero R] (t : Tests) (P : Finset (Site R R))
    (rad B h κ δ : ℝ) (o : Site R R) (b : Blend (Site R R) 3) : Prop where
  off : ∀ x ∉ ball o (Nat.ceil (rad / h)), b.weight x = 0
  margin : ∀ s ∈ Set.Icc (0 : ℝ) 1, marginAt t P δ (b.path s)
  chords : ∀ s ∈ Set.Icc (0 : ℝ) 1,
    chordWindow o (Nat.ceil (100 * (rad + 10) / h)) (B * h ^ (9 / 10 : ℝ)) (b.path s)
  energy : ∀ s ∈ Set.Icc (0 : ℝ) 1,
    joinContEnergy (Del.affineField h o (b.path s)) (joinContDisk (2 * rad + 6)) ≤ B
  gradient : ∀ s ∈ Set.Icc (0 : ℝ) 1,
    gradDistanceSq (2 * rad + 6) (Del.affineField h o b.start)
      (Del.affineField h o (b.path s)) ≤ κ ^ 2

/-- Turn the endpoint energy estimate into a maximum-angular-speed arc. -/
theorem localBridge_arc (increment : DelLocalIncrement.Stmt)
    {L : ℕ} {r : Rules 3 L} (hr : r.Valid) {rad B : ℝ} (hrad : 1 ≤ rad) (hB : 1 ≤ B) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧
      ∀ (H β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
        (D : Chain (r.schedule H β R) hs), r.ChainValid D →
      ∀ i : Fin ((r.schedule H β R).J + 1),
      letI := (r.schedule H β R).levelNeZero hs false i
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      100000 * (rad + 5) / h < (r.schedule H β R).sideAt false i →
      ∀ (o : (r.schedule H β R).LevelSite false i)
        (P : Finset ((r.schedule H β R).LevelSite false i)),
        ball o (Nat.ceil (rad / h)) ⊆ P →
      ∀ (b : Blend ((r.schedule H β R).LevelSite false i) 3) (κ δ : ℝ),
        0 ≤ κ → 0 < δ → LocalBridgeBudget r.t P rad B h κ δ o b →
        let E := spinEnergy r.t ((D.laws false).U i)
        compactArc r.t P E (E b.start + C * (κ + h ^ (3 / 5 : ℝ))) δ
          (Real.pi / 2) b.start (b.path 1) := by
  obtain ⟨C, h₀, hC, hh₀, hinc⟩ := increment L r hr rad B hrad hB
  refine ⟨C, h₀, hC, hh₀, ?_⟩
  intro H β R hs D hD i
  let := (r.schedule H β R).levelNeZero hs false i
  intro h hh hsmall hside o P hP b κ δ hκ hδ hb
  let E := spinEnergy r.t ((D.laws false).U i)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have hpath (s : ℝ) (hs' : s ∈ Set.Icc (0 : ℝ) 1) :
      agreesOff (ball o (Nat.ceil (rad / h))) b.start (b.path s) :=
    fun x hx => (b.path_of_weight_zero hs' (hb.off x hx)).symm
  have hchart (s : ℝ) (hs' : s ∈ Set.Icc (0 : ℝ) 1) : b.path s ∈ chart r.t.τ :=
    ((hb.margin s hs') (b.path s) (by simpa using hδ)).1
  have hchart₀ := hchart 0 h0
  have hc₀ := hb.chords 0 h0
  have he₀ := hb.energy 0 h0
  rw [b.path_zero] at hchart₀ hc₀ he₀
  have hbound (s : ℝ) (hs' : s ∈ Set.Icc (0 : ℝ) 1) :
      E (b.path s) ≤ E b.start + C * (κ + h ^ (3 / 5 : ℝ)) := by
    have henergy := hinc H β R hs D hD i h hh hsmall hside o b.start (b.path s)
      hchart₀ (hchart s hs') (hpath s hs')
      (fun e he => ⟨hc₀ e he, hb.chords s hs' e he⟩) he₀ (hb.energy s hs')
    have hg := Real.sqrt_le_sqrt (hb.gradient s hs')
    rw [Real.sqrt_sq hκ] at hg
    have he := (le_abs_self (E (b.path s) - E b.start)).trans henergy
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hg (h ^ (3 / 5 : ℝ))) hC.le
    linarith only [he, hmul]
  have harc := compactArc_of_chordSpeed (speed := 1) one_pos
    (t := r.t) (P := P) (E := E) (v := b.path)
    (fun s hs' => ⟨fun x hx => by
      rw [b.path_zero]
      exact hpath s hs' x (fun h => hx (hP h)), hb.margin s hs', hbound s hs'⟩)
    (fun s hs' u hu x => by simpa only [one_mul] using b.path_chord_speed hs' hu x)
  simpa only [b.path_zero, mul_one] using harc

end SigmaModel.DelSampleJoin
