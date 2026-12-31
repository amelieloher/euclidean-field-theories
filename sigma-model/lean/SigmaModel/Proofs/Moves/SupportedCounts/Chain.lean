module

public import SigmaModel.Statements.Moves.SupportedCounts
public import SigmaModel.Proofs.Moves.EndCounts.Words

/-! # The spin moves of a supported word with observations (P2:L1686–1706, L1720)

A supported word starting in the chart τ/8 has a chain of certified spin moves whose states are
all the fine states of the word. Noise moves fix the fine state and do not raise noise chords,
so each one lowers a local noise potential by `cnoise`. Serves CompactSupportedCounts.
-/

public section

namespace SigmaModel.CompactSupportedCounts

open Compact MoveEndCounts MovePotential Bg.PathGeometry

/-- Consecutive certified spin moves: centres and the states after each move. -/
def SpinChain {R n : ℕ} [NeZero R] (d : Tests) (U : Config (Site R R) n → ℝ)
    (k D : ℕ) (c₀ : ℝ) : Config (Site R R) n → List (Site R R × Config (Site R R) n) → Prop
  | _, [] => True
  | q, a :: l => SpinCertificate d U k D c₀ a.1 q a.2 ∧ SpinChain d U k D c₀ a.2 l

/-- The indexed form of a chain. -/
theorem SpinChain.certificate {R n : ℕ} [NeZero R] {d : Tests}
    {U : Config (Site R R) n → ℝ} {k D : ℕ} {c₀ : ℝ} {q : Config (Site R R) n}
    {l : List (Site R R × Config (Site R R) n)} (h : SpinChain d U k D c₀ q l)
    (i : Fin l.length) :
    SpinCertificate d U k D c₀ (getElem l i.val i.isLt).1
      (getElem (q :: l.map Prod.snd) i.val (by simp))
      (getElem (q :: l.map Prod.snd) (i.val + 1) (by simp)) := by
  induction l generalizing q with
  | nil => exact i.elim0
  | cons a l ih =>
    obtain ⟨j, hj⟩ := i
    cases j with
    | zero => exact h.1
    | succ j =>
      have h' := ih h.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      simp only [List.map_cons, List.getElem_cons_succ] at h' ⊢
      exact h'

/-- A certified move keeps the field in the chart τ/8. -/
theorem chart_of_certificate {R n : ℕ} [NeZero R] {d : Tests} (hτ : 0 < d.τ)
    {U : Config (Site R R) n → ℝ} {k D : ℕ} {c₀ : ℝ} {y : Site R R}
    {q q' : Config (Site R R) n} (h : SpinCertificate d U k D c₀ y q q')
    (hq : q ∈ chart (d.τ / 8)) : q' ∈ chart (d.τ / 8) := by
  obtain ⟨r, _, hout, hch, _⟩ := h
  intro e
  by_cases he : e.1 ∈ ball y r ∨ e.tip ∈ ball y r
  · exact lt_of_le_of_lt (hch e he).2 (by linarith)
  · rw [not_or] at he
    have h₁ : chord q' e = chord q e := by
      unfold chord
      rw [hout e.1 he.1, hout e.tip he.2]
    rw [h₁]
    exact hq e

/-- A noise failure, as opposed to a spin failure or a success. -/
def isNoise {X Y B J : Type*} [DecidableEq B] {block : X → B} {obs : Y → B} {n : ℕ}
    {rules : J → MoveRule X Y B block obs n} (a : Attempt rules) : Bool :=
  decide (a.2.map (rules a.1).kind = some .noise)

/-- The noise energy of the blocks near `o`. -/
@[expose] noncomputable def noisePotential {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (k : ℕ) (o : g.Y)
    (z : Config g.X n × Config g.Y n) : ℝ :=
  ∑ Z ∈ ball o (4 * k), (g.noiseChord φ z.1 z.2 Z) ^ 2 / 2

/-- Two blocks of one moving set are within the square of radius `4 * k`. -/
private theorem mem_ball_of_moving {R k : ℕ} {s : Finset (Site R R)} {c a o : Site R R}
    (hs : s ⊆ ball c k) (ha : a ∈ s) (ho : o ∈ s) : a ∈ ball o (4 * k) := by
  have h₁ := ball_dist (hs ha)
  have h₂ := ball_dist (hs ho)
  rw [Bg.PathGeometry.dist_comm] at h₂
  exact mem_ball_of_dist ((dist_triangle _ _ _).trans ((Nat.add_le_add h₁ h₂).trans (by omega)))

private theorem noiseChord_nonneg {n : ℕ} (g : Grid) (φ : ℝ → ℝ) (q : Config g.X n)
    (V : Config g.Y n) (Y : g.Y) : 0 ≤ g.noiseChord φ q V Y := norm_nonneg _

private theorem noisePotential_mono {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {k : ℕ} {o : g.Y}
    {z z' : Config g.X n × Config g.Y n}
    (h : ∀ Z, g.noiseChord φ z'.1 z'.2 Z ≤ g.noiseChord φ z.1 z.2 Z) :
    noisePotential g φ k o z' ≤ noisePotential g φ k o z :=
  Finset.sum_le_sum fun Z _ => by
    have := pow_le_pow_left₀ (noiseChord_nonneg g φ z'.1 z'.2 Z) (h Z) 2
    linarith

/-- Splitting the failures touching a block into spin and noise failures. -/
theorem touches_split {X Y B J : Type*} [DecidableEq B] {block : X → B} {obs : Y → B} {n : ℕ}
    {rules : J → MoveRule X Y B block obs n} (o : B) (w : List (Attempt rules)) :
    (w.filter (touches o)).length =
      (w.filter fun a => touches o a && !isNoise a).length +
        (w.filter fun a => touches o a && isNoise a).length := by
  rw [List.length_eq_length_filter_add (l := w.filter (touches o)) isNoise, Nat.add_comm,
    List.filter_filter, List.filter_filter]
  congr 2
  · exact List.filter_congr fun a _ => Bool.and_comm _ _
  · exact List.filter_congr fun a _ => Bool.and_comm _ _

/-- What a supported word does: the spin moves form a chain through all its fine states, noise
chords do not increase, and the failures near a block are charged to the chain and to the
noise potential. -/
structure WordRecord {n : ℕ} {J : Type} (g : Grid) (φ : ℝ → ℝ) (d : Tests)
    (U : Config g.X n → ℝ) (rules : J → MoveRule g.X g.Y g.Y g.index id n) (k kf Dsw : ℕ)
    (c₀ cnoise : ℝ) (z : Config g.X n × Config g.Y n) (w : List (Attempt rules))
    (l : List (g.X × Config g.X n)) : Prop where
  chain : SpinChain d U kf Dsw c₀ z.1 l
  mem : ∀ m, (runState z (w.take m)).1 ∈ z.1 :: l.map Prod.snd
  chords : ∀ m Y, g.noiseChord φ (runState z (w.take m)).1 (runState z (w.take m)).2 Y ≤
    g.noiseChord φ z.1 z.2 Y
  spin : ∀ o, (w.filter fun a => touches o a && !isNoise a).length ≤
    (l.filter fun p => decide (g.index p.1 ∈ ball o (4 * k))).length
  noise : ∀ o, cnoise * (w.filter fun a => touches o a && isNoise a).length +
    noisePotential g φ k o (runState z w) ≤ noisePotential g φ k o z

variable {n : ℕ} {J : Type} {g : Grid} {φ : ℝ → ℝ} {d : Tests} {U : Config g.X n → ℝ}
  {rules : J → MoveRule g.X g.Y g.Y g.index id n} {k kf Dsw : ℕ} {c₀ cnoise : ℝ}
  {z : Config g.X n × Config g.Y n} {a : Attempt rules} {w : List (Attempt rules)}
  {l : List (g.X × Config g.X n)}

/-- A success changes nothing. -/
private theorem WordRecord.cons_success (ha : failureAt a = false)
    (h : WordRecord g φ d U rules k kf Dsw c₀ cnoise z w l) :
    WordRecord g φ d U rules k kf Dsw c₀ cnoise z (a :: w) l := by
  have hz : attemptMap a z = z := attemptMap_of_success ha z
  have ht : ∀ o, touches o a = false := fun o => by simp [touches, ha]
  refine ⟨h.chain, fun m => ?_, fun m Y => ?_, fun o => ?_, fun o => ?_⟩
  · cases m with
    | zero => exact List.mem_cons_self
    | succ m =>
      rw [List.take_succ_cons, runState_cons, hz]
      exact h.mem m
  · cases m with
    | zero => exact le_rfl
    | succ m =>
      rw [List.take_succ_cons, runState_cons, hz]
      exact h.chords m Y
  · rw [List.filter_cons_of_neg (by simp [ht])]
    exact h.spin o
  · rw [List.filter_cons_of_neg (by simp [ht]), runState_cons, hz]
    exact h.noise o

/-- A noise failure keeps the fine state and lowers the noise potential near its blocks. -/
private theorem WordRecord.cons_noise (hn : isNoise a = true) (hf : failureAt a = true)
    (hmov : (rules a.1).moving ⊆ ball (rules a.1).centre k)
    (hfine : (attemptMap a z).1 = z.1)
    (hdrop : ∃ Y ∈ (rules a.1).moving,
      (g.noiseChord φ (attemptMap a z).1 (attemptMap a z).2 Y) ^ 2 / 2 ≤
        (g.noiseChord φ z.1 z.2 Y) ^ 2 / 2 - cnoise)
    (hmono : ∀ Y, g.noiseChord φ (attemptMap a z).1 (attemptMap a z).2 Y ≤
      g.noiseChord φ z.1 z.2 Y)
    (h : WordRecord g φ d U rules k kf Dsw c₀ cnoise (attemptMap a z) w l) :
    WordRecord g φ d U rules k kf Dsw c₀ cnoise z (a :: w) l := by
  refine ⟨hfine ▸ h.chain, fun m => ?_, fun m Y => ?_, fun o => ?_, fun o => ?_⟩
  · cases m with
    | zero => exact List.mem_cons_self
    | succ m =>
      rw [List.take_succ_cons, runState_cons, ← hfine]
      exact h.mem m
  · cases m with
    | zero => exact le_rfl
    | succ m =>
      rw [List.take_succ_cons, runState_cons]
      exact (h.chords m Y).trans (hmono Y)
  · rw [List.filter_cons_of_neg (by simp [hn])]
    exact h.spin o
  · have hrec := h.noise o
    rw [runState_cons]
    by_cases ho : o ∈ (rules a.1).moving
    · have ht : (touches o a && isNoise a) = true := by simp [touches, hf, hn, ho]
      rw [List.filter_cons_of_pos (p := fun a => touches o a && isNoise a) ht, List.length_cons,
        Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      obtain ⟨Y, hY, hY'⟩ := hdrop
      have hpot : noisePotential g φ k o (attemptMap a z) + cnoise ≤
          noisePotential g φ k o z := by
        have hmem : Y ∈ ball o (4 * k) := mem_ball_of_moving hmov hY ho
        unfold noisePotential
        rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem]
        have hsum := noisePotential_mono (g := g) (φ := φ) (z := z) (z' := attemptMap a z)
          (k := k) (o := o) hmono
        have herase : ∑ Z ∈ (ball o (4 * k)).erase Y,
              (g.noiseChord φ (attemptMap a z).1 (attemptMap a z).2 Z) ^ 2 / 2 ≤
            ∑ Z ∈ (ball o (4 * k)).erase Y, (g.noiseChord φ z.1 z.2 Z) ^ 2 / 2 :=
          Finset.sum_le_sum fun Z _ => by
            have := pow_le_pow_left₀ (noiseChord_nonneg g φ (attemptMap a z).1
              (attemptMap a z).2 Z) (hmono Z) 2
            linarith
        linarith
      linarith
    · have ht : (touches o a && isNoise a) = false := by simp [touches, ho]
      rw [List.filter_cons_of_neg (p := fun a => touches o a && isNoise a) (by simp [ht])]
      exact hrec.trans (noisePotential_mono hmono)

/-- A spin failure adds its certificate to the chain. -/
private theorem WordRecord.cons_spin (hn : isNoise a = false)
    (hmov : (rules a.1).moving ⊆ ball (rules a.1).centre k)
    {y : g.X} (hy : g.index y ∈ (rules a.1).moving)
    (hcert : SpinCertificate d U kf Dsw c₀ y z.1 (attemptMap a z).1)
    (hchords : ∀ Y, g.noiseChord φ (attemptMap a z).1 (attemptMap a z).2 Y =
      g.noiseChord φ z.1 z.2 Y)
    (h : WordRecord g φ d U rules k kf Dsw c₀ cnoise (attemptMap a z) w l) :
    WordRecord g φ d U rules k kf Dsw c₀ cnoise z (a :: w) ((y, (attemptMap a z).1) :: l) := by
  refine ⟨⟨hcert, h.chain⟩, fun m => ?_, fun m Y => ?_, fun o => ?_, fun o => ?_⟩
  · cases m with
    | zero => exact List.mem_cons_self
    | succ m =>
      rw [List.take_succ_cons, runState_cons]
      exact List.mem_cons_of_mem _ (h.mem m)
  · cases m with
    | zero => exact le_rfl
    | succ m =>
      rw [List.take_succ_cons, runState_cons]
      exact (h.chords m Y).trans (hchords Y).le
  · have hrec := h.spin o
    by_cases ht : (touches o a && !isNoise a) = true
    · have ho : o ∈ (rules a.1).moving := by
        simp only [touches, Bool.and_eq_true, decide_eq_true_eq] at ht
        exact ht.1.2
      have hnear : g.index y ∈ ball o (4 * k) := mem_ball_of_moving hmov hy ho
      rw [List.filter_cons_of_pos (p := fun a => touches o a && !isNoise a) ht,
        List.filter_cons_of_pos (by simpa using hnear)]
      exact Nat.succ_le_succ hrec
    · rw [List.filter_cons_of_neg (p := fun a => touches o a && !isNoise a) ht]
      refine hrec.trans ?_
      exact ((List.sublist_cons_self _ _).filter _).length_le
  · rw [List.filter_cons_of_neg (by simp [hn]), runState_cons]
    exact (h.noise o).trans (noisePotential_mono fun Y => (hchords Y).le)

/-- Every supported word from the chart τ/8 has a record. P2:L1686–1706, L1720. -/
theorem exists_wordRecord {paths : Bool} (hτ : 0 < d.τ)
    (hmov : ∀ j, (rules j).moving ⊆ ball (rules j).centre k)
    (hspin : ∀ j, (rules j).SpinMoves d U kf Dsw c₀ paths)
    (hnoise : ∀ j, g.NoiseMoves φ d (rules j) cnoise paths)
    (w : List (Attempt rules)) (z : Config g.X n × Config g.Y n)
    (hz : z.1 ∈ chart (d.τ / 8)) (hw : SupportedWord z w) :
    ∃ l, WordRecord g φ d U rules k kf Dsw c₀ cnoise z w l := by
  induction w generalizing z with
  | nil =>
    refine ⟨[], trivial, fun m => ?_, fun m Y => ?_, fun o => ?_, fun o => ?_⟩
    · rw [List.take_nil]
      exact List.mem_cons_self
    · rw [List.take_nil]
      exact le_rfl
    · exact le_rfl
    · simp [runState]
  | cons a w ih =>
    rw [supportedWord_cons] at hw
    obtain ⟨hsup, hw⟩ := hw
    rcases hf : failureAt a with _ | _
    · have h₀ := attemptMap_of_success hf z
      rw [h₀] at hw
      obtain ⟨l, hl⟩ := ih z hz hw
      exact ⟨l, hl.cons_success hf⟩
    obtain ⟨j, m⟩ := a
    cases m with
    | none => simp [failureAt] at hf
    | some mark =>
      have hs : (z, mark) ∈ (rules j).support := hsup
      have hzτ : z.1 ∈ chart d.τ := fun e => (hz e).trans (by linarith)
      obtain ⟨_, hnk, hmono, hsame, _⟩ := hnoise j z mark hs hzτ
      by_cases hkind : (rules j).kind mark = .noise
      · obtain ⟨hfine, hdrop⟩ := hnk hkind
        obtain ⟨Y, hY, hY', _⟩ := hdrop
        have hfine' : ((attemptMap (rules := rules) ⟨j, some mark⟩) z).1 = z.1 := hfine
        obtain ⟨l, hl⟩ := ih (attemptMap (rules := rules) ⟨j, some mark⟩ z)
          (hfine'.symm ▸ hz) hw
        exact ⟨l, hl.cons_noise (by simp [isNoise, hkind]) hf (hmov j) hfine' ⟨Y, hY, hY'⟩ hmono⟩
      · obtain ⟨y, hy, hcert, _⟩ := hspin j z mark hs hzτ hkind
        have hcert' : SpinCertificate d U kf Dsw c₀ y z.1
            (attemptMap (rules := rules) ⟨j, some mark⟩ z).1 := hcert
        obtain ⟨l, hl⟩ := ih (attemptMap (rules := rules) ⟨j, some mark⟩ z)
          (chart_of_certificate hτ hcert' hz) hw
        exact ⟨_, hl.cons_spin (by simp [isNoise, hkind]) (hmov j) hy hcert' (hsame hkind)⟩

end SigmaModel.CompactSupportedCounts
