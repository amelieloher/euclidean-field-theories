module

public import SigmaModel.Proofs.Moves.FineMatch.Squares
public import SigmaModel.Proofs.Compact.LocalCentres.RegularGrid
public import SigmaModel.Defs.Compact.Tests
import Mathlib.Tactic.FinCases

/-!
# Block means under fine lifts of matches and under grid symmetries (P2:L1716–1720, L1769)

Shared lemmas for the targets about the local moves.

* Under `P.GridOffsets`, with an even bump, the block weights `Q`, the block sums, the block means
  and the noise chords of matched blocks agree (`match_Q`, `match_sum_Q`, `match_mean`,
  `match_noiseChord`). No margin is needed: every `Y` of the matched neighbourhood will do.
* Under `g.Symmetry σ f` on a grid without remainder the same quantities are invariant
  (`symmetry_index`, `symmetry_Q`, `symmetry_sum_Q`, `symmetry_mean`, `symmetry_noiseChord`), and
  `f` keeps fine distances and squares (`symmetry_siteDist`, `symmetry_mem_ball`).
-/

public section

namespace SigmaModel.FineMatch

open SigmaModel.Compact SigmaModel.CompactLocalCentres

/-! ## Matches -/

section Match

variable {g g' : Grid} {A : Finset g.Y} {A' : Finset g'.Y} {S : ℕ} {m : Match A A' S}
  {P : RulePatchMap g.index id g'.index id m}

/-- The matched block of the image is the image of the block. -/
theorem match_index_iff (Y : neighbourhood A S)
    (x : {x : g.X // g.index x ∈ neighbourhood A S}) :
    g.index x.val = Y.val ↔ g'.index (P.fine x).val = (m.equiv Y).val := by
  rw [fine_index]
  constructor
  · intro h
    exact congrArg (fun z => (m.equiv z).val) (Subtype.ext h : (⟨_, x.2⟩ : neighbourhood A S) = Y)
  · intro h
    exact congrArg Subtype.val (m.equiv.injective (Subtype.ext h))

/-- The sites of a block of the matched neighbourhood lie in the domain of the fine lift. -/
theorem index_mem_of_mem_block {h : Grid} {B : Finset h.Y} {s : ℕ} (Y : neighbourhood B s)
    {x : h.X} (hx : x ∈ h.block Y.val) : h.index x ∈ neighbourhood B s := by
  rw [(Finset.mem_filter.mp hx).2]
  exact Y.2

variable (P) in
private theorem image_mem_block (Y : neighbourhood A S) {x : g.X} (h : x ∈ g.block Y.val) :
    (P.fine ⟨x, index_mem_of_mem_block Y h⟩).val ∈ g'.block (m.equiv Y).val :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (match_index_iff (P := P) Y ⟨x, index_mem_of_mem_block Y h⟩).mp (Finset.mem_filter.mp h).2⟩

variable (P) in
private theorem preimage_mem_block (Y : neighbourhood A S) {x : g'.X}
    (h : x ∈ g'.block (m.equiv Y).val) :
    (P.fine.symm ⟨x, index_mem_of_mem_block (m.equiv Y) h⟩).val ∈ g.block Y.val :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (match_index_iff (P := P) Y _).mpr (by
      rw [Equiv.apply_symm_apply]
      exact (Finset.mem_filter.mp h).2)⟩

/-- The bijection of matched fine blocks. -/
noncomputable def matchBlock (Y : neighbourhood A S) :
    g.block Y.val ≃ g'.block (m.equiv Y).val :=
  ⟨fun x => ⟨_, image_mem_block P Y x.2⟩, fun x => ⟨_, preimage_mem_block P Y x.2⟩,
    fun x => Subtype.ext (show (P.fine.symm (P.fine ⟨x.val, index_mem_of_mem_block Y x.2⟩)).val =
      x.val by rw [Equiv.symm_apply_apply]),
    fun x => Subtype.ext (show (P.fine (P.fine.symm
        ⟨x.val, index_mem_of_mem_block (m.equiv Y) x.2⟩)).val = x.val by
      rw [Equiv.apply_symm_apply])⟩

theorem matchBlock_val (Y : neighbourhood A S) (x : g.block Y.val) :
    (matchBlock (P := P) Y x).val = (P.fine ⟨x.val, index_mem_of_mem_block Y x.2⟩).val := (rfl)

/-- The coordinates in matched blocks agree up to the sign. -/
private theorem match_bump (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets) {φ : ℝ → ℝ}
    (hφ : IsBump φ) (x : {x : g.X // g.index x ∈ neighbourhood A S}) :
    φ (g.coord (g.index x.val).1.val x.val.1.val) *
        φ (g.coord (g.index x.val).2.val x.val.2.val) =
      φ (g'.coord (g'.index (P.fine x).val).1.val (P.fine x).val.1.val) *
        φ (g'.coord (g'.index (P.fine x).val).2.val (P.fine x).val.2.val) := by
  have key (s : ℤ) (y z y' z' : ℕ) (hw : g.width y = g'.width y')
      (hz : axisStart g.L g.remainder y ≤ z) (hz' : axisStart g'.L g'.remainder y' ≤ z')
      (ho : z - axisStart g.L g.remainder y < g.width y)
      (h : if s = 1 then z - axisStart g.L g.remainder y = z' - axisStart g'.L g'.remainder y'
        else (z - axisStart g.L g.remainder y) + (z' - axisStart g'.L g'.remainder y') + 1 =
          g.width y) :
      φ (g.coord y z) = φ (g'.coord y' z') := by
    have hwpos : (0 : ℝ) < g.width y := by
      exact_mod_cast (show 0 < g.width y by omega)
    unfold Grid.coord
    rw [← hw]
    split at h
    · have h' : (z : ℝ) - axisStart g.L g.remainder y =
          (z' : ℝ) - axisStart g'.L g'.remainder y' := by
        have := congrArg (fun k : ℕ => (k : ℝ)) h
        simpa only [Nat.cast_sub hz, Nat.cast_sub hz'] using this
      rw [h']
    · have h' : ((z : ℝ) - axisStart g.L g.remainder y) +
          ((z' : ℝ) - axisStart g'.L g'.remainder y') + 1 = g.width y := by
        have := congrArg (fun k : ℕ => (k : ℝ)) h
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_sub hz, Nat.cast_sub hz'] using this
      rw [← hφ.even]
      congr 1
      rw [eq_sub_of_add_eq (eq_sub_of_add_eq h')]
      ring
  have h0 := hP x 0
  have h1 := hP x 1
  simp only [ite_true, one_ne_zero, ite_false] at h0 h1
  have p0 := CompactMinimumComparison.partition_index g hg x.val 0
  have p1 := CompactMinimumComparison.partition_index g hg x.val 1
  have q0 := CompactMinimumComparison.partition_index g' hg' (P.fine x).val 0
  have q1 := CompactMinimumComparison.partition_index g' hg' (P.fine x).val 1
  simp only [ite_true, one_ne_zero, ite_false, axisStart_succ] at p0 p1 q0 q1
  refine congrArg₂ (· * ·) (key (m.sign 0) _ _ _ _ h0.1 p0.1 q0.1 (by omega) h0.2)
    (key (m.sign 1) _ _ _ _ h1.1 p1.1 q1.1 (by omega) h1.2)

private theorem match_raw (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets) {φ : ℝ → ℝ}
    (hφ : IsBump φ) (Y : neighbourhood A S)
    (x : {x : g.X // g.index x ∈ neighbourhood A S}) :
    g.raw φ Y.val x.val = g'.raw φ (m.equiv Y).val (P.fine x).val := by
  have h := match_index_iff (P := P) Y x
  unfold Grid.raw
  by_cases hx : g.index x.val = Y.val
  · rw [ite_eq_left hx, ite_eq_left (h.mp hx)]
    have hb := match_bump hg hg' hP hφ x
    rwa [hx, h.mp hx] at hb
  · rw [ite_eq_right hx, ite_eq_right (mt h.mpr hx)]

/-- A sum supported on a matched block is moved by the fine lift. -/
private theorem match_sum {E : Type*} [AddCommMonoid E] (Y : neighbourhood A S) (F : g.X → E)
    (F' : g'.X → E) (hF : ∀ x, F x ≠ 0 → g.index x = Y.val)
    (hF' : ∀ x, F' x ≠ 0 → g'.index x = (m.equiv Y).val)
    (h : ∀ x : {x : g.X // g.index x ∈ neighbourhood A S}, g.index x.val = Y.val →
      F x.val = F' (P.fine x).val) :
    ∑ x, F x = ∑ x, F' x := by
  classical
  have restrict {X : Type} [Fintype X] (F : X → E) (p : X → Prop) [DecidablePred p]
      (hp : ∀ x, F x ≠ 0 → p x) : ∑ x, F x = ∑ x : {x // p x}, F x.val := by
    rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) F,
      Finset.sum_filter_of_ne fun x _ hx => hp x hx]
  rw [restrict F (fun x => g.index x ∈ neighbourhood A S) (fun x hx => (hF x hx).symm ▸ Y.2),
    restrict F' (fun x => g'.index x ∈ neighbourhood A' S)
      (fun x hx => (hF' x hx).symm ▸ (m.equiv Y).2)]
  refine Fintype.sum_equiv P.fine _ _ fun x => ?_
  by_cases hx : g.index x.val = Y.val
  · exact h x hx
  · have h0 : F x.val = 0 := by_contra fun hn => hx (hF _ hn)
    have h0' : F' (P.fine x).val = 0 :=
      by_contra fun hn => hx ((match_index_iff Y x).mpr (hF' _ hn))
    rw [h0, h0']

private theorem raw_support (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (x : g.X) (h : g.raw φ Y x ≠ 0) :
    g.index x = Y := by
  by_contra hn
  exact h (by simp [Grid.raw, hn])

private theorem Q_support (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (x : g.X) (h : g.Q φ Y x ≠ 0) :
    g.index x = Y := by
  by_contra hn
  exact h (by simp [Grid.Q, Grid.raw, hn])

/-- The block weights of matched blocks agree. -/
theorem match_Q (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets) {φ : ℝ → ℝ} (hφ : IsBump φ)
    (Y : neighbourhood A S) (x : {x : g.X // g.index x ∈ neighbourhood A S}) :
    g.Q φ Y.val x.val = g'.Q φ (m.equiv Y).val (P.fine x).val := by
  have hsum : ∑ z, g.raw φ Y.val z = ∑ z, g'.raw φ (m.equiv Y).val z :=
    match_sum (P := P) Y _ _ (raw_support g φ _) (raw_support g' φ _)
      fun z _ => match_raw hg hg' hP hφ Y z
  unfold Grid.Q
  rw [match_raw hg hg' hP hφ Y x, hsum]

/-- Weighted block sums of corresponding functions agree on matched blocks. -/
theorem match_sum_Q {E : Type*} [AddCommGroup E] [Module ℝ E] (hg : g.Legal) (hg' : g'.Legal)
    (hP : P.GridOffsets) {φ : ℝ → ℝ} (hφ : IsBump φ) (Y : neighbourhood A S) (f : g.X → E)
    (f' : g'.X → E)
    (h : ∀ x : {x : g.X // g.index x ∈ neighbourhood A S}, g.index x.val = Y.val →
      f x.val = f' (P.fine x).val) :
    ∑ x, g.Q φ Y.val x • f x = ∑ x, g'.Q φ (m.equiv Y).val x • f' x :=
  match_sum (P := P) Y _ _
    (fun x hx => Q_support g φ _ x fun h0 => hx (by rw [h0, zero_smul]))
    (fun x hx => Q_support g' φ _ x fun h0 => hx (by rw [h0, zero_smul]))
    fun x hx => by rw [match_Q hg hg' hP hφ Y x, h x hx]

/-- The block means of matched blocks agree. -/
theorem match_mean {n : ℕ} (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets) {φ : ℝ → ℝ}
    (hφ : IsBump φ) (Y : neighbourhood A S) (q : Config g.X n) (q' : Config g'.X n)
    (h : ∀ x : {x : g.X // g.index x ∈ neighbourhood A S}, g.index x.val = Y.val →
      q x.val = q' (P.fine x).val) :
    g.mean φ q Y.val = g'.mean φ q' (m.equiv Y).val :=
  match_sum_Q hg hg' hP hφ Y (fun x => (q x : Amb n)) (fun x => (q' x : Amb n))
    fun x hx => by rw [h x hx]

/-- The noise chords of matched blocks agree. -/
theorem match_noiseChord {n : ℕ} (hg : g.Legal) (hg' : g'.Legal) (hP : P.GridOffsets)
    {φ : ℝ → ℝ} (hφ : IsBump φ) (Y : neighbourhood A S) (q : Config g.X n) (q' : Config g'.X n)
    (V : Config g.Y n) (V' : Config g'.Y n)
    (h : ∀ x : {x : g.X // g.index x ∈ neighbourhood A S}, g.index x.val = Y.val →
      q x.val = q' (P.fine x).val)
    (hV : V Y.val = V' (m.equiv Y).val) :
    g.noiseChord φ q V Y.val = g'.noiseChord φ q' V' (m.equiv Y).val := by
  unfold Grid.noiseChord
  rw [match_mean hg hg' hP hφ Y q q' h, hV]

end Match

/-! ## Symmetries of a grid without remainder -/

section Symmetry

variable {g : Grid} {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X}

/-- The symmetry of the blocks is a generator of the symmetries of the torus. -/
theorem symmetry_torus (h : g.Symmetry σ f) : TorusSymmetry σ := by
  rcases h with ⟨a, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl ⟨a, h1⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

private theorem translate_eq (a : g.Y)
    (h2 : ∀ x, f x = x + ((g.L * a.1.val : ZMod g.fine), (g.L * a.2.val : ZMod g.fine)))
    (x : g.X) : f x = fineTranslate g a x := by
  rw [h2]
  simp [fineTranslate, Nat.cast_mul]

theorem symmetry_index (hg : g.Legal) (hr : g.remainder = 0) (h : g.Symmetry σ f) (x : g.X) :
    g.index (f x) = σ (g.index x) := by
  rcases h with ⟨a, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, translate_eq a h2, index_regular g hr, index_regular g hr]
    exact Prod.ext (block_translate g hg hr x.1 a.1).1 (block_translate g hg hr x.2 a.2).1
  · rw [h1, h2, index_regular g hr, index_regular g hr]
    exact Prod.ext (block_reflect g hg hr x.1).1 rfl
  · rw [h1, h2]
    rfl

theorem symmetry_Q (hg : g.Legal) (hr : g.remainder = 0) (h : g.Symmetry σ f) {φ : ℝ → ℝ}
    (hφ : IsBump φ) (Y : g.Y) (x : g.X) : g.Q φ (σ Y) (f x) = g.Q φ Y x := by
  rcases h with ⟨a, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, translate_eq a h2]
    exact congrFun (congrFun (regular_Q_translate g φ hg hr a) Y) x
  · rw [h1, h2]
    exact congrFun (congrFun (regular_Q_reflect g φ hφ hg hr) Y) x
  · rw [h1, h2]
    exact congrFun (congrFun (regular_Q_swap g φ) Y) x

/-- Weighted block sums are invariant under the symmetries. -/
theorem symmetry_sum_Q {E : Type*} [AddCommMonoid E] [Module ℝ E] (hg : g.Legal)
    (hr : g.remainder = 0) (h : g.Symmetry σ f) {φ : ℝ → ℝ} (hφ : IsBump φ) (Y : g.Y)
    (v : g.X → E) : ∑ x, g.Q φ (σ Y) x • v (f.symm x) = ∑ x, g.Q φ Y x • v x := by
  refine (Fintype.sum_equiv f _ _ fun x => ?_).symm
  rw [symmetry_Q hg hr h hφ, Equiv.symm_apply_apply]

theorem symmetry_mean {n : ℕ} (hg : g.Legal) (hr : g.remainder = 0) (h : g.Symmetry σ f)
    {φ : ℝ → ℝ} (hφ : IsBump φ) (q : Config g.X n) (Y : g.Y) :
    g.mean φ (q ∘ f.symm) (σ Y) = g.mean φ q Y :=
  symmetry_sum_Q hg hr h hφ Y fun x => (q x : Amb n)

theorem symmetry_noiseChord {n : ℕ} (hg : g.Legal) (hr : g.remainder = 0) (h : g.Symmetry σ f)
    {φ : ℝ → ℝ} (hφ : IsBump φ) (q : Config g.X n) (V : Config g.Y n) (Y : g.Y) :
    g.noiseChord φ (q ∘ f.symm) (V ∘ σ.symm) (σ Y) = g.noiseChord φ q V Y := by
  unfold Grid.noiseChord
  rw [symmetry_mean hg hr h hφ, Function.comp_apply, Equiv.symm_apply_apply]

/-- A fine symmetry moves offsets by a signed permutation of the two axes. -/
theorem symmetry_offs (h : g.Symmetry σ f) :
    ∃ t : ℤ × ℤ → ℤ × ℤ, (∀ v, t (t v) = v) ∧
      (∀ v, (t v).1.natAbs + (t v).2.natAbs = v.1.natAbs + v.2.natAbs) ∧
      (∀ v (r : ℕ), v.1.natAbs ≤ r → v.2.natAbs ≤ r → (t v).1.natAbs ≤ r ∧ (t v).2.natAbs ≤ r) ∧
      ∀ x v, f (x + offs g.fine v) = f x + offs g.fine (t v) := by
  rcases h with ⟨a, _, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
  · refine ⟨id, fun _ => rfl, fun _ => rfl, fun _ _ h1 h2 => ⟨h1, h2⟩, fun x v => ?_⟩
    rw [h2, h2, id, add_right_comm]
  · refine ⟨fun v => (-v.1, v.2), fun v => by simp, fun v => by simp,
      fun v r h1 h2 => ⟨by simpa using h1, h2⟩, fun x v => ?_⟩
    rw [h2, h2]
    apply Prod.ext
    · simp only [offs, Prod.fst_add, Int.cast_neg]
      ring
    · rfl
  · refine ⟨fun v => (v.2, v.1), fun _ => rfl, fun _ => Nat.add_comm _ _,
      fun v r h1 h2 => ⟨h2, h1⟩, fun x v => ?_⟩
    rw [h2, h2]
    rfl

theorem symmetry_siteDist (h : g.Symmetry σ f) (x y : g.X) :
    siteDist (f x) (f y) = siteDist x y := by
  rcases h with ⟨a, _, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
  · simp [siteDist, h2]
  · simp only [siteDist, h2]
    rw [show (g.L : ZMod g.fine) - 1 - x.1 - ((g.L : ZMod g.fine) - 1 - y.1) = -(x.1 - y.1) by
      ring, ZMod.natAbs_valMinAbs_neg]
  · simp only [siteDist, h2]
    exact Nat.add_comm _ _

theorem symmetry_mem_ball (h : g.Symmetry σ f) (x y : g.X) (r : ℕ) :
    f x ∈ ball (f y) r ↔ x ∈ ball y r := by
  obtain ⟨t, ht, _, hr, hf⟩ := symmetry_offs h
  simp only [mem_ball_iff_offs]
  constructor
  · rintro ⟨v, h1, h2, he⟩
    refine ⟨t v, (hr v r h1 h2).1, (hr v r h1 h2).2, f.injective ?_⟩
    rw [he, hf, ht]
  · rintro ⟨v, h1, h2, rfl⟩
    exact ⟨t v, (hr v r h1 h2).1, (hr v r h1 h2).2, hf y v⟩

end Symmetry

end SigmaModel.FineMatch
