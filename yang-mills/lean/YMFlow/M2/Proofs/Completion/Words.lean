module
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import YMFlow.Lib.LatticeSym.LatticeSym01

/-!
# Lattice paths and the loops of l.completion

A word is a list of steps `(e, b)`, a link `e` traversed forwards (`b = true`) or backwards. Its holonomy
`wordHol w U` is the ordered product of `U_e` or `U_e⁻¹`. The loop of a plaquette `p` (06:434) goes from
`0` to the lowest corner `x_p` changing the coordinates one after the other, around `p`, and back.
* `wordHol_loop_gauge`: under a gauge transformation `g` the holonomy of a loop is conjugated by `g(0)`;
* `wordSum_loop`: the signed sum of a field along the loop of `p` is `(curl A)(p)`;
* `length_loop`, `loop_coord`: the length of the loop and the positions of its links.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Completion

open YMFlow

/-- A step of a lattice path: a link and `true` if it is traversed forwards. -/
abbrev Step := Link ℤ × Bool

/-- The starting point of a step. -/
def stepSrc (s : Step) : Pt ℤ := if s.2 then s.1.1 else s.1.1 + unit s.1.2

/-- The end point of a step. -/
def stepTgt (s : Step) : Pt ℤ := if s.2 then s.1.1 + unit s.1.2 else s.1.1

/-- The word `w` is a path from `x` to `y`. -/
def ChainOK : List Step → Pt ℤ → Pt ℤ → Prop
  | [], x, y => x = y
  | s :: w, x, y => stepSrc s = x ∧ ChainOK w (stepTgt s) y

theorem chainOK_append : ∀ (w₁ w₂ : List Step) (x y z : Pt ℤ), ChainOK w₁ x y → ChainOK w₂ y z →
    ChainOK (w₁ ++ w₂) x z
  | [], _, x, y, _, h1, h2 => by
    simp only [ChainOK] at h1
    subst h1
    simpa using h2
  | _ :: w, w₂, _, y, z, h1, h2 => ⟨h1.1, chainOK_append w w₂ _ y z h1.2 h2⟩

/-- The value of a field on a step: `U_e` or `U_e⁻¹`. -/
def stepVal {G : Type} [Group G] (U : Link ℤ → G) (s : Step) : G := if s.2 then U s.1 else (U s.1)⁻¹

/-- The holonomy of a word. -/
def wordHol {G : Type} [Group G] (w : List Step) (U : Link ℤ → G) : G := (w.map (stepVal U)).prod

theorem wordHol_cons {G : Type} [Group G] (s : Step) (w : List Step) (U : Link ℤ → G) :
    wordHol (s :: w) U = stepVal U s * wordHol w U := by
  simp [wordHol]

theorem stepVal_gauge {N : ℕ} (g : Gauge ℤ N) (U : Field ℤ (SU N)) (s : Step) :
    stepVal (gaugeAct g U) s = g (stepSrc s) * stepVal U s * (g (stepTgt s))⁻¹ := by
  obtain ⟨e, b⟩ := s
  cases b <;> simp [stepVal, stepSrc, stepTgt, gaugeAct, Link.tgt, mul_assoc]

theorem wordHol_gauge {N : ℕ} (g : Gauge ℤ N) (U : Field ℤ (SU N)) :
    ∀ (w : List Step) (x y : Pt ℤ), ChainOK w x y →
      wordHol w (gaugeAct g U) = g x * wordHol w U * (g y)⁻¹
  | [], x, y, h => by
    simp only [ChainOK] at h
    subst h
    simp [wordHol]
  | s :: w, x, y, h => by
    rw [wordHol_cons, wordHol_cons, stepVal_gauge, h.1, wordHol_gauge g U w _ y h.2]
    simp [mul_assoc]

/-! ## Segments and the path from the origin -/

/-- `k` steps forwards in the direction `i` from `y`. -/
def segPos (i : Dir) : Pt ℤ → ℕ → List Step
  | _, 0 => []
  | y, k + 1 => ((y, i), true) :: segPos i (y + unit i) k

/-- `k` steps backwards in the direction `i` from `y`. -/
def segNeg (i : Dir) : Pt ℤ → ℕ → List Step
  | _, 0 => []
  | y, k + 1 => ((y - unit i, i), false) :: segNeg i (y - unit i) k

/-- `n` steps in the direction `i` from `y`, `n ∈ ℤ`. -/
def seg (i : Dir) (y : Pt ℤ) (n : ℤ) : List Step :=
  if 0 ≤ n then segPos i y n.toNat else segNeg i y n.natAbs

theorem chainOK_segPos (i : Dir) : ∀ (y : Pt ℤ) (k : ℕ),
    ChainOK (segPos i y k) y (y + (k : ℤ) • unit i)
  | y, 0 => by simp [segPos, ChainOK]
  | y, k + 1 => by
    refine ⟨rfl, ?_⟩
    have h := chainOK_segPos i (y + unit i) k
    have he : y + unit i + (k : ℤ) • unit i = y + ((k + 1 : ℕ) : ℤ) • unit i := by
      push_cast
      rw [add_smul, one_smul]
      abel
    simp only [stepTgt, if_true]
    rwa [he] at h

theorem chainOK_segNeg (i : Dir) : ∀ (y : Pt ℤ) (k : ℕ),
    ChainOK (segNeg i y k) y (y - (k : ℤ) • unit i)
  | y, 0 => by simp [segNeg, ChainOK]
  | y, k + 1 => by
    refine ⟨by simp [stepSrc], ?_⟩
    have h := chainOK_segNeg i (y - unit i) k
    have he : y - unit i - (k : ℤ) • unit i = y - ((k + 1 : ℕ) : ℤ) • unit i := by
      push_cast
      rw [add_smul, one_smul]
      abel
    simp only [stepTgt, Bool.false_eq_true, if_false]
    rwa [he] at h

theorem chainOK_seg (i : Dir) (y : Pt ℤ) (n : ℤ) : ChainOK (seg i y n) y (y + n • unit i) := by
  unfold seg
  split_ifs with h
  · have := chainOK_segPos i y n.toNat
    rwa [Int.toNat_of_nonneg h] at this
  · have := chainOK_segNeg i y n.natAbs
    have hn : ((n.natAbs : ℕ) : ℤ) = -n := by omega
    rwa [hn, neg_smul, sub_neg_eq_add] at this

/-- The corners of the path from `0` to `x`. -/
def corner1 (x : Pt ℤ) : Pt ℤ := x 0 • unit 0
def corner2 (x : Pt ℤ) : Pt ℤ := corner1 x + x 1 • unit 1
def corner3 (x : Pt ℤ) : Pt ℤ := corner2 x + x 2 • unit 2

/-- The path from `0` to `x` which changes the coordinates one after the other (06:434). -/
def pathTo (x : Pt ℤ) : List Step :=
  seg 0 0 (x 0) ++ seg 1 (corner1 x) (x 1) ++ seg 2 (corner2 x) (x 2) ++ seg 3 (corner3 x) (x 3)

theorem corner_last (x : Pt ℤ) : corner3 x + x 3 • unit 3 = x := by
  funext k
  fin_cases k <;> simp [corner3, corner2, corner1, unit]

theorem chainOK_pathTo (x : Pt ℤ) : ChainOK (pathTo x) 0 x := by
  unfold pathTo
  refine chainOK_append _ _ _ (corner3 x) _ ?_ (by
    have := chainOK_seg 3 (corner3 x) (x 3); rwa [corner_last] at this)
  refine chainOK_append _ _ _ (corner2 x) _ ?_ (chainOK_seg 2 (corner2 x) (x 2))
  refine chainOK_append _ _ _ (corner1 x) _ ?_ (chainOK_seg 1 (corner1 x) (x 1))
  have := chainOK_seg 0 0 (x 0)
  rwa [zero_add] at this

/-! ## Plaquettes, inverse words, loops -/

/-- The word of the boundary of a plaquette, in the order of the holonomy. -/
def plaqWord (p : Plaq ℤ) : List Step :=
  [((p.1, p.2.1.1), true), ((p.1 + unit p.2.1.1, p.2.1.2), true),
    ((p.1 + unit p.2.1.2, p.2.1.1), false), ((p.1, p.2.1.2), false)]

theorem chainOK_plaqWord (p : Plaq ℤ) : ChainOK (plaqWord p) p.1 p.1 := by
  simp only [plaqWord, ChainOK, stepSrc, stepTgt, if_true, Bool.false_eq_true, if_false]
  refine ⟨trivial, trivial, add_right_comm _ _ _, trivial, trivial⟩

/-- The inverse word: reversed, each step flipped. -/
def invWord (w : List Step) : List Step := (w.map fun s => (s.1, !s.2)).reverse

theorem invWord_cons (s : Step) (w : List Step) : invWord (s :: w) = invWord w ++ [(s.1, !s.2)] := by
  simp [invWord]

theorem chainOK_invWord : ∀ (w : List Step) (x y : Pt ℤ), ChainOK w x y → ChainOK (invWord w) y x
  | [], x, y, h => by
    simp only [ChainOK] at h
    subst h
    exact rfl
  | s :: w, x, y, h => by
    rw [invWord_cons]
    refine chainOK_append _ _ _ (stepTgt s) _ (chainOK_invWord w _ y h.2) ?_
    obtain ⟨e, b⟩ := s
    have h1 := h.1
    simp only [ChainOK]
    cases b <;> simp_all [stepSrc, stepTgt]

/-- The loop of the plaquette `p`: from `0` to its corner, around `p`, and back (06:434). -/
def loop (p : Plaq ℤ) : List Step := pathTo p.1 ++ plaqWord p ++ invWord (pathTo p.1)

theorem chainOK_loop (p : Plaq ℤ) : ChainOK (loop p) 0 0 :=
  chainOK_append _ _ _ p.1 _ (chainOK_append _ _ _ p.1 _ (chainOK_pathTo p.1) (chainOK_plaqWord p))
    (chainOK_invWord _ _ _ (chainOK_pathTo p.1))

theorem wordHol_loop_gauge {N : ℕ} (g : Gauge ℤ N) (U : Field ℤ (SU N)) (p : Plaq ℤ) :
    wordHol (loop p) (gaugeAct g U) = g 0 * wordHol (loop p) U * (g 0)⁻¹ :=
  wordHol_gauge g U (loop p) 0 0 (chainOK_loop p)

/-! ## Signed sums -/

/-- The value of an additive field on a step: `A_e` or `-A_e`. -/
def stepSum {M : Type} [AddCommGroup M] (A : Link ℤ → M) (s : Step) : M :=
  if s.2 then A s.1 else -A s.1

/-- The signed sum of a field along a word. -/
def wordSum {M : Type} [AddCommGroup M] (w : List Step) (A : Link ℤ → M) : M :=
  (w.map (stepSum A)).sum

theorem wordSum_append {M : Type} [AddCommGroup M] (w₁ w₂ : List Step) (A : Link ℤ → M) :
    wordSum (w₁ ++ w₂) A = wordSum w₁ A + wordSum w₂ A := by
  simp [wordSum]

theorem wordSum_invWord {M : Type} [AddCommGroup M] (w : List Step) (A : Link ℤ → M) :
    wordSum (invWord w) A = -wordSum w A := by
  induction w with
  | nil => simp [wordSum, invWord]
  | cons s w ih =>
    rw [invWord_cons, wordSum_append, ih]
    have : wordSum [(s.1, !s.2)] A = -stepSum A s := by
      obtain ⟨e, b⟩ := s
      cases b <;> simp [wordSum, stepSum]
    rw [this]
    simp only [wordSum, List.map_cons, List.sum_cons]
    abel

theorem wordSum_loop {M : Type} [AddCommGroup M] (A : Link ℤ → M) (p : Plaq ℤ) :
    wordSum (loop p) A = curl A p := by
  rw [loop, wordSum_append, wordSum_append, wordSum_invWord]
  simp only [wordSum, plaqWord, stepSum, curl, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, if_true, Bool.false_eq_true, if_false]
  abel

/-! ## The links of a word -/

/-- The links of a word. -/
def wordLinks (w : List Step) : Finset (Link ℤ) := (w.map Prod.fst).toFinset

theorem mem_wordLinks {w : List Step} {s : Step} (hs : s ∈ w) : s.1 ∈ wordLinks w := by
  simp only [wordLinks, List.mem_toFinset, List.mem_map]
  exact ⟨s, hs, rfl⟩

theorem wordHol_congr {G : Type} [Group G] (w : List Step) {U V : Link ℤ → G}
    (h : ∀ e ∈ wordLinks w, U e = V e) : wordHol w U = wordHol w V := by
  unfold wordHol
  congr 1
  refine List.map_congr_left fun s hs => ?_
  simp only [stepVal, h s.1 (mem_wordLinks hs)]

/-! ## Lengths and positions -/

theorem length_segPos (i : Dir) : ∀ (y : Pt ℤ) (k : ℕ), (segPos i y k).length = k
  | _, 0 => rfl
  | y, k + 1 => by simp [segPos, length_segPos i (y + unit i) k]

theorem length_segNeg (i : Dir) : ∀ (y : Pt ℤ) (k : ℕ), (segNeg i y k).length = k
  | _, 0 => rfl
  | y, k + 1 => by simp [segNeg, length_segNeg i (y - unit i) k]

theorem length_seg (i : Dir) (y : Pt ℤ) (n : ℤ) : (seg i y n).length = n.natAbs := by
  unfold seg
  split_ifs with h
  · rw [length_segPos]; omega
  · rw [length_segNeg]

theorem length_pathTo_le (x : Pt ℤ) : (pathTo x).length ≤ 4 * pdist x 0 := by
  simp only [pathTo, List.length_append, length_seg]
  have h := fun k => Lib.LatticeSym.natAbs_le_pdist x 0 k
  simp only [Pi.zero_apply, sub_zero] at h
  have := h 0; have := h 1; have := h 2; have := h 3
  omega

theorem length_loop_le (p : Plaq ℤ) : (loop p).length ≤ 8 * pdist p.1 0 + 4 := by
  have h := length_pathTo_le p.1
  simp only [loop, invWord, List.length_append, List.length_reverse, List.length_map]
  simp only [plaqWord, List.length_cons, List.length_nil]
  omega

theorem mem_segPos (i : Dir) : ∀ (y : Pt ℤ) (k : ℕ), ∀ s ∈ segPos i y k,
    ∃ t : ℤ, 0 ≤ t ∧ t < k ∧ s.1.1 = y + t • unit i
  | _, 0, s, hs => by simp [segPos] at hs
  | y, k + 1, s, hs => by
    rcases List.mem_cons.1 hs with h | h
    · exact ⟨0, le_rfl, by omega, by simp [h]⟩
    · obtain ⟨t, h1, h2, h3⟩ := mem_segPos i (y + unit i) k s h
      refine ⟨t + 1, by omega, by omega, ?_⟩
      rw [h3, add_smul, one_smul]
      abel

theorem mem_segNeg (i : Dir) : ∀ (y : Pt ℤ) (k : ℕ), ∀ s ∈ segNeg i y k,
    ∃ t : ℤ, 0 ≤ t ∧ t < k ∧ s.1.1 = y - (t + 1) • unit i
  | _, 0, s, hs => by simp [segNeg] at hs
  | y, k + 1, s, hs => by
    rcases List.mem_cons.1 hs with h | h
    · exact ⟨0, le_rfl, by omega, by simp [h]⟩
    · obtain ⟨t, h1, h2, h3⟩ := mem_segNeg i (y - unit i) k s h
      refine ⟨t + 1, by omega, by omega, ?_⟩
      rw [h3]
      simp only [add_smul, one_smul]
      abel

/-- A link of `seg i y n` has the base point `y + m e_i` with `m` between `0` and `n`. -/
theorem mem_seg (i : Dir) (y : Pt ℤ) (n : ℤ) (s : Step) (hs : s ∈ seg i y n) :
    ∃ m : ℤ, m.natAbs ≤ n.natAbs ∧ s.1.1 = y + m • unit i := by
  unfold seg at hs
  split_ifs at hs with h
  · obtain ⟨t, h1, h2, h3⟩ := mem_segPos i y n.toNat s hs
    exact ⟨t, by omega, h3⟩
  · obtain ⟨t, h1, h2, h3⟩ := mem_segNeg i y n.natAbs s hs
    refine ⟨-(t + 1), by omega, ?_⟩
    rw [h3, neg_smul, sub_eq_add_neg]

theorem pathTo_coord (x : Pt ℤ) (s : Step) (hs : s ∈ pathTo x) (c : Dir) :
    (s.1.1 c).natAbs ≤ (x c).natAbs := by
  simp only [pathTo, List.mem_append] at hs
  rcases hs with ((hs | hs) | hs) | hs
  · obtain ⟨m, hm, h⟩ := mem_seg _ _ _ s hs
    rw [h]
    fin_cases c <;> simp [unit]
    omega
  · obtain ⟨m, hm, h⟩ := mem_seg _ _ _ s hs
    rw [h]
    fin_cases c <;> simp [corner1, unit]
    omega
  · obtain ⟨m, hm, h⟩ := mem_seg _ _ _ s hs
    rw [h]
    fin_cases c <;> simp [corner2, corner1, unit]
    omega
  · obtain ⟨m, hm, h⟩ := mem_seg _ _ _ s hs
    rw [h]
    fin_cases c <;> simp [corner3, corner2, corner1, unit]
    omega

theorem mem_invWord {w : List Step} {s : Step} (hs : s ∈ invWord w) : ∃ s' ∈ w, s.1 = s'.1 := by
  simp only [invWord, List.mem_reverse, List.mem_map] at hs
  obtain ⟨s', h1, h2⟩ := hs
  exact ⟨s', h1, by rw [← h2]⟩

/-- Every link of the loop of `p` has its base point within distance `|x_p| + 1` of the origin,
coordinatewise. -/
theorem loop_coord (p : Plaq ℤ) (s : Step) (hs : s ∈ loop p) (c : Dir) :
    (s.1.1 c).natAbs ≤ (p.1 c).natAbs + 1 := by
  simp only [loop, List.mem_append] at hs
  rcases hs with (hs | hs) | hs
  · have := pathTo_coord p.1 s hs c; omega
  · simp only [plaqWord, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with h | h | h | h <;> subst h <;> simp only [Pi.add_apply] <;>
      first | omega | (simp only [unit, Pi.single_apply]; split_ifs <;> omega)
  · obtain ⟨s', hs', he⟩ := mem_invWord hs
    have := pathTo_coord p.1 s' hs' c
    rw [he]
    omega

theorem loop_pdist (p : Plaq ℤ) (e : Link ℤ) (he : e ∈ wordLinks (loop p)) :
    pdist e.1 0 ≤ pdist p.1 0 + 1 := by
  simp only [wordLinks, List.mem_toFinset, List.mem_map] at he
  obtain ⟨s, hs, rfl⟩ := he
  refine (Lib.LatticeSym.pdist_le_iff _ _ _).2 fun c => ?_
  have h1 := loop_coord p s hs c
  have h2 := Lib.LatticeSym.natAbs_le_pdist p.1 0 c
  simp only [Pi.zero_apply, sub_zero] at h2 ⊢
  omega

end YMFlow.M2.Proofs.Completion
