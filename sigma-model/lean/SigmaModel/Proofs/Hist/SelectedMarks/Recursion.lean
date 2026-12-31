module

public import SigmaModel.Defs.Hist.Prefix
public import SigmaModel.Proofs.Hist.SelectedMarks.General
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureSigma
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# The sequential recursion for u.hist.prefixmeasure (P2:L1947, `HistorySelectedMarks.Stmt`)

A word is read one attempt at a time. The attempt indices named in the request must be
failures; their marks are kept and integrated against the reference law, at a cost `C` for
the failure density. All other transitions have total mass at most one.

`tail` is the integrand along a list of attempts, `tree` is the integral over the marks along a
list of labels and success/failure flags, and `sum_tree_le` bounds the sum of `tree` over all
flag sequences of bounded length.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistorySelectedMarks

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ}
  (d : StepData X Y (Site R R) J n)

/-- One more attempt at the label `j`. -/
def bump (c : J → ℕ) (j : J) : J → ℕ := Function.update c j (c j + 1)

/-- The tagged mark recorded for an attempt. -/
def tg (a : Attempt d.rules) : TaggedMark d := ⟨a.1, a.2.elim (Sum.inl ()) Sum.inr⟩

/-- Record the mark of an attempt whose index is requested. -/
def upd {t : ℕ} (q : Request (J := J) t) (c : J → ℕ) (a : Attempt d.rules)
    (y : Fin t → TaggedMark d) : Fin t → TaggedMark d :=
  fun i => if q i = (a.1, c a.1 + 1) then tg d a else y i

/-- `j` is the pending label of least priority, ties broken by the label order. -/
def Least (pr : J → ℝ) (A : Finset J) (j : J) : Prop :=
  j ∈ A ∧ ∀ k ∈ A, pr j < pr k ∨ (pr j = pr k ∧ j ≤ k)

/-- The pending set after an attempt. -/
noncomputable def nxt (A : Finset J) (a : Attempt d.rules) : Finset J :=
  match a.2 with
  | none => A.erase a.1
  | some _ => A ∪ neighbours d.rules a.1

/-- The forward factor of one attempt with index `p`. -/
noncomputable def fac (F : Finset (J × ℕ)) (x : State X Y n) (p : J × ℕ) (a : Attempt d.rules) :
    ℝ≥0∞ :=
  if p ∈ F then (if a.2.isNone then 1 else 0)
  else ENNReal.ofReal (match a.2 with
    | none => (d.rules a.1).pass x
    | some mark => (d.rules a.1).fail (x, mark))

/-- Every requested index has been passed. -/
def Done {t : ℕ} (q : Request (J := J) t) (c : J → ℕ) : Prop := ∀ i, (q i).2 ≤ c (q i).1

/-- The index `p` is one of the requested ones. -/
def Asked {t : ℕ} (q : Request (J := J) t) (p : J × ℕ) : Prop := ∃ i, q i = p

/-- The requested positions which are still to come. -/
def rest {t : ℕ} (q : Request (J := J) t) (c : J → ℕ) : Finset (Fin t) :=
  Finset.univ.filter fun i => c (q i).1 < (q i).2

open Classical in
/-- The integrand along a list of attempts. -/
noncomputable def tail (F : Finset (J × ℕ)) {t : ℕ} (q : Request (J := J) t) (pr : J → ℝ)
    (S : (Fin t → TaggedMark d) → ℝ≥0∞) :
    State X Y n → Finset J → (J → ℕ) → (Fin t → TaggedMark d) → List (Attempt d.rules) → ℝ≥0∞
  | _, A, c, y, [] => if A = ∅ ∧ Done q c then S y else 0
  | x, A, c, y, a :: l =>
    if Least pr A a.1 ∧ (Asked q (a.1, c a.1 + 1) → a.2.isSome) then
      fac d F x (a.1, c a.1 + 1) a *
        tail F q pr S (attemptMap a x) (nxt d A a) (bump c a.1) (upd d q c a y) l
    else 0

open Classical in
/-- The integral over the marks along a list of labels and failure flags. -/
noncomputable def tree (F : Finset (J × ℕ)) {t : ℕ} (q : Request (J := J) t) (pr : J → ℝ)
    (S : (Fin t → TaggedMark d) → ℝ≥0∞) :
    State X Y n → Finset J → (J → ℕ) → (Fin t → TaggedMark d) → List (J × Bool) → ℝ≥0∞
  | _, A, c, y, [] => if A = ∅ ∧ Done q c then S y else 0
  | x, A, c, y, (j, true) :: l =>
    if Least pr A j then
      ∫⁻ m, fac d F x (j, c j + 1) ⟨j, some m⟩ *
        tree F q pr S ((d.rules j).map m x) (A ∪ neighbours d.rules j) (bump c j)
          (upd d q c ⟨j, some m⟩ y) l ∂(d.rules j).reference
    else 0
  | x, A, c, y, (j, false) :: l =>
    if Least pr A j ∧ ¬ Asked q (j, c j + 1) then
      fac d F x (j, c j + 1) ⟨j, none⟩ *
        tree F q pr S x (A.erase j) (bump c j) y l
    else 0

/-- The reference laws of the requested marks. -/
noncomputable def nu {t : ℕ} (q : Request (J := J) t) (i : Fin t) : Measure (TaggedMark d) :=
  (d.rules (q i).1).reference.map (fun mark => ⟨(q i).1, Sum.inr mark⟩)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
theorem measurable_tagged (j : J) :
    Measurable (fun z : Unit ⊕ (d.rules j).Mark => (⟨j, z⟩ : TaggedMark d)) :=
  MovesMixture.measurable_sigmaMk (α := fun k => Unit ⊕ (d.rules k).Mark) j

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
theorem measurable_tagFail (j : J) :
    Measurable (fun mark : (d.rules j).Mark => (⟨j, Sum.inr mark⟩ : TaggedMark d)) :=
  (measurable_tagged d j).comp measurable_inr

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
theorem isProbability_nu (hd : ∀ j, (d.rules j).Normalized) {t : ℕ} (q : Request (J := J) t)
    (i : Fin t) : IsProbabilityMeasure (nu d q i) := by
  have := (hd (q i).1).1
  refine ⟨?_⟩
  rw [nu, Measure.map_apply (measurable_tagFail d _) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
theorem lintegral_nu {t : ℕ} (q : Request (J := J) t) (i : Fin t) (j : J) (h : (q i).1 = j)
    (f : TaggedMark d → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂nu d q i = ∫⁻ m, f ⟨j, Sum.inr m⟩ ∂(d.rules j).reference := by
  subst h
  exact lintegral_map hf (measurable_tagFail d _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem upd_of_not_asked {t : ℕ} (q : Request (J := J) t) (c : J → ℕ) (a : Attempt d.rules)
    (y : Fin t → TaggedMark d) (h : ¬ Asked q (a.1, c a.1 + 1)) : upd d q c a y = y := by
  funext i
  exact ite_eq_right fun hi => h ⟨i, hi⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem upd_of_eq {t : ℕ} (q : Request (J := J) t) (hq : Function.Injective q) (c : J → ℕ)
    (a : Attempt d.rules) (y : Fin t → TaggedMark d) (i : Fin t) (h : q i = (a.1, c a.1 + 1)) :
    upd d q c a y = Function.update y i (tg d a) := by
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Function.update_self]
    exact ite_eq_left h
  · rw [Function.update_of_ne hk]
    exact ite_eq_right fun hk' => hk (hq (hk'.trans h.symm))

omit [Fintype J] in
theorem rest_bump_of_not_asked {t : ℕ} (q : Request (J := J) t) (c : J → ℕ) (j : J)
    (h : ¬ Asked q (j, c j + 1)) : rest q (bump c j) = rest q c := by
  refine Finset.filter_congr fun i _ => ?_
  by_cases hj : (q i).1 = j
  · have h2 : (q i).2 ≠ c j + 1 := fun h2 => h ⟨i, Prod.ext hj h2⟩
    rw [hj, bump, Function.update_self]
    omega
  · rw [bump, Function.update_of_ne hj]

omit [Fintype J] in
theorem rest_bump_of_eq {t : ℕ} (q : Request (J := J) t) (hq : Function.Injective q) (c : J → ℕ)
    (j : J) (i : Fin t) (h : q i = (j, c j + 1)) :
    rest q (bump c j) = (rest q c).erase i := by
  have h1 : (q i).1 = j := by rw [h]
  have h2 : (q i).2 = c j + 1 := by rw [h]
  ext k
  simp only [rest, Finset.mem_erase, Finset.mem_filter_univ]
  by_cases hk : k = i
  · subst hk
    rw [h1, h2, bump, Function.update_self]
    simp
  · by_cases hj : (q k).1 = j
    · have h3 : (q k).2 ≠ c j + 1 := fun h3 => hk <| hq <| by
        rw [h]
        exact Prod.ext hj h3
      rw [hj, bump, Function.update_self]
      simp only [ne_eq, hk, not_false_eq_true, true_and]
      omega
    · rw [bump, Function.update_of_ne hj]
      simp [hk]

omit [Fintype J] [LinearOrder J] in
theorem mem_rest_of_eq {t : ℕ} (q : Request (J := J) t) (c : J → ℕ) (j : J) (i : Fin t)
    (h : q i = (j, c j + 1)) : i ∈ rest q c := by
  simp [rest, h]

omit [Fintype J] [LinearOrder J] in
theorem rest_of_done {t : ℕ} (q : Request (J := J) t) (c : J → ℕ) (h : Done q c) :
    rest q c = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun i _ => not_lt.mpr (h i)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
/-- A success and the failures of one attempt have total mass at most one. -/
theorem fac_mass (hd : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ)) (x : State X Y n)
    (p : J × ℕ) (j : J) :
    fac d F x p ⟨j, none⟩ + ∫⁻ m, fac d F x p ⟨j, some m⟩ ∂(d.rules j).reference ≤ 1 := by
  by_cases hp : p ∈ F
  · simp [fac, hp]
  obtain ⟨-, -, -, -, -, -, -, hpass, hfail, hint⟩ := hd j
  have h1 := (hint x).1
  have h2 := (hint x).2
  have h3 : ∫⁻ m, ENNReal.ofReal ((d.rules j).fail (x, m)) ∂(d.rules j).reference =
      ENNReal.ofReal (∫ m, (d.rules j).fail (x, m) ∂(d.rules j).reference) :=
    (ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun m => hfail _)).symm
  have h4 : 0 ≤ ∫ m, (d.rules j).fail (x, m) ∂(d.rules j).reference :=
    integral_nonneg fun m => hfail _
  simp only [fac, ite_eq_right hp]
  rw [h3, ← ENNReal.ofReal_add (hpass x).1 h4, h2, ENNReal.ofReal_one]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem measurable_fac_mark (hd : ∀ j, (d.rules j).Normalized) (F : Finset (J × ℕ))
    (x : State X Y n) (p : J × ℕ) (j : J) :
    Measurable fun m => fac d F x p ⟨j, some m⟩ := by
  unfold fac
  split
  · exact measurable_const
  obtain ⟨-, -, -, hfail, -⟩ := hd j
  exact ENNReal.measurable_ofReal.comp (hfail.comp measurable_prodMk_left)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
theorem fac_le (C : ℝ) (hfail : ∀ j r mark, (d.rules j).fail (r, mark) ≤ C)
    (F : Finset (J × ℕ)) (x : State X Y n) (p : J × ℕ) (j : J) (m : (d.rules j).Mark) :
    fac d F x p ⟨j, some m⟩ ≤ ENNReal.ofReal C := by
  unfold fac
  split
  · simp
  exact ENNReal.ofReal_le_ofReal (hfail j x m)

omit [Fintype J] in
theorem Least.unique {pr : J → ℝ} {A : Finset J} {j k : J} (hj : Least pr A j)
    (hk : Least pr A k) : j = k := by
  rcases hj.2 k hk.1 with h | ⟨h, h'⟩
  · rcases hk.2 j hj.1 with g | ⟨g, -⟩
    · exact absurd (h.trans g) (lt_irrefl _)
    · exact absurd (g ▸ h) (lt_irrefl _)
  · rcases hk.2 j hj.1 with g | ⟨-, g'⟩
    · exact absurd (h ▸ g) (lt_irrefl _)
    · exact le_antisymm h' g'

section Bound

variable (C : ℝ) (F : Finset (J × ℕ)) {t : ℕ} (q : Request (J := J) t) (pr : J → ℝ)
  (S : (Fin t → TaggedMark d) → ℝ≥0∞)

/-- The claimed bound at a state of the recursion. -/
noncomputable def bound (c : J → ℕ) (y : Fin t → TaggedMark d) : ℝ≥0∞ :=
  ENNReal.ofReal C ^ (rest q c).card * (∫⋯∫⁻_(rest q c), S ∂(nu d q)) y

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem tree_nil_le (x : State X Y n) (A : Finset J) (c : J → ℕ) (y : Fin t → TaggedMark d) :
    tree d F q pr S x A c y [] ≤ bound d C q S c y := by
  rw [tree]
  split
  · rename_i h
    simp [bound, rest_of_done q c h.2]
  · exact zero_le

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] in
open Classical in
/-- The sum over the two outcomes of the attempt at the least pending label. -/
theorem step_le (hd : ∀ j, (d.rules j).Normalized)
    (hfail : ∀ j r mark, (d.rules j).fail (r, mark) ≤ C) (hq : Function.Injective q)
    (hS : Measurable S) (x : State X Y n) (c : J → ℕ) (y : Fin t → TaggedMark d) (j : J)
    (Gt : (d.rules j).Mark → ℝ≥0∞) (Gf : ℝ≥0∞)
    (ht : ∀ m, Gt m ≤ bound d C q S (bump c j) (upd d q c ⟨j, some m⟩ y))
    (hf : Gf ≤ bound d C q S (bump c j) y) :
    ∫⁻ m, fac d F x (j, c j + 1) ⟨j, some m⟩ * Gt m ∂(d.rules j).reference +
      (if Asked q (j, c j + 1) then 0 else fac d F x (j, c j + 1) ⟨j, none⟩ * Gf) ≤
    bound d C q S c y := by
  have := fun i => isProbability_nu d hd q i
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    have hrest := rest_bump_of_eq q hq c j i hi
    have himem := mem_rest_of_eq q c j i hi
    set M := ∫⋯∫⁻_((rest q c).erase i), S ∂(nu d q) with hM
    have hMm : Measurable M := hS.lmarginal _
    set K := ENNReal.ofReal C ^ ((rest q c).erase i).card with hK
    have hKC : ENNReal.ofReal C * K = ENNReal.ofReal C ^ (rest q c).card := by
      rw [hK, ← pow_succ', Finset.card_erase_add_one himem]
    have hgm : Measurable fun z => M (Function.update y i z) :=
      hMm.comp (measurable_update y)
    have h1 : ∀ m, fac d F x (j, c j + 1) ⟨j, some m⟩ * Gt m ≤
        (ENNReal.ofReal C * K) * M (Function.update y i ⟨j, Sum.inr m⟩) := by
      intro m
      rw [mul_assoc]
      refine mul_le_mul' (fac_le d C hfail F x _ j m) ((ht m).trans_eq ?_)
      rw [bound, hrest, upd_of_eq d q hq c ⟨j, some m⟩ y i hi]
      rfl
    rw [add_zero]
    refine (lintegral_mono h1).trans_eq ?_
    rw [lintegral_const_mul' _ _ (by simp [hK, ENNReal.mul_eq_top]),
      ← lintegral_nu d q i j (by rw [hi]) _ hgm, hKC, bound,
      lmarginal_erase S hS himem y]
  · rename_i h
    have hrest := rest_bump_of_not_asked q c j h
    have hB : bound d C q S (bump c j) y = bound d C q S c y := by
      rw [bound, bound, hrest]
    have h1 : ∀ m, fac d F x (j, c j + 1) ⟨j, some m⟩ * Gt m ≤
        fac d F x (j, c j + 1) ⟨j, some m⟩ * bound d C q S c y := by
      intro m
      refine mul_le_mul' le_rfl ((ht m).trans_eq ?_)
      rw [upd_of_not_asked d q c ⟨j, some m⟩ y h, hB]
    refine (add_le_add (lintegral_mono h1) (mul_le_mul' le_rfl (hf.trans_eq hB))).trans ?_
    rw [lintegral_mul_const _ (measurable_fac_mark d hd F x _ j), ← add_mul, add_comm]
    exact mul_le_of_le_one_left zero_le (fac_mass d hd F x _ j)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- The sum of `tree` over all flag sequences of length less than `N`. -/
theorem sum_tree_le (hd : ∀ j, (d.rules j).Normalized)
    (hfail : ∀ j r mark, (d.rules j).fail (r, mark) ≤ C) (hq : Function.Injective q)
    (hS : Measurable S) (N : ℕ) (x : State X Y n) (A : Finset J) (c : J → ℕ)
    (y : Fin t → TaggedMark d) :
    ∑ m ∈ Finset.range N, ∑ s : Fin m → J × Bool, tree d F q pr S x A c y (List.ofFn s) ≤
      bound d C q S c y := by
  classical
  induction N generalizing x A c y with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ']
    have h0 : ∑ s : Fin 0 → J × Bool, tree d F q pr S x A c y (List.ofFn s) =
        tree d F q pr S x A c y [] := by simp
    rw [h0]
    simp only [sum_ofFn_succ (α := J × Bool)]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    by_cases hA : ∃ j, Least pr A j
    swap
    · have hz : ∀ (j : J) (b : Bool) (l : List (J × Bool)),
          tree d F q pr S x A c y ((j, b) :: l) = 0 := by
        intro j b l
        cases b
        · rw [tree, ite_eq_right fun h => hA ⟨j, h.1⟩]
        · rw [tree, ite_eq_right fun h => hA ⟨j, h⟩]
      simp only [hz, Finset.sum_const_zero, add_zero, zero_add]
      exact tree_nil_le d C F q pr S x A c y
    obtain ⟨j, hj⟩ := hA
    have hz : ∀ (k : J), k ≠ j → ∀ (b : Bool) (l : List (J × Bool)),
        tree d F q pr S x A c y ((k, b) :: l) = 0 := by
      intro k hk b l
      cases b
      · rw [tree, ite_eq_right fun h => hk (h.1.unique hj)]
      · rw [tree, ite_eq_right fun h => hk (h.unique hj)]
    have hnil : tree d F q pr S x A c y [] = 0 := by
      rw [tree, ite_eq_right]
      rintro ⟨h, -⟩
      have hm := hj.1
      rw [h] at hm
      exact Finset.notMem_empty _ hm
    rw [hnil, add_zero, Finset.sum_eq_single j
      (fun k _ hk => by simp only [hz k hk, Finset.sum_const_zero, add_zero])
      (fun h => absurd (Finset.mem_univ j) h)]
    -- failures
    have ht : ∑ m ∈ Finset.range N, ∑ s : Fin m → J × Bool,
          tree d F q pr S x A c y ((j, true) :: List.ofFn s) ≤
        ∫⁻ mk, fac d F x (j, c j + 1) ⟨j, some mk⟩ *
          (∑ m ∈ Finset.range N, ∑ s : Fin m → J × Bool,
            tree d F q pr S ((d.rules j).map mk x) (A ∪ neighbours d.rules j) (bump c j)
              (upd d q c ⟨j, some mk⟩ y) (List.ofFn s)) ∂(d.rules j).reference := by
      simp only [tree, ite_eq_left hj, Finset.mul_sum]
      refine le_trans ?_ (sum_lintegral_le _ _ _)
      exact Finset.sum_le_sum fun m _ => sum_lintegral_le _ _ _
    -- successes
    have hf : ∑ m ∈ Finset.range N, ∑ s : Fin m → J × Bool,
          tree d F q pr S x A c y ((j, false) :: List.ofFn s) =
        if Asked q (j, c j + 1) then 0 else fac d F x (j, c j + 1) ⟨j, none⟩ *
          (∑ m ∈ Finset.range N, ∑ s : Fin m → J × Bool,
            tree d F q pr S x (A.erase j) (bump c j) y (List.ofFn s)) := by
      split
      · rename_i h
        simp [tree, h]
      · rename_i h
        simp only [tree, ite_eq_left (And.intro hj h), Finset.mul_sum]
    rw [hf]
    refine (add_le_add ht le_rfl).trans ?_
    exact step_le d C F q S hd hfail hq hS x c y j _ _ (fun mk => ih _ _ _ _) (ih _ _ _ _)

end Bound

end SigmaModel.HistorySelectedMarks
