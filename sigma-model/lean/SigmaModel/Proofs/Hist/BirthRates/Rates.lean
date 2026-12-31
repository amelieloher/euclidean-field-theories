module

public import SigmaModel.Statements.Hist.Rates
public import SigmaModel.Proofs.Hist.BirthRates.Words
public import SigmaModel.Proofs.Hist.BirthRates.Measurable

/-!
# `HistoryBirthRates.Stmt` (u.hist.rates, P2:L2042–2053)

Each inverse failure raises the energy by at least `c₀` (L2042), which gives the decay of the
rate. Another addition `h` changes the energy increment of `g` by the mixed difference
`e.hist.mixed` (L2046–2049) when `S_g` and `S_h` are far apart, and the individual bounds
suffice otherwise (L2050). Both bounds use only the number `k` of failures: the local weight is
at most `C ^ (2 k)` and at most `C k` sites move, so no polylogarithmic count is needed.
-/

public section

open MeasureTheory

namespace SigmaModel.HistoryBirthRates

open Hist Compact

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath : ℝ} {P : ℕ}

/-! ### Distances -/

omit [NeZero R] in
private theorem siteDist_symm (x y : Site R R) : siteDist x y = siteDist y x := by
  unfold siteDist
  rw [← neg_sub y.1 x.1, ← neg_sub y.2 x.2, ZMod.natAbs_valMinAbs_neg,
    ZMod.natAbs_valMinAbs_neg]

omit [NeZero R] in
private theorem setDistance_le {A D : Finset (Site R R)} {x y : Site R R} (hx : x ∈ A)
    (hy : y ∈ D) : setDistance A D ≤ siteDist x y := by
  have h : (A ×ˢ D).Nonempty := ⟨(x, y), Finset.mk_mem_product hx hy⟩
  unfold setDistance
  rw [dite_eq_left h]
  exact Finset.inf'_le (fun xy => siteDist xy.1 xy.2) (Finset.mk_mem_product hx hy)

omit [DecidableEq X] [DecidableEq Y] in
private theorem setDistance_incompatible (hp : RuleProperties d C P c₀ cPath) {g h : d.Word}
    (hc : ¬g.compatible h) : setDistance g.sites h.sites = 0 := by
  obtain ⟨j, hj, hj'⟩ := Finset.not_disjoint_iff.mp hc
  obtain ⟨x, hx⟩ := (hp.moving j).1
  have hx' := (hp.locality j).1 hx
  have := setDistance_le (patch_subset_sites g hj hx') (patch_subset_sites h hj' hx')
  simpa [siteDist] using this

/-! ### Collections -/

omit [DecidableEq X] [DecidableEq Y] in
/-- The inverse maps of a list of words. -/
private theorem list_descent (hp : RuleProperties d C P c₀ cPath) (l : List d.Word)
    (hh : ∀ h ∈ l, h.IsHistory d.cap) (hc : l.Pairwise Word.compatible) (z : State X Y n)
    (hz : z ∈ d.chart) (ha : ∀ h ∈ l, 0 < d.localWeight h z) :
    l.foldl (fun w h => h.undo w) z ∈ d.chart ∧
      ∀ g : d.Word, g.IsHistory d.cap → (∀ h ∈ l, g.compatible h) →
        d.localWeight g (l.foldl (fun w h => h.undo w) z) = d.localWeight g z := by
  induction l generalizing z with
  | nil => exact ⟨hz, fun _ _ _ => rfl⟩
  | cons h l ih =>
    have hhh := hh h List.mem_cons_self
    obtain ⟨hhl, hcl⟩ := List.pairwise_cons.mp hc
    have hz' := (undo_descent hp hhh.1 hz (ha h List.mem_cons_self)).1
    have hw : ∀ g : d.Word, g.IsHistory d.cap → g.compatible h →
        d.localWeight g (h.undo z) = d.localWeight g z := fun g hg hgc =>
      localWeight_undo hp hg hhh hgc z
    have key := ih (fun k hk => hh k (List.mem_cons_of_mem h hk)) hcl (h.undo z) hz' fun k hk => by
      rw [hw k (hh k (List.mem_cons_of_mem h hk)) (Disjoint.symm (hhl k hk))]
      exact ha k (List.mem_cons_of_mem h hk)
    refine ⟨key.1, fun g hg hgc => ?_⟩
    rw [List.foldl_cons, key.2 g hg fun k hk => hgc k (List.mem_cons_of_mem h hk),
      hw g hg (hgc h List.mem_cons_self)]

omit [DecidableEq X] [DecidableEq Y] in
private theorem list_comm (hp : RuleProperties d C P c₀ cPath) (g : d.Word)
    (hg : g.IsHistory d.cap) (l : List d.Word) (hh : ∀ h ∈ l, h.IsHistory d.cap)
    (hc : ∀ h ∈ l, g.compatible h) (z : State X Y n) :
    l.foldl (fun w h => h.undo w) (g.undo z) = g.undo (l.foldl (fun w h => h.undo w) z) := by
  induction l generalizing z with
  | nil => rfl
  | cons h l ih =>
    rw [List.foldl_cons, List.foldl_cons,
      ← undo_comm hp.locality hg (hh h List.mem_cons_self) (hc h List.mem_cons_self) z]
    exact ih (fun k hk => hh k (List.mem_cons_of_mem h hk))
      (fun k hk => hc k (List.mem_cons_of_mem h hk)) _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem mem_memberList {γ : d.Collection} {g : d.Word} :
    g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  classical
  simp only [memberList, List.mem_filterMap, Finset.mem_sort]
  constructor
  · rintro ⟨j, -, hj⟩
    exact ⟨j, Sum.getRight?_eq_some_iff.mp hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by simp [members, hj], by simp [hj]⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem pairwise_memberList {γ : d.Collection} (hγ : Collection.Valid d.cap γ) :
    (memberList γ).Pairwise Word.compatible := by
  classical
  unfold memberList
  rw [List.pairwise_filterMap]
  refine (Finset.sort_nodup _ _).imp fun hjk g hg h hh => ?_
  exact hγ.2 _ _ g h hjk (Sum.getRight?_eq_some_iff.mp hg) (Sum.getRight?_eq_some_iff.mp hh)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- A history compatible with all members goes into an empty slot. -/
private theorem insert_slot {γ : d.Collection} (hγ : Collection.Valid d.cap γ) {h : d.Word}
    (hh : h.IsHistory d.cap) (hc : ∀ g ∈ memberList γ, h.compatible g) :
    ∃ j, Collection.insert γ h = Function.update γ j (Sum.inr h) ∧ γ j = Sum.inl () ∧
      j ∈ h.1.failures ∧ ∀ k ∈ h.1.failures, j ≤ k := by
  classical
  have hne : h.1.failures.Nonempty := hh.2.1.1
  refine ⟨h.1.failures.min' hne, ?_, ?_, Finset.min'_mem _ _, fun k hk => Finset.min'_le _ _ hk⟩
  · unfold Collection.insert
    rw [dite_eq_left hne]
  rcases hj : γ (h.1.failures.min' hne) with u | g
  · rfl
  exfalso
  obtain ⟨hg, hmem, -⟩ := hγ.1 _ _ hj
  have hcg := hc g (mem_memberList.mpr ⟨_, hj⟩)
  exact Finset.disjoint_left.mp hcg (failures_subset hh (Finset.min'_mem _ _))
    (failures_subset hg hmem)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem memberList_insert {γ : d.Collection} (hγ : Collection.Valid d.cap γ) {h : d.Word}
    (hh : h.IsHistory d.cap) (hc : ∀ g ∈ memberList γ, h.compatible g) :
    (memberList (Collection.insert γ h)).Perm (h :: memberList γ) := by
  classical
  obtain ⟨j, he, hj, -⟩ := insert_slot hγ hh hc
  have hjm : j ∉ members γ := by simp [members, hj]
  have hm : members (Collection.insert γ h) = Insert.insert j (members γ) := by
    ext k
    by_cases hk : k = j
    · simp [members, he, hk]
    · simp [members, he, hk]
  have hs : ((members (Collection.insert γ h)).sort).Perm (j :: (members γ).sort) := by
    rw [hm]
    exact (Finset.sort_perm_toList _ _).trans ((Finset.toList_insert hjm).trans
      ((Finset.sort_perm_toList _ _).symm.cons j))
  unfold memberList
  refine (hs.filterMap _).trans (List.Perm.of_eq ?_)
  have h1 : (Collection.insert γ h j).getRight? = some h := by simp [he]
  rw [List.filterMap_cons_some (f := fun j => (Collection.insert γ h j).getRight?) h1]
  refine congrArg _ (List.filterMap_congr fun k hk => ?_)
  have hkj : k ≠ j := fun e => hjm (e ▸ (Finset.mem_sort _).mp hk)
  rw [he, Function.update_of_ne hkj]

omit [DecidableEq X] [DecidableEq Y] in
private theorem undo_insert (hp : RuleProperties d C P c₀ cPath) {γ : d.Collection}
    (hγ : Collection.Valid d.cap γ) {h : d.Word} (hh : h.IsHistory d.cap)
    (hc : ∀ g ∈ memberList γ, h.compatible g) (r : State X Y n) :
    Collection.undo (Collection.insert γ h) r = h.undo (Collection.undo γ r) := by
  have hγh : ∀ g ∈ memberList γ, g.IsHistory d.cap := fun g hg => by
    obtain ⟨j, hj⟩ := mem_memberList.mp hg
    exact (hγ.1 j g hj).1
  have hperm := memberList_insert hγ hh hc
  have hall : ∀ g ∈ memberList (Collection.insert γ h), g = h ∨ g ∈ memberList γ := fun g hg =>
    List.mem_cons.mp (hperm.mem_iff.mp hg)
  have hcomm : ∀ a ∈ memberList (Collection.insert γ h),
      ∀ b ∈ memberList (Collection.insert γ h), ∀ z : State X Y n,
      b.undo (a.undo z) = a.undo (b.undo z) := by
    intro a ha b hb z
    rcases hall a ha with rfl | ha' <;> rcases hall b hb with rfl | hb'
    · rfl
    · exact undo_comm hp.locality (hγh b hb') hh (Disjoint.symm (hc b hb')) z
    · exact undo_comm hp.locality hh (hγh a ha') (hc a ha') z
    · by_cases hab : a = b
      · rw [hab]
      obtain ⟨j, hj⟩ := mem_memberList.mp ha'
      obtain ⟨k, hk⟩ := mem_memberList.mp hb'
      have hjk : j ≠ k := by
        rintro rfl
        rw [hj] at hk
        exact hab (Sum.inr.inj hk)
      exact undo_comm hp.locality (hγh b hb') (hγh a ha')
        (hγ.2 k j b a hjk.symm hk hj) z
  unfold Collection.undo
  rw [hperm.foldl_eq' (f := fun w g => g.undo w) (fun a ha b hb z => hcomm a ha b hb z),
    List.foldl_cons]
  exact list_comm hp h hh _ hγh hc r

/-- The conditions of P2:L1982–1986 under which `g` can be added to `γ`, with named fields. -/
private structure Addable (E : Set d.Word) (r : State X Y n) (γ : d.Collection)
    (g : d.Word) : Prop where
  active : d.active E r γ
  history : g.IsHistory d.cap
  kept : g ∉ E
  pos : 0 < d.localWeight g r
  compatible : ∀ h ∈ memberList γ, g.compatible h

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem active_insert {E : Set d.Word} {r : State X Y n} {γ : d.Collection}
    {h : d.Word} (ha : Addable E r γ h) :
    d.active E r (Collection.insert γ h) := by
  obtain ⟨hγ, hh, hE, hw, hc⟩ := ha
  obtain ⟨j, he, hj, hjm, hjmin⟩ := insert_slot hγ.2.1 hh hc
  have aux : ∀ k g, Collection.insert γ h k = Sum.inr g →
      (k = j ∧ g = h) ∨ (k ≠ j ∧ γ k = Sum.inr g) := by
    intro k g hk
    rw [he] at hk
    by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self] at hk
      exact Or.inl ⟨rfl, (Sum.inr.inj hk).symm⟩
    · rw [Function.update_of_ne hkj] at hk
      exact Or.inr ⟨hkj, hk⟩
  refine ⟨hγ.1, ⟨fun k g hk => ?_, fun k l g f hkl hk hl => ?_⟩, fun g hg => ?_⟩
  · rcases aux k g hk with ⟨rfl, rfl⟩ | ⟨-, hk'⟩
    · exact ⟨hh, hjm, hjmin⟩
    · exact hγ.2.1.1 k g hk'
  · rcases aux k g hk with ⟨rfl, rfl⟩ | ⟨-, hk'⟩ <;>
      rcases aux l f hl with ⟨hlj, rfl⟩ | ⟨-, hl'⟩
    · exact absurd hlj.symm hkl
    · exact hc f (mem_memberList.mpr ⟨l, hl'⟩)
    · exact Disjoint.symm (hc g (mem_memberList.mpr ⟨k, hk'⟩))
    · exact hγ.2.1.2 k l g f hkl hk' hl'
  · rcases List.mem_cons.mp ((memberList_insert hγ.2.1 hh hc).mem_iff.mp hg) with rfl | hg'
    · exact ⟨hE, hw⟩
    · exact hγ.2.2 g hg'

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem addable_insert_iff {E : Set d.Word} {r : State X Y n} {γ : d.Collection}
    {g h : d.Word} (ha : Addable E r γ h) :
    Addable E r (Collection.insert γ h) g ↔ Addable E r γ g ∧ g.compatible h := by
  classical
  have hγ := ha.active
  have hperm := memberList_insert hγ.2.1 ha.history ha.compatible
  have hact := active_insert ha
  constructor
  · rintro ⟨-, hg, hE, hw, hc⟩
    exact ⟨⟨hγ, hg, hE, hw, fun k hk => hc k (hperm.mem_iff.mpr (List.mem_cons_of_mem h hk))⟩,
      hc h (hperm.mem_iff.mpr List.mem_cons_self)⟩
  · rintro ⟨⟨-, hg, hE, hw, hc⟩, hgh⟩
    refine ⟨hact, hg, hE, hw, fun k hk => ?_⟩
    rcases List.mem_cons.mp (hperm.mem_iff.mp hk) with rfl | hk'
    · exact hgh
    · exact hc k hk'

/-! ### Rates -/

omit [DecidableEq X] [DecidableEq Y] in
/-- The inverse fields of an active state stay in the chart, with the same local weight. -/
private theorem active_descent (hp : RuleProperties d C P c₀ cPath) {E : Set d.Word}
    {r : State X Y n} {γ : d.Collection} {g : d.Word} (ha : Addable E r γ g) :
    Collection.undo γ r ∈ d.chart ∧
      d.localWeight g (Collection.undo γ r) = d.localWeight g r := by
  obtain ⟨hγ, hg, -, -, hc⟩ := ha
  have hh : ∀ h ∈ memberList γ, h.IsHistory d.cap := fun h hh => by
    obtain ⟨j, hj⟩ := mem_memberList.mp hh
    exact (hγ.2.1.1 j h hj).1
  have h := list_descent hp (memberList γ) hh (pairwise_memberList hγ.2.1) r hγ.1
    fun h hh => (hγ.2.2 h hh).2
  exact ⟨h.1, h.2 g hg hc⟩

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem rate_of_not_addable {E : Set d.Word} {r : State X Y n} {γ : d.Collection}
    {g : d.Word} (h : ¬Addable E r γ g) : d.rate E r γ g = 0 := by
  unfold StepData.rate
  exact ite_eq_right fun hc => h ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩

omit [DecidableEq X] [DecidableEq Y] in
private theorem rate_eq (hp : RuleProperties d C P c₀ cPath) {E : Set d.Word}
    {r : State X Y n} {γ : d.Collection} {g : d.Word} (ha : Addable E r γ g) :
    d.rate E r γ g = d.localWeight g r * Real.exp (-d.b *
      (d.energy (g.undo (Collection.undo γ r)) - d.energy (Collection.undo γ r))) := by
  have h : d.rate E r γ g = d.localWeight g r *
      Real.exp (d.exponent r (Collection.insert γ g) - d.exponent r γ) := by
    unfold StepData.rate
    refine ite_eq_left ?_
    change d.active E r γ ∧ _
    exact ⟨ha.active, ha.history, ha.kept, ha.pos, ha.compatible⟩
  rw [h]
  unfold StepData.exponent
  rw [undo_insert hp ha.active.2.1 ha.history ha.compatible]
  congr 2
  ring

omit [DecidableEq X] [DecidableEq Y] in
private theorem rate_nonneg_le (hp : RuleProperties d C P c₀ cPath)
    (hb : 4 * Real.log C / c₀ ≤ d.b) (E : Set d.Word) (r : State X Y n) (γ : d.Collection)
    (g : d.Word) :
    0 ≤ d.rate E r γ g ∧
      d.rate E r γ g ≤ Real.exp (-2 * (c₀ / 4) * d.b * g.1.count) := by
  classical
  have hC : 1 ≤ C := hp.positive.1
  have hc₀ : 0 < c₀ := hp.positive.2.2.1
  have hb0 : 0 ≤ d.b := zero_le_one.trans hp.positive.2.1
  by_cases ha : Addable E r γ g
  swap
  · rw [rate_of_not_addable ha]
    exact ⟨le_rfl, (Real.exp_pos _).le⟩
  have hw : 0 < d.localWeight g r := ha.pos
  rw [rate_eq hp ha]
  refine ⟨mul_nonneg hw.le (Real.exp_pos _).le, ?_⟩
  have h := active_descent hp ha
  have hdes := (undo_descent hp ha.history.1 h.1 (by rw [h.2]; exact hw)).2
  have hpow : d.localWeight g r ≤ Real.exp (2 * g.1.count * Real.log C) := by
    refine (localWeight_le hp ha.history.1 r).trans_eq ?_
    rw [show (2 * g.1.count * Real.log C : ℝ) = ((2 * g.1.count : ℕ) : ℝ) * Real.log C by
      push_cast; ring, Real.exp_nat_mul, Real.exp_log (by linarith)]
  refine (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h1 : 4 * Real.log C ≤ d.b * c₀ := (div_le_iff₀ hc₀).mp hb
  have h2 : 0 ≤ (g.1.count : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right h1 h2,
    mul_le_mul_of_nonneg_left hdes hb0]

/-- `x ^ m e^{-c x}` is bounded. -/
private theorem pow_mul_exp_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (m : ℕ) :
    x ^ m * Real.exp (-(c * x)) ≤ m.factorial / c ^ m := by
  have h := Real.pow_div_factorial_le_exp (c * x) (mul_nonneg hc.le hx) m
  rw [div_le_iff₀ (by positivity), mul_pow] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc m)]
  linarith

private theorem abs_exp_sub_le {x y M : ℝ} (hx : Real.exp x ≤ M) (hy : Real.exp y ≤ M) :
    |Real.exp x - Real.exp y| ≤ M * |x - y| := by
  have key : ∀ x y : ℝ, y ≤ x → Real.exp x ≤ M →
      Real.exp x - Real.exp y ≤ M * (x - y) := by
    intro x y hyx hx
    have h1 := Real.add_one_le_exp (y - x)
    have h2 : Real.exp y = Real.exp x * Real.exp (y - x) := by
      rw [← Real.exp_add]
      ring_nf
    have h3 : Real.exp x - Real.exp y ≤ Real.exp x * (x - y) := by
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le]
    exact h3.trans (mul_le_mul_of_nonneg_right hx (by linarith))
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact key x y h hx
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact key y x h hy

/-- The far part of the rate variation, P2:L2046–2049. -/
private theorem rate_far (hp : RuleProperties d C P c₀ cPath) {α : ℝ} {sStar : ℕ}
    (hi : Incoming d C P α sStar) (hb : 4 * Real.log C / c₀ ≤ d.b) {E : Set d.Word}
    {r : State X Y n} {γ : d.Collection} {g h : d.Word} (hh : Addable E r γ h)
    (hfar : sStar + 1 < setDistance g.sites h.sites) :
    |d.rate E r (Collection.insert γ h) g - d.rate E r γ g| ≤
      Real.exp (-2 * (c₀ / 4) * d.b * g.1.count) *
        (d.b * (C * d.b ^ P * (C * g.1.count) *
          Real.exp (-α * ((setDistance g.sites h.sites : ℝ) - 1)))) := by
  classical
  have hC : 1 ≤ C := hp.positive.1
  have hb0 : 0 ≤ d.b := zero_le_one.trans hp.positive.2.1
  have hcomp : g.compatible h := by
    by_contra hc
    rw [setDistance_incompatible hp hc] at hfar
    exact Nat.not_lt_zero _ hfar
  have hrhs : 0 ≤ Real.exp (-2 * (c₀ / 4) * d.b * g.1.count) *
        (d.b * (C * d.b ^ P * (C * g.1.count) *
          Real.exp (-α * ((setDistance g.sites h.sites : ℝ) - 1)))) := by
    have : 0 ≤ C := by linarith
    positivity
  have hiff := addable_insert_iff (g := g) hh
  by_cases hg : Addable E r γ g
  swap
  · rw [rate_of_not_addable hg, rate_of_not_addable fun hc => hg (hiff.mp hc).1, sub_self,
      abs_zero]
    exact hrhs
  have hg' := hiff.mpr ⟨hg, hcomp⟩
  have hgH := hg.history
  have hhH := hh.history
  have hwg : 0 < d.localWeight g r := hg.pos
  set w := Collection.undo γ r with hw
  have hwU : Collection.undo (Collection.insert γ h) r = h.undo w :=
    undo_insert hp hh.active.2.1 hhH hh.compatible r
  have h0 := active_descent hp hg
  have h0' := active_descent hp hg'
  rw [← hw] at h0
  rw [hwU] at h0'
  have h1 := (undo_descent hp hgH.1 h0.1 (by rw [h0.2]; exact hwg)).1
  have h1' := (undo_descent hp hgH.1 h0'.1 (by rw [h0'.2]; exact hwg)).1
  -- the two inserted histories move disjoint sets, at distance larger than `s`
  set s := setDistance g.sites h.sites - 1 with hs
  have hsStar : sStar ≤ s := by omega
  have hsR : (s : ℝ) = (setDistance g.sites h.sites : ℝ) - 1 := by
    rw [hs, Nat.cast_sub (by omega), Nat.cast_one]
  have hfix : ∀ (u : d.Word), u.IsHistory d.cap → ∀ z : State X Y n,
      d.Agree (Finset.univ \ u.moving) z (u.undo z) := fun u hu z x hx =>
    (undo_outside hp.locality hu z x (Finset.mem_sdiff.mp hx).2).symm
  have hnear : ∀ z : State X Y n,
      d.Agree (Compact.neighbourhood g.moving s) z (h.undo z) := by
    intro z x hx
    refine (undo_outside hp.locality hhH z x fun hxh => ?_).symm
    obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hx).2
    have h2 := setDistance_le (moving_subset_sites hp.locality hgH hy)
      (moving_subset_sites hp.locality hhH hxh)
    rw [siteDist_symm] at h2
    omega
  have hcomm : g.undo (h.undo w) = h.undo (g.undo w) :=
    undo_comm hp.locality hgH hhH hcomp w
  have hinc := hi.increment g.moving s hsStar w h0.1 (g.undo w) h1 (h.undo w) h0'.1
    (g.undo (h.undo w)) h1' (hfix g hgH w) (hfix g hgH (h.undo w)) (hnear w)
    (hcomm ▸ hnear (g.undo w))
  have hcard := moving_card_le (d := d) (fun j => (hp.moving j).2) (by linarith) g
  have hinc' : |(d.energy (g.undo w) - d.energy w) -
      (d.energy (g.undo (h.undo w)) - d.energy (h.undo w))| ≤
      C * d.b ^ P * (C * g.1.count) *
        Real.exp (-α * ((setDistance g.sites h.sites : ℝ) - 1)) := by
    rw [← hsR]
    refine hinc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcard ?_) (Real.exp_pos _).le)
    have : 0 ≤ C := by linarith
    positivity
  have hle := (rate_nonneg_le hp hb E r γ g).2
  have hle' := (rate_nonneg_le hp hb E r (Collection.insert γ h) g).2
  rw [rate_eq hp hg, ← hw] at hle ⊢
  rw [rate_eq hp hg', hwU] at hle' ⊢
  set a := d.localWeight g r
  set M := Real.exp (-2 * (c₀ / 4) * d.b * g.1.count)
  set x := -d.b * (d.energy (g.undo (h.undo w)) - d.energy (h.undo w))
  set y := -d.b * (d.energy (g.undo w) - d.energy w)
  have hxy : |x - y| = d.b * |(d.energy (g.undo w) - d.energy w) -
      (d.energy (g.undo (h.undo w)) - d.energy (h.undo w))| := by
    have : x - y = d.b * ((d.energy (g.undo w) - d.energy w) -
        (d.energy (g.undo (h.undo w)) - d.energy (h.undo w))) := by
      simp only [x, y]
      ring
    rw [this, abs_mul, abs_of_nonneg hb0]
  have hexp : |Real.exp x - Real.exp y| ≤ M / a * |x - y| :=
    abs_exp_sub_le ((le_div_iff₀' hwg).mpr hle') ((le_div_iff₀' hwg).mpr hle)
  calc |a * Real.exp x - a * Real.exp y| = a * |Real.exp x - Real.exp y| := by
        rw [← mul_sub, abs_mul, abs_of_pos hwg]
    _ ≤ a * (M / a * |x - y|) := mul_le_mul_of_nonneg_left hexp hwg.le
    _ = M * |x - y| := by
        have : a ≠ 0 := hwg.ne'
        field_simp
    _ ≤ _ := by
        rw [hxy]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinc' hb0)
          (Real.exp_pos _).le

end SigmaModel.HistoryBirthRates

namespace SigmaModel

open Hist Compact HistoryBirthRates

/-- u.hist.rates, P2:L2042–2053. -/
theorem HistoryBirthRates.proof : HistoryBirthRates.Stmt := by
  intro n _ α hα C P c₀ cPath sStar hC hc₀ _
  set c := c₀ / 4 with hc
  have hc0 : 0 < c := by positivity
  set B := Real.exp (α * (sStar + 1) / 2) +
    C ^ 2 * Real.exp α * ((P + 1).factorial / c ^ (P + 1)) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B, c, max 1 (4 * Real.log C / c₀), hB0, hc0, le_max_left _ _, ?_⟩
  intro R _ _ X Y J _ _ _ _ _ _ d hbig hp hs hi E hE r _
  have hb : 4 * Real.log C / c₀ ≤ d.b := (le_max_right _ _).trans hbig
  have hb1 : 1 ≤ d.b := hp.positive.2.1
  have hb0 : 0 ≤ d.b := by linarith
  refine ⟨fun γ g => rate_nonneg_le hp hb E r γ g,
    measurable_rate hp.normalized hs.jacMeasurable (fun z => (hp.cutoff z).1) hp.energy.1 hE r,
    fun γ g h hh hg => ?_⟩
  set D := setDistance g.sites h.sites with hD
  set k := (g.1.count : ℝ) with hk
  have hk1 : 1 ≤ k := by
    rw [hk]
    exact_mod_cast count_pos hg
  set Ec := Real.exp (-c * d.b * k) with hEc
  set Ea := Real.exp (-α * D / 2) with hEa
  have hsplit : Real.exp (-c * d.b * k - α * D / 2) = Ec * Ea := by
    rw [hEc, hEa, ← Real.exp_add]
    ring_nf
  have htwo : Real.exp (-2 * c * d.b * k) = Ec * Ec := by
    rw [hEc, ← Real.exp_add]
    ring_nf
  have hEc1 : Ec ≤ 1 := by
    rw [hEc, Real.exp_le_one_iff]
    have : 0 ≤ c * d.b * k := by
      have : 0 ≤ k := by linarith
      positivity
    linarith
  rw [hsplit]
  by_cases hfar : sStar + 1 < D
  swap
  · have h1 := rate_nonneg_le hp hb E r γ g
    have h2 := rate_nonneg_le hp hb E r (Collection.insert γ h) g
    rw [← hc, ← hk, htwo] at h1 h2
    have hdiff : |d.rate E r (Collection.insert γ h) g - d.rate E r γ g| ≤ Ec * Ec :=
      abs_sub_le_iff.mpr ⟨by linarith [h1.1, h2.2], by linarith [h2.1, h1.2]⟩
    have hnear : 1 ≤ Real.exp (α * (sStar + 1) / 2) * Ea := by
      rw [hEa, ← Real.exp_add]
      refine Real.one_le_exp ?_
      have : (D : ℝ) ≤ sStar + 1 := by exact_mod_cast Nat.le_of_not_lt hfar
      nlinarith
    have hBle : Real.exp (α * (sStar + 1) / 2) ≤ B := by
      rw [hB]
      exact le_add_of_nonneg_right (by positivity)
    calc |d.rate E r (Collection.insert γ h) g - d.rate E r γ g| ≤ Ec * 1 :=
          hdiff.trans (mul_le_mul_of_nonneg_left hEc1 (Real.exp_pos _).le)
      _ ≤ Ec * (B * Ea) := mul_le_mul_of_nonneg_left
          (hnear.trans (mul_le_mul_of_nonneg_right hBle (Real.exp_pos _).le)) (Real.exp_pos _).le
      _ = B * (Ec * Ea) := by ring
  have hvar := rate_far hp hi hb (g := g)
    (⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2⟩ : Addable E r γ h) hfar
  rw [← hc, ← hk, ← hD, htwo] at hvar
  have hpoly : d.b ^ (P + 1) * k * Ec ≤ (P + 1).factorial / c ^ (P + 1) := by
    have h1 : d.b ^ (P + 1) * k ≤ (d.b * k) ^ (P + 1) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hk1 (Nat.succ_ne_zero P))
        (pow_nonneg hb0 _)
    have h2 : Ec = Real.exp (-(c * (d.b * k))) := by
      rw [hEc]
      ring_nf
    rw [h2]
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
      (pow_mul_exp_le hc0 (mul_nonneg hb0 (by linarith)) _)
  have hexp : Real.exp (-α * ((D : ℝ) - 1)) ≤ Real.exp α * Ea := by
    rw [hEa, ← Real.exp_add, Real.exp_le_exp]
    have : 0 ≤ α * (D : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg _)
    linarith
  have hC0 : 0 ≤ C := by linarith
  have hk0 : 0 ≤ k := by linarith
  calc |d.rate E r (Collection.insert γ h) g - d.rate E r γ g|
      ≤ Ec * Ec * (d.b * (C * d.b ^ P * (C * k) * Real.exp (-α * ((D : ℝ) - 1)))) := hvar
    _ = Ec * (C ^ 2 * (d.b ^ (P + 1) * k * Ec) * Real.exp (-α * ((D : ℝ) - 1))) := by
        ring
    _ ≤ Ec * (C ^ 2 * ((P + 1).factorial / c ^ (P + 1)) * (Real.exp α * Ea)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_left hpoly (sq_nonneg C)) hexp (Real.exp_pos _).le ?_)
          (Real.exp_pos _).le
        positivity
    _ = (C ^ 2 * Real.exp α * ((P + 1).factorial / c ^ (P + 1))) * (Ec * Ea) := by ring
    _ ≤ B * (Ec * Ea) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        rw [hB]
        exact le_add_of_nonneg_left (Real.exp_pos _).le

end SigmaModel
