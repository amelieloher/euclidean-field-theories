module

public import SigmaModel.Statements.Cost.Separation

/-!
# Cost level partition

`CostLevelPartition` formalizes the partition by coarsest separation in L4867–L4876,
the unseparated pairs in L4911, and the subdivision in L6034.


-/

public section

namespace SigmaModel

private theorem maxDistTriangle {t w : ℕ} (x y z : Site t w) :
    siteMaxDist x z ≤ siteMaxDist x y + siteMaxDist y z := by
  have h₁ := ZMod.natAbs_valMinAbs_add_le (x.1 - y.1) (y.1 - z.1)
  have h₂ := ZMod.natAbs_valMinAbs_add_le (x.2 - y.2) (y.2 - z.2)
  have e₁ := Int.natAbs_add_le (x.1 - y.1).valMinAbs (y.1 - z.1).valMinAbs
  have e₂ := Int.natAbs_add_le (x.2 - y.2).valMinAbs (y.2 - z.2).valMinAbs
  rw [sub_add_sub_cancel] at h₁ h₂
  unfold siteMaxDist
  omega

private theorem maxDistViaCellSites {t w : ℕ} (x u v y : Site t w) :
    siteMaxDist x y ≤ siteMaxDist x u + siteMaxDist u v + siteMaxDist y v := by
  have h₁ := maxDistTriangle x u y
  have h₂ := maxDistTriangle u v y
  have hsym : siteMaxDist v y = siteMaxDist y v := by
    unfold siteMaxDist
    rw [← neg_sub v.1, ← neg_sub v.2, ZMod.natAbs_valMinAbs_neg, ZMod.natAbs_valMinAbs_neg]
  omega

private theorem natAbsCastLE (t : ℕ) (z : ℤ) :
    ((z : ZMod t)).valMinAbs.natAbs ≤ z.natAbs := by
  cases t with
  | zero =>
    change (Int.cast z : ℤ).natAbs ≤ z.natAbs
    rw [Int.cast_id]
  | succ t =>
    exact ZMod.natAbs_min_of_le_div_two _ _ _ (ZMod.coe_valMinAbs _)
      (ZMod.natAbs_valMinAbs_le _)

private theorem chartVal {t S i : ℕ} (ht : t = 0 ∨ S ≤ t) (hi : i < S) :
    ((i : ZMod t)).val = i := by
  rcases ht with rfl | ht
  · exact Int.natAbs_natCast i
  · exact ZMod.val_natCast_of_lt (hi.trans_le ht)

private theorem memSquareChart {t w S : ℕ} {a x : Site t w} :
    x ∈ square a S ↔ ∃ i < S, ∃ j < S, x = a + ((i : ZMod t), (j : ZMod w)) := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

private theorem cellOffsetLT {S s i r : ℕ} (hd : s ∣ S) (hi : i < S) (hr : r < s) :
    i / s * s + r < S := by
  obtain ⟨c, rfl⟩ := hd
  have h : i / s < c := Nat.div_lt_of_lt_mul hi
  calc
    i / s * s + r < i / s * s + s := Nat.add_lt_add_left hr _
    _ = s * (i / s + 1) := by rw [Nat.mul_succ, Nat.mul_comm s (i / s)]
    _ ≤ s * c := Nat.mul_le_mul_left s h

private theorem cellAtChartCoords {t w S s : ℕ} (a : Site t w)
    (ht : t = 0 ∨ S ≤ t) (hw : w = 0 ∨ S ≤ w) {i j : ℕ} (hi : i < S) (hj : j < S) :
    costCell a s (a + ((i : ZMod t), (j : ZMod w))) =
      square (a + (((i / s * s : ℕ) : ZMod t), ((j / s * s : ℕ) : ZMod w))) s := by
  unfold costCell
  simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left, chartVal ht hi, chartVal hw hj]

private theorem memCellChart {t w S s : ℕ} (a : Site t w)
    (ht : t = 0 ∨ S ≤ t) (hw : w = 0 ∨ S ≤ w) (hs : 0 < s) (hd : s ∣ S)
    {i j : ℕ} (hi : i < S) (hj : j < S) {u : Site t w} :
    u ∈ costCell a s (a + ((i : ZMod t), (j : ZMod w))) ↔
      ∃ i' < S, ∃ j' < S,
        i' / s = i / s ∧ j' / s = j / s ∧ u = a + ((i' : ZMod t), (j' : ZMod w)) := by
  rw [cellAtChartCoords a ht hw hi hj, memSquareChart]
  constructor
  · rintro ⟨r, hr, r', hr', rfl⟩
    refine ⟨i / s * s + r, cellOffsetLT hd hi hr,
      j / s * s + r', cellOffsetLT hd hj hr', ?_, ?_, ?_⟩
    · rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hr, add_zero]
    · rw [mul_comm, Nat.mul_add_div hs, Nat.div_eq_of_lt hr', add_zero]
    · rw [add_assoc]
      push_cast
      rfl
  · rintro ⟨i', _, j', _, hi', hj', rfl⟩
    refine ⟨i' % s, Nat.mod_lt _ hs, j' % s, Nat.mod_lt _ hs, ?_⟩
    rw [add_assoc, ← hi', ← hj']
    have hoffsets :
        (((i' / s * s : ℕ) : ZMod t), ((j' / s * s : ℕ) : ZMod w)) +
          (((i' % s : ℕ) : ZMod t), ((j' % s : ℕ) : ZMod w)) =
            ((i' : ZMod t), (j' : ZMod w)) := by
      rw [Prod.mk_add_mk, ← Nat.cast_add, ← Nat.cast_add, Nat.div_add_mod', Nat.div_add_mod']
    rw [hoffsets]

private theorem maxDistChart {t w : ℕ} (a : Site t w) (i j i' j' : ℕ) :
    siteMaxDist (a + ((i : ZMod t), (j : ZMod w))) (a + ((i' : ZMod t), (j' : ZMod w))) ≤
      max ((i : ℤ) - i').natAbs ((j : ℤ) - j').natAbs := by
  unfold siteMaxDist
  simp only [Prod.fst_add, Prod.snd_add, add_sub_add_left_eq_sub]
  have h₁ := natAbsCastLE t ((i : ℤ) - i')
  have h₂ := natAbsCastLE w ((j : ℤ) - j')
  push_cast at h₁ h₂
  exact max_le_max h₁ h₂

private theorem sameQuotientDist {s m m' : ℕ} (hs : 0 < s) (h : m / s = m' / s) :
    ((m : ℤ) - m').natAbs ≤ s - 1 := by
  have e := Nat.div_add_mod m s
  have e' := Nat.div_add_mod m' s
  have hmod := Nat.mod_lt m hs
  have hmod' := Nat.mod_lt m' hs
  rw [h] at e
  omega

/-- A cell stays in the chart, has diameter at most its side minus one, and fixes its ancestors. -/
private theorem cellGeometry {t w S s : ℕ} (a : Site t w)
    (ht : t = 0 ∨ S ≤ t) (hw : w = 0 ∨ S ≤ w) (hs : 0 < s) (hd : s ∣ S)
    {x : Site t w} (hx : x ∈ square a S) :
    x ∈ costCell a s x ∧ costCell a s x ⊆ square a S ∧
      ∀ y ∈ costCell a s x, siteMaxDist x y ≤ s - 1 ∧ costCell a s y = costCell a s x ∧
        ∀ c, costCell a (s * c) y = costCell a (s * c) x := by
  obtain ⟨i, hi, j, hj, rfl⟩ := memSquareChart.mp hx
  have cellMem (u : Site t w) := memCellChart a ht hw hs hd hi hj (u := u)
  refine ⟨(cellMem _).mpr ⟨i, hi, j, hj, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro u hu
    obtain ⟨i', hi', j', hj', _, _, rfl⟩ := (cellMem u).mp hu
    exact memSquareChart.mpr ⟨i', hi', j', hj', rfl⟩
  · intro y hy
    obtain ⟨i', hi', j', hj', ei, ej, rfl⟩ := (cellMem y).mp hy
    refine ⟨(maxDistChart a i j i' j').trans
      (max_le (sameQuotientDist hs ei.symm) (sameQuotientDist hs ej.symm)), ?_, ?_⟩
    · rw [cellAtChartCoords a ht hw hi hj, cellAtChartCoords a ht hw hi' hj', ei, ej]
    · intro c
      rw [cellAtChartCoords a ht hw hi hj, cellAtChartCoords a ht hw hi' hj']
      simp only [← Nat.div_div_eq_div_mul, ei, ej]

private theorem findLevel (p : ℕ → Bool) (k i : ℕ) :
    (List.range (k + 1)).reverse.find? p = some i ↔
      i ≤ k ∧ p i = true ∧ ∀ m, i < m → m ≤ k → p m = false := by
  simp only [List.find?_eq_some_iff_getElem, List.length_reverse, List.length_range,
    List.getElem_reverse, List.getElem_range, Nat.add_sub_cancel, Bool.not_eq_true']
  constructor
  · rintro ⟨hp, j, hj, rfl, hfirst⟩
    refine ⟨Nat.sub_le _ _, hp, fun m hlt hle => ?_⟩
    have hindex : k - m < j := by omega
    have hm : k - (k - m) = m := by omega
    simpa only [hm] using hfirst (k - m) hindex
  · rintro ⟨hle, hp, hfirst⟩
    refine ⟨hp, k - i, by omega, by omega, fun j hj => ?_⟩
    exact hfirst (k - j) (by omega) (Nat.sub_le _ _)

private theorem levelSome {t w : ℕ} (a : Site t w) (L k i : ℕ) (x y : Site t w) :
    costLevel a L k x y = some i ↔ i ≤ k ∧ costApart a (L ^ i) x y ∧
      ∀ m, i < m → m ≤ k → ¬ costApart a (L ^ m) x y := by
  unfold costLevel
  rw [findLevel]
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]

private theorem levelNone {t w : ℕ} (a : Site t w) (L k : ℕ) (x y : Site t w) :
    costLevel a L k x y = none ↔ ∀ m ≤ k, ¬ costApart a (L ^ m) x y := by
  unfold costLevel
  rw [List.find?_eq_none]
  simp only [List.mem_reverse, List.mem_range, decide_eq_true_eq, Nat.lt_succ_iff]

theorem CostLevelPartition.proof : CostLevelPartition.Stmt := by
  intro L t w S k hL _ hdvd ht hw a X
  have hpos (i : ℕ) : 0 < L ^ i := Nat.pow_pos (by omega)
  have cellAt {i : ℕ} (hi : i ≤ k) {x : Site t w} (hx : x ∈ X) :=
    cellGeometry a ht hw (hpos i) ((pow_dvd_pow L hi).trans hdvd) hx
  refine ⟨?_, ?_⟩
  · intro i hi x hx
    obtain ⟨hmem, hsub, hcell⟩ := cellAt hi hx
    exact ⟨hmem, hsub, Finset.mem_image.mpr ⟨x, hx, rfl⟩, fun y hy => (hcell y hy).2.1⟩
  intro x hx y hy
  constructor
  · rw [levelNone]
    constructor
    · intro h
      by_contra hclose
      refine h 0 (Nat.zero_le _) ?_
      intro u hu v hv
      have huDist := ((cellAt (Nat.zero_le k) hx).2.2 u hu).1
      have hvDist := ((cellAt (Nat.zero_le k) hy).2.2 v hv).1
      have hdist := maxDistViaCellSites x u v y
      simp only [pow_zero, Nat.sub_self, mul_one] at huDist hvDist ⊢
      omega
    · intro h m hm hapart
      have hdist := hapart x (cellAt hm hx).1 y (cellAt hm hy).1
      have := hpos m
      omega
  · intro i hi
    obtain ⟨hik, hapart, hcoarse⟩ := (levelSome a L k i x y).mp hi
    refine ⟨hik, hapart, ?_, ?_⟩
    · intro hlt
      have hfail := hcoarse (i + 1) (Nat.lt_succ_self i) hlt
      unfold costApart at hfail
      push Not at hfail
      obtain ⟨u, hu, v, hv, huv⟩ := hfail
      have huDist := ((cellAt (i := i + 1) hlt hx).2.2 u hu).1
      have hvDist := ((cellAt (i := i + 1) hlt hy).2.2 v hv).1
      have hdist := maxDistViaCellSites x u v y
      omega
    · intro l hl x' hx' y' hy'
      have same {m : ℕ} (hm : l ≤ m) :
          costApart a (L ^ m) x' y' ↔ costApart a (L ^ m) x y := by
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
        unfold costApart
        rw [pow_add, ((cellAt (hl.trans hik) hx).2.2 x' hx').2.2 (L ^ c),
          ((cellAt (hl.trans hik) hy).2.2 y' hy').2.2 (L ^ c)]
      rw [levelSome]
      exact ⟨hik, (same hl).mpr hapart,
        fun m him hmk h => hcoarse m him hmk ((same (hl.trans him.le)).mp h)⟩

end SigmaModel
