module

public import SigmaModel.Statements.Screen.Retained
public import SigmaModel.Statements.Cost.Separation
import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import SigmaModel.Proofs.Cluster.Geometry.Speed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Retained tiles for the grid score, L6102–L6109. Adapted from the sigma-model
formalization to a square of arbitrary
side divisible by the top scale.
-/

public section

namespace SigmaModel.ScreenGridScore

theorem chart_val {t m : ℕ} {side : ℕ} (ht : t = 0 ∨ max 3 (side + 2) ≤ t) (hm : m < side)
    (a : ZMod t) : (a + (m : ZMod t) - a).val = m := by
  rw [add_sub_cancel_left]
  rcases ht with rfl | h
  · exact Int.natAbs_natCast m
  · exact ZMod.val_natCast_of_lt (by omega)

/-- Coordinates of the members of a square. -/
theorem mem_sq {t w side : ℕ} {a x : Site t w} :
    x ∈ square a side ↔ ∃ i < side, ∃ j < side, x = a + ((i : ZMod t), (j : ZMod w)) := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, h⟩
    exact ⟨i, hi, j, hj, by rw [← h]⟩
  · rintro ⟨i, hi, j, hj, h⟩
    exact ⟨i, j, ⟨hi, hj⟩, by rw [h]⟩

theorem boxTile_at {t w side : ℕ} (hb : IsScreenBox t w side) (a : Site t w) {i j : ℕ}
    (hi : i < side) (hj : j < side) (ℓ : ℕ) :
    costCell a ℓ (a + ((i : ZMod t), (j : ZMod w))) =
      square (a + (((i / ℓ * ℓ : ℕ) : ZMod t), ((j / ℓ * ℓ : ℕ) : ZMod w))) ℓ := by
  have h1 := chart_val hb.2.1 hi a.1
  have h2 := chart_val hb.2.2 hj a.2
  simp only [costCell, Prod.fst_add, Prod.snd_add, h1, h2]

/-- Members of a tile are the points with the same quotients. -/
theorem mem_boxTile {t w side : ℕ} (hb : IsScreenBox t w side) (a : Site t w) {i j ℓ : ℕ}
    (hl : 0 < ℓ) (hi : i < side) (hj : j < side) {y : Site t w} :
    y ∈ costCell a ℓ (a + ((i : ZMod t), (j : ZMod w))) ↔
      ∃ i' j', i' / ℓ = i / ℓ ∧ j' / ℓ = j / ℓ ∧ y = a + ((i' : ZMod t), (j' : ZMod w)) := by
  rw [boxTile_at hb a hi hj, mem_sq]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    refine ⟨i / ℓ * ℓ + p, j / ℓ * ℓ + q, ?_, ?_, ?_⟩
    · rw [mul_comm, Nat.mul_add_div hl, Nat.div_eq_of_lt hp, add_zero]
    · rw [mul_comm, Nat.mul_add_div hl, Nat.div_eq_of_lt hq, add_zero]
    · rw [add_assoc]; push_cast; rfl
  · rintro ⟨i', j', h1, h2, rfl⟩
    refine ⟨i' % ℓ, Nat.mod_lt _ hl, j' % ℓ, Nat.mod_lt _ hl, ?_⟩
    rw [← h1, ← h2, add_assoc]
    congr 1
    refine Prod.ext ?_ ?_
    · change ((i' : ℕ) : ZMod t) = ((i' / ℓ * ℓ : ℕ) : ZMod t) + ((i' % ℓ : ℕ) : ZMod t)
      rw [← Nat.cast_add, Nat.div_add_mod']
    · change ((j' : ℕ) : ZMod w) = ((j' / ℓ * ℓ : ℕ) : ZMod w) + ((j' % ℓ : ℕ) : ZMod w)
      rw [← Nat.cast_add, Nat.div_add_mod']

theorem quot_lt {side ℓ i i' : ℕ} (hl : 0 < ℓ) (hd : ℓ ∣ side) (hi : i < side)
    (h : i' / ℓ = i / ℓ) : i' < side := by
  obtain ⟨c, rfl⟩ := hd
  rw [mul_comm] at hi ⊢
  exact (Nat.div_lt_iff_lt_mul hl).mp (h ▸ (Nat.div_lt_iff_lt_mul hl).mpr hi)

theorem tile_mem_self {t w side : ℕ} (hb : IsScreenBox t w side) {a x : Site t w} {ℓ : ℕ}
    (hl : 0 < ℓ) (hx : x ∈ square a side) : x ∈ costCell a ℓ x := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_sq.mp hx
  exact (mem_boxTile hb a hl hi hj).mpr ⟨i, j, rfl, rfl, rfl⟩

theorem tile_sub {t w side : ℕ} (hb : IsScreenBox t w side) {a x : Site t w} {ℓ : ℕ}
    (hl : 0 < ℓ) (hd : ℓ ∣ side) (hx : x ∈ square a side) :
    costCell a ℓ x ⊆ square a side := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_sq.mp hx
  intro y hy
  obtain ⟨i', j', h1, h2, rfl⟩ := (mem_boxTile hb a hl hi hj).mp hy
  exact mem_sq.mpr ⟨i', quot_lt hl hd hi h1, j', quot_lt hl hd hj h2, rfl⟩

theorem tile_eq_at_member {t w side ℓ m : ℕ} (hb : IsScreenBox t w side)
    {a x y : Site t w} (hl : 0 < ℓ) (hd : ℓ ∣ side) (hlm : ℓ ∣ m)
    (hx : x ∈ square a side) (hy : y ∈ costCell a ℓ x) :
    costCell a m y = costCell a m x := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_sq.mp hx
  obtain ⟨i', j', h1, h2, rfl⟩ := (mem_boxTile hb a hl hi hj).mp hy
  obtain ⟨c, rfl⟩ := hlm
  rw [boxTile_at hb a hi hj, boxTile_at hb a (quot_lt hl hd hi h1) (quot_lt hl hd hj h2)]
  rw [← Nat.div_div_eq_div_mul i', ← Nat.div_div_eq_div_mul j', h1, h2,
    Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

theorem tile_one {t w side : ℕ} (hb : IsScreenBox t w side) {a x : Site t w}
    (hx : x ∈ square a side) : costCell a 1 x = {x} := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_sq.mp hx
  ext y
  rw [mem_boxTile hb a Nat.one_pos hi hj, Finset.mem_singleton]
  simp only [Nat.div_one]
  constructor
  · rintro ⟨i', j', rfl, rfl, h⟩; exact h
  · rintro rfl; exact ⟨i, j, rfl, rfl, rfl⟩

theorem tile_dist {t w side : ℕ} (hb : IsScreenBox t w side) {a x y : Site t w} {ℓ : ℕ}
    (hl : 0 < ℓ) (hx : x ∈ square a side) (hy : y ∈ costCell a ℓ x) :
    siteDist x y ≤ 2 * ℓ := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_sq.mp hx
  obtain ⟨i', j', h1, h2, rfl⟩ := (mem_boxTile hb a hl hi hj).mp hy
  refine ((Bg.TorusPaths.proof t w _ _).2.2.2.2.2.2.2.1
    ![(i' : ℤ) - i, (j' : ℤ) - j] ?_).trans ?_
  · refine Prod.ext ?_ ?_
    · change (((i' : ℤ) - i : ℤ) : ZMod t) = a.1 + (i' : ZMod t) - (a.1 + (i : ZMod t))
      push_cast; ring
    · change (((j' : ℤ) - j : ℤ) : ZMod w) = a.2 + (j' : ZMod w) - (a.2 + (j : ZMod w))
      push_cast; ring
  · have e1 := Nat.div_add_mod i ℓ
    have e2 := Nat.div_add_mod i' ℓ
    have e3 := Nat.div_add_mod j ℓ
    have e4 := Nat.div_add_mod j' ℓ
    have b1 := Nat.mod_lt i hl
    have b2 := Nat.mod_lt i' hl
    have b3 := Nat.mod_lt j hl
    have b4 := Nat.mod_lt j' hl
    rw [h1] at e2
    rw [h2] at e4
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

theorem retained_near {L J side t w j : ℕ} (hb : IsScreenBox t w side) (hL : 2 ≤ L)
    {εloc ε : ℝ} (hloc : 0 < εloc) (hloc₁ : εloc < 1) (hε : 0 < ε)
    {E : Finset (Site t w)} {o x : Site t w} (hj : j < J)
    (hx : x ∈ screenBoxRetained (square o side) o L J j (screenSpeed (L ^ J) ε εloc E)) :
    ∃ z ∈ E, (siteDist x z : ℝ) ≤ (4 * L : ℝ) / εloc * (L ^ j : ℕ) := by
  classical
  have hxX := (Finset.mem_filter.mp hx).1
  have hparent := (Finset.mem_filter.mp hx).2.2.2 (j + 1)
  obtain ⟨y, hy, hs⟩ := hparent (Finset.mem_Ioc.mpr ⟨by omega, hj⟩)
  have hL' : 1 ≤ L := by omega
  have hle : ((L ^ (j + 1) : ℕ) : ℝ) ≤ (L : ℝ) ^ J := by
    push_cast
    exact pow_le_pow_right₀ (by exact_mod_cast hL') hj
  unfold screenSpeed at hs
  split_ifs at hs with hE
  · have hraw := (min_lt_iff.mp hs).resolve_left (not_lt.mpr hle)
    have hne : {d : ℕ | ∃ z ∈ E, d = siteDist y z}.Nonempty := by
      obtain ⟨z, hz⟩ := hE
      exact ⟨_, z, hz, rfl⟩
    obtain ⟨z, hz, hd⟩ := Nat.sInf_mem hne
    rw [hd] at hraw
    refine ⟨z, hz, ?_⟩
    have htri := (Bg.TorusPaths.proof t w x z).2.2.2.2.1 x y z
    have ht : (siteDist x z : ℝ) ≤ 2 * (L ^ (j + 1) : ℕ) + siteDist y z := by
      exact_mod_cast htri.trans (Nat.add_le_add_right (tile_dist hb (by positivity) hxX hy) _)
    have hdz : (siteDist y z : ℝ) ≤ (L ^ (j + 1) : ℕ) / εloc := by
      rw [le_div_iff₀ hloc, mul_comm]
      linarith
    have hside : (0 : ℝ) ≤ (L ^ (j + 1) : ℕ) := by positivity
    have hdiv : ((L ^ (j + 1) : ℕ) : ℝ) ≤ (L ^ (j + 1) : ℕ) / εloc := by
      rw [le_div_iff₀ hloc]
      nlinarith
    have hfactor : (4 * L : ℝ) / εloc * (L ^ j : ℕ) =
        4 * ((L ^ (j + 1) : ℕ) / εloc) := by
      push_cast
      rw [pow_succ]
      ring
    rw [hfactor]
    linarith
  · exact absurd hs (not_lt.mpr hle)

theorem retained_neighbor_bound {L J side t w j : ℕ} (hb : IsScreenBox t w side)
    (hL : 2 ≤ L) {εloc : ℝ}
    (hloc₁ : εloc < 1) {o x : Site t w} {s : Site t w → ℝ}
    (hcap : ∀ z, s z ≤ (L ^ J : ℕ))
    (hlip : ∀ a b, |s a - s b| ≤ εloc * siteDist a b)
    (hx : x ∈ screenBoxRetained (square o side) o L J j s) (z : Site t w)
    (hz : siteDist x z ≤ 1) : s z ≤ (4 * L : ℝ) * (L ^ j : ℕ) := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨hxX, hj, _, hfail⟩ := Finset.mem_filter.mp hx
  rcases hj.eq_or_lt with rfl | hjlt
  · exact (hcap z).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  · obtain ⟨y, hy, hys⟩ := hfail (j + 1) (Finset.mem_Ioc.mpr ⟨by omega, hjlt⟩)
    have paths := Bg.TorusPaths.proof t w x z
    have htri := paths.2.2.2.2.1 z x y
    rw [paths.2.2.2.2.2.2.1 z x] at htri
    have hdist : (siteDist z y : ℝ) ≤ 1 + 2 * (L ^ (j + 1) : ℕ) := by
      exact_mod_cast htri.trans (Nat.add_le_add hz (tile_dist hb (by positivity) hxX hy))
    have hlip' := (abs_le.mp (hlip z y)).2
    have hslow := mul_le_mul_of_nonneg_right hloc₁.le
      (show (0 : ℝ) ≤ siteDist z y by positivity)
    rw [one_mul] at hslow
    have hparent : (1 : ℝ) ≤ (L ^ (j + 1) : ℕ) := by
      exact_mod_cast (show 1 ≤ L ^ (j + 1) from Nat.one_le_pow _ _ (by omega))
    have hfactor : (4 * L : ℝ) * (L ^ j : ℕ) = 4 * (L ^ (j + 1) : ℕ) := by
      push_cast
      rw [pow_succ]
      ring
    rw [hfactor]
    linarith

theorem retained_tile_subset {L J side t w j : ℕ} (hb : IsScreenBox t w side) (hL : 0 < L)
    (hJk : L ^ J ∣ side) {o x : Site t w} {s : Site t w → ℝ}
    (hx : x ∈ screenBoxRetained (square o side) o L J j s) :
    costCell o (L ^ j) x ⊆ screenBoxRetained (square o side) o L J j s := by
  obtain ⟨hxX, hj, hgood, hfail⟩ := Finset.mem_filter.mp hx
  intro y hy
  have hd := (pow_dvd_pow L hj).trans hJk
  have hsame (i : ℕ) (hji : j ≤ i) :
      costCell o (L ^ i) y = costCell o (L ^ i) x :=
    tile_eq_at_member hb (pow_pos hL _) hd (pow_dvd_pow L hji) hxX hy
  refine Finset.mem_filter.mpr ⟨tile_sub hb (pow_pos hL _) hd hxX hy, hj, ?_, fun i hi => ?_⟩
  · rwa [hsame j le_rfl]
  · rw [hsame i (Finset.mem_Ioc.mp hi).1.le]
    exact hfail i hi

theorem retained_covers_iff {L J side t w : ℕ} (hb : IsScreenBox t w side) (hL : 0 < L)
    {o x : Site t w} {s : Site t w → ℝ} (hx : x ∈ square o side) :
    (∃ j ≤ J, x ∈ screenBoxRetained (square o side) o L J j s) ↔ 1 ≤ s x := by
  classical
  constructor
  · rintro ⟨j, _, hj⟩
    have hgood := (Finset.mem_filter.mp hj).2.2.1 x (tile_mem_self hb (pow_pos hL _) hx)
    have hside : (1 : ℝ) ≤ (L ^ j : ℕ) := by
      exact_mod_cast (show 1 ≤ L ^ j from pow_pos hL j)
    exact hside.trans hgood
  · intro hspeed
    let eligible := (Finset.Iic J).filter fun j =>
      ∀ y ∈ costCell o (L ^ j) x, (L ^ j : ℕ) ≤ s y
    have hmem (i : ℕ) : i ∈ eligible ↔ i ≤ J ∧
        ∀ y ∈ costCell o (L ^ i) x, (L ^ i : ℕ) ≤ s y := by
      simp only [eligible, Finset.mem_filter, Finset.mem_Iic]
    have hne : eligible.Nonempty := by
      refine ⟨0, (hmem 0).mpr ⟨Nat.zero_le J, ?_⟩⟩
      simpa [tile_one hb hx] using hspeed
    let j := eligible.max' hne
    obtain ⟨hj, hgood⟩ := (hmem j).mp (Finset.max'_mem eligible hne)
    refine ⟨j, hj, Finset.mem_filter.mpr ⟨hx, hj, hgood, fun i hi => ?_⟩⟩
    obtain ⟨hji, hiJ⟩ := Finset.mem_Ioc.mp hi
    by_contra! hno
    have hiEligible : i ∈ eligible := (hmem i).mpr ⟨hiJ, hno⟩
    exact hji.not_ge (Finset.le_max' eligible i hiEligible)

theorem retained_levels_disjoint {L J t w j k : ℕ}
    (hjk : j ≠ k) (X : Finset (Site t w)) (o : Site t w) (s : Site t w → ℝ) :
    Disjoint (screenBoxRetained X o L J j s) (screenBoxRetained X o L J k s) := by
  have hconflict {i l : ℕ} {x : Site t w} (hil : i < l)
      (hi : x ∈ screenBoxRetained X o L J i s) (hl : x ∈ screenBoxRetained X o L J l s) :
      False := by
    obtain ⟨_, hlJ, hgood, _⟩ := Finset.mem_filter.mp hl
    obtain ⟨y, hy, hslow⟩ :=
      (Finset.mem_filter.mp hi).2.2.2 l (Finset.mem_Ioc.mpr ⟨hil, hlJ⟩)
    exact hslow.not_ge (hgood y hy)
  refine Finset.disjoint_left.mpr fun x hxj hxk => ?_
  rcases lt_or_gt_of_ne hjk with h | h
  · exact hconflict h hxj hxk
  · exact hconflict h hxk hxj

theorem retainedBox (L : ℕ) (hL : 2 ≤ L) (εloc : ℝ) (hloc : 0 < εloc)
    (hloc₁ : εloc < 1) (J side t w : ℕ) (hJk : L ^ J ∣ side)
    (hb : IsScreenBox t w side) (o : Site t w) (E : Finset (Site t w))
    (hEX : E ⊆ square o side) (ε : ℝ) (hε : 0 < ε) (hεloc : ε < εloc) :
    let X := square o side
    let s := screenSpeed (L ^ J) ε εloc E
    (∀ j ≤ J, ∀ x ∈ screenBoxRetained X o L J j s,
      (L ^ j : ℕ) ≤ s x ∧ ∀ y, siteDist x y ≤ 1 → s y ≤ (4 * L : ℝ) * (L ^ j : ℕ)) ∧
    (∀ j < J, ∀ x ∈ screenBoxRetained X o L J j s,
      ∃ y ∈ E, (siteDist x y : ℝ) ≤ (4 * L : ℝ) / εloc * (L ^ j : ℕ)) ∧
    (∀ j ≤ J, ∀ x ∈ screenBoxRetained X o L J j s,
      costCell o (L ^ j) x ⊆ screenBoxRetained X o L J j s) ∧
    (∀ x ∈ X, x ∈ screenSlowSites X s ↔ ¬ ∃ j ≤ J, x ∈ screenBoxRetained X o L J j s) ∧
    ∀ j k, j ≠ k → Disjoint (screenBoxRetained X o L J j s)
      (screenBoxRetained X o L J k s) := by
  intro X s
  have hLp : 0 < L := by omega
  have htop : (1 : ℝ) ≤ (L : ℝ) ^ J := by
    exact_mod_cast (show 1 ≤ L ^ J from pow_pos hLp J)
  have h3 {m : ℕ} (hm : m = 0 ∨ max 3 (side + 2) ≤ m) : m = 0 ∨ 3 ≤ m :=
    hm.imp id fun h => (le_max_left _ _).trans h
  obtain ⟨hcap, _, hlip, _⟩ := ScreenSpeed.proof εloc hloc hloc₁ t w
    (h3 hb.2.1) (h3 hb.2.2) ((L : ℝ) ^ J) ε htop hε hεloc X E hEX
  refine ⟨fun j _ x hx => ?_, fun j hj x hx => retained_near hb hL hloc hloc₁ hε hj hx,
    fun j _ x hx => retained_tile_subset hb hLp hJk hx,
    fun x hx => ?_, fun j k hjk => retained_levels_disjoint hjk X o s⟩
  · have hgood := (Finset.mem_filter.mp hx).2.2.1 x
      (tile_mem_self hb (pow_pos hLp _) (Finset.mem_filter.mp hx).1)
    refine ⟨hgood, retained_neighbor_bound hb hL hloc₁ ?_ hlip hx⟩
    intro z
    simpa only [Nat.cast_pow] using (hcap z).2
  · rw [screenSlowSites, Finset.mem_filter, retained_covers_iff hb hLp hx, not_le]
    exact and_iff_right hx

end SigmaModel.ScreenGridScore
