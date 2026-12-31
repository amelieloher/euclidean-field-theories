module

public import SigmaModel.Proofs.Screen.CommTwo.Chart
public import SigmaModel.Proofs.Cluster.Geometry.Speed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! ScreenRetainedBox, L5827–L5835 and L5871–L5886.
Adapted from an earlier retained-box proof in sigma-model. -/

public section

namespace SigmaModel

open ScreenCommTwo

private theorem retained_near {L J k t w j : ℕ} (hb : IsScreenBox t w (L ^ k)) (hL : 2 ≤ L)
    {εloc ε : ℝ} (hloc : 0 < εloc) (hloc₁ : εloc < 1) (hε : 0 < ε)
    {E : Finset (Site t w)} {o x : Site t w} (hj : j < J)
    (hx : x ∈ screenBoxRetained (square o (L ^ k)) o L J j (screenSpeed (L ^ J) ε εloc E)) :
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

private theorem retained_neighbor_bound {L J k t w j : ℕ} (hb : IsScreenBox t w (L ^ k))
    (hL : 2 ≤ L) {εloc : ℝ}
    (hloc₁ : εloc < 1) {o x : Site t w} {s : Site t w → ℝ}
    (hcap : ∀ z, s z ≤ (L ^ J : ℕ))
    (hlip : ∀ a b, |s a - s b| ≤ εloc * siteDist a b)
    (hx : x ∈ screenBoxRetained (square o (L ^ k)) o L J j s) (z : Site t w)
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

private theorem retained_tile_subset {L J k t w j : ℕ} (hb : IsScreenBox t w (L ^ k)) (hL : 0 < L)
    (hJk : J ≤ k) {o x : Site t w} {s : Site t w → ℝ}
    (hx : x ∈ screenBoxRetained (square o (L ^ k)) o L J j s) :
    costCell o (L ^ j) x ⊆ screenBoxRetained (square o (L ^ k)) o L J j s := by
  obtain ⟨hxX, hj, hgood, hfail⟩ := Finset.mem_filter.mp hx
  intro y hy
  have hd := pow_dvd_pow L (hj.trans hJk)
  have hsame (i : ℕ) (hji : j ≤ i) :
      costCell o (L ^ i) y = costCell o (L ^ i) x :=
    tile_eq_at_member hb (pow_pos hL _) hd (pow_dvd_pow L hji) hxX hy
  refine Finset.mem_filter.mpr ⟨tile_sub hb (pow_pos hL _) hd hxX hy, hj, ?_, fun i hi => ?_⟩
  · rwa [hsame j le_rfl]
  · rw [hsame i (Finset.mem_Ioc.mp hi).1.le]
    exact hfail i hi

private theorem retained_covers_iff {L J k t w : ℕ} (hb : IsScreenBox t w (L ^ k)) (hL : 0 < L)
    {o x : Site t w} {s : Site t w → ℝ} (hx : x ∈ square o (L ^ k)) :
    (∃ j ≤ J, x ∈ screenBoxRetained (square o (L ^ k)) o L J j s) ↔ 1 ≤ s x := by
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

private theorem retained_levels_disjoint {L J t w j k : ℕ}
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

theorem ScreenRetainedBox.proof : ScreenRetainedBox.Stmt := by
  intro L hL
  have hLp : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLp
  refine ⟨4 * L, by positivity, ?_⟩
  intro εloc hloc hloc₁ J k t w hJk hb o E X hEX ε hε hεloc s
  have htop : (1 : ℝ) ≤ (L : ℝ) ^ J := by
    exact_mod_cast (show 1 ≤ L ^ J from pow_pos hLp J)
  have h3 {m : ℕ} (hm : m = 0 ∨ max 3 (L ^ k + 2) ≤ m) : m = 0 ∨ 3 ≤ m :=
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

end SigmaModel
