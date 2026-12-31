module

public import SigmaModel.Statements.Cluster.Geometry
import SigmaModel.Proofs.Bg.Lattice.Paths.TorusPaths
import SigmaModel.Proofs.Cluster.Geometry.Speed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Retained tiles

`ScreenRetained` formalizes the subdivision in L5827 and L5835 and the
placement of tiles near the slowing set in L5871–L5886 and L6098–L6109.


-/

public section

namespace SigmaModel

private def tileOrigin {n : ℕ} (m : ℕ) (z : ZMod n) : ZMod n :=
  ((z.valMinAbs / (m : ℤ) * (m : ℤ) : ℤ) : ZMod n)

private theorem tileOrigin_intCast {n m : ℕ} (hmn : m ∣ n) (a : ℤ) :
    tileOrigin m (a : ZMod n) = ((a / (m : ℤ) * (m : ℤ) : ℤ) : ZMod n) := by
  let b := (a : ZMod n).valMinAbs
  have hcast : (b : ZMod n) = (a : ZMod n) := ZMod.coe_valMinAbs _
  have hmod : b % (m : ℤ) = a % (m : ℤ) :=
    Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hmn)
      ((ZMod.intCast_eq_intCast_iff b a n).mp hcast)
  have hquot (z : ℤ) : z / (m : ℤ) * (m : ℤ) = z - z % (m : ℤ) := by
    linarith [Int.mul_ediv_add_emod z m, mul_comm (z / (m : ℤ)) (m : ℤ)]
  change ((b / (m : ℤ) * (m : ℤ) : ℤ) : ZMod n) = _
  rw [hquot b, hquot a, Int.cast_sub, Int.cast_sub, hcast, hmod]

private theorem ediv_aligned_offset {ℓ m k : ℕ} (hℓ : 0 < ℓ) (hℓm : ℓ ∣ m)
    (hk : k < ℓ) (a : ℤ) :
    (a / (ℓ : ℤ) * (ℓ : ℤ) + (k : ℤ)) / (m : ℤ) = a / (m : ℤ) := by
  obtain ⟨d, rfl⟩ := hℓm
  have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have hk' : (k : ℤ) < ℓ := by exact_mod_cast hk
  have hquot : (a / (ℓ : ℤ) * (ℓ : ℤ) + (k : ℤ)) / (ℓ : ℤ) = a / (ℓ : ℤ) := by
    rw [mul_comm (a / (ℓ : ℤ)), Int.mul_add_ediv_left _ _ hℓ'.ne',
      Int.ediv_eq_zero_of_lt (by positivity) hk', add_zero]
  simp only [Nat.cast_mul, ← Int.ediv_ediv_of_nonneg hℓ'.le, hquot]

private theorem tileOrigin_add_offset {n ℓ m k : ℕ} (hℓ : 0 < ℓ) (hℓm : ℓ ∣ m)
    (hmn : m ∣ n) (hk : k < ℓ) (z : ZMod n) :
    tileOrigin m (tileOrigin ℓ z + (k : ZMod n)) = tileOrigin m z := by
  let a := z.valMinAbs
  have hrepr : tileOrigin ℓ z + (k : ZMod n) =
      ((a / (ℓ : ℤ) * (ℓ : ℤ) + (k : ℤ) : ℤ) : ZMod n) := by
    rw [Int.cast_add, Int.cast_natCast]
    rfl
  rw [hrepr, tileOrigin_intCast hmn, ediv_aligned_offset hℓ hℓm hk]
  rfl

private theorem tile_eq_at_member {t w ℓ m : ℕ} (o : Site t w) (hℓ : 0 < ℓ)
    (hℓm : ℓ ∣ m) (hmt : m ∣ t) (hmw : m ∣ w)
    {x y : Site t w} (hy : y ∈ screenTile o ℓ x) :
    screenTile o m y = screenTile o m x := by
  simp only [screenTile, square, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hy
  obtain ⟨⟨k, l⟩, ⟨hk, hl⟩, hy⟩ := hy
  have h₁ : y.1 - o.1 = tileOrigin ℓ (x.1 - o.1) + (k : ZMod t) := by
    rw [← hy]
    change o.1 + tileOrigin ℓ (x.1 - o.1) + (k : ZMod t) - o.1 = _
    abel
  have h₂ : y.2 - o.2 = tileOrigin ℓ (x.2 - o.2) + (l : ZMod w) := by
    rw [← hy]
    change o.2 + tileOrigin ℓ (x.2 - o.2) + (l : ZMod w) - o.2 = _
    abel
  change square (o + (tileOrigin m (y.1 - o.1), tileOrigin m (y.2 - o.2))) m = _
  rw [h₁, h₂, tileOrigin_add_offset hℓ hℓm hmt hk, tileOrigin_add_offset hℓ hℓm hmw hl]
  rfl

private theorem tileOrigin_add_remainder {n ℓ : ℕ} (hℓ : 0 < ℓ) (z : ZMod n) :
    tileOrigin ℓ z + ((z.valMinAbs % (ℓ : ℤ)).toNat : ZMod n) = z := by
  have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have hrem := Int.emod_nonneg z.valMinAbs hℓ'.ne'
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hrem]
  unfold tileOrigin
  rw [← Int.cast_add, mul_comm, Int.mul_ediv_add_emod, ZMod.coe_valMinAbs]

private theorem tile_mem_self {t w ℓ : ℕ} (o x : Site t w) (hℓ : 0 < ℓ) :
    x ∈ screenTile o ℓ x := by
  have hℓ' : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  let p := (x.1 - o.1).valMinAbs
  let q := (x.2 - o.2).valMinAbs
  let k := (p % (ℓ : ℤ)).toNat
  let l := (q % (ℓ : ℤ)).toNat
  have hlt (a : ℤ) : (a % (ℓ : ℤ)).toNat < ℓ := by
    have h := Int.emod_lt_of_pos a hℓ'
    rw [← Int.toNat_of_nonneg (Int.emod_nonneg a hℓ'.ne')] at h
    exact_mod_cast h
  simp only [screenTile, square, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  refine ⟨(k, l), ⟨hlt p, hlt q⟩, Prod.ext ?_ ?_⟩
  · change o.1 + tileOrigin ℓ (x.1 - o.1) + (k : ZMod t) = x.1
    rw [add_assoc, tileOrigin_add_remainder hℓ]
    abel
  · change o.2 + tileOrigin ℓ (x.2 - o.2) + (l : ZMod w) = x.2
    rw [add_assoc, tileOrigin_add_remainder hℓ]
    abel

private theorem tile_one {t w : ℕ} (o x : Site t w) : screenTile o 1 x = {x} := by
  have square_one (a : Site t w) : square a 1 = {a} := by
    simp [square, Finset.range_one]
  have hx := tile_mem_self o x Nat.one_pos
  unfold screenTile at hx ⊢
  rw [square_one] at hx ⊢
  simp only [Finset.mem_singleton] at hx
  rw [← hx]

private theorem tile_dist {t w : ℕ} (o : Site t w) {ℓ : ℕ} (hl : 0 < ℓ) (x y : Site t w)
    (hy : y ∈ screenTile o ℓ x) : siteDist x y ≤ 2 * ℓ := by
  have dist := (Bg.TorusPaths.proof t w x y).2.2.2.2.2.2.2.1
  have hl' : (0 : ℤ) < ℓ := by exact_mod_cast hl
  simp only [screenTile, square, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hy
  obtain ⟨⟨k, l⟩, ⟨hk, hm⟩, rfl⟩ := hy
  let p := (x.1 - o.1).valMinAbs
  let q := (x.2 - o.2).valMinAbs
  have ep : ((p : ℤ) : ZMod t) = x.1 - o.1 := ZMod.coe_valMinAbs _
  have eq : ((q : ℤ) : ZMod w) = x.2 - o.2 := ZMod.coe_valMinAbs _
  have hp1 := Int.emod_nonneg p hl'.ne'
  have hp2 := Int.emod_lt_of_pos p hl'
  have hp3 := Int.mul_ediv_add_emod p ℓ
  have hq1 := Int.emod_nonneg q hl'.ne'
  have hq2 := Int.emod_lt_of_pos q hl'
  have hq3 := Int.mul_ediv_add_emod q ℓ
  refine (dist ![(k : ℤ) - p % ℓ, (l : ℤ) - q % ℓ] ?_).trans ?_
  · have h1 : ((p % ℓ : ℤ) : ZMod t) = x.1 - o.1 - ((p / ℓ * ℓ : ℤ) : ZMod t) := by
      rw [← ep, ← Int.cast_sub]
      congr 1
      linarith [mul_comm (ℓ : ℤ) (p / ℓ)]
    have h2 : ((q % ℓ : ℤ) : ZMod w) = x.2 - o.2 - ((q / ℓ * ℓ : ℤ) : ZMod w) := by
      rw [← eq, ← Int.cast_sub]
      congr 1
      linarith [mul_comm (ℓ : ℤ) (q / ℓ)]
    refine Prod.ext ?_ ?_
    · change (((k : ℤ) - p % ℓ : ℤ) : ZMod t) =
        o.1 + ((p / ℓ * ℓ : ℤ) : ZMod t) + (k : ZMod t) - x.1
      rw [Int.cast_sub, h1, Int.cast_natCast]
      abel
    · change (((l : ℤ) - q % ℓ : ℤ) : ZMod w) =
        o.2 + ((q / ℓ * ℓ : ℤ) : ZMod w) + (l : ZMod w) - x.2
      rw [Int.cast_sub, h2, Int.cast_natCast]
      abel
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

private theorem retained_near {L J t w j : ℕ} (hL : 2 ≤ L) {εloc ε : ℝ}
    (hloc : 0 < εloc) (hloc₁ : εloc < 1) (hε : 0 < ε)
    {X E : Finset (Site t w)} {o x : Site t w} (hj : j < J)
    (hx : x ∈ screenRetained X o L J j (screenSpeed (L ^ J) ε εloc E)) :
    ∃ z ∈ E, (siteDist x z : ℝ) ≤ (4 * L : ℝ) / εloc * (L ^ j : ℕ) := by
  classical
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
      exact_mod_cast htri.trans (Nat.add_le_add_right (tile_dist o (by positivity) x y hy) _)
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

private theorem retained_neighbor_bound {L J t w j : ℕ} (hL : 2 ≤ L) {εloc : ℝ}
    (hloc₁ : εloc < 1) {X : Finset (Site t w)} {o x : Site t w} {s : Site t w → ℝ}
    (hcap : ∀ z, s z ≤ (L ^ J : ℕ))
    (hlip : ∀ a b, |s a - s b| ≤ εloc * siteDist a b)
    (hx : x ∈ screenRetained X o L J j s) (z : Site t w) (hz : siteDist x z ≤ 1) :
    s z ≤ (4 * L : ℝ) * (L ^ j : ℕ) := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  obtain ⟨_, hj, _, hfail⟩ := Finset.mem_filter.mp hx
  rcases hj.eq_or_lt with rfl | hjlt
  · exact (hcap z).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  · obtain ⟨y, hy, hys⟩ := hfail (j + 1) (Finset.mem_Ioc.mpr ⟨by omega, hjlt⟩)
    have paths := Bg.TorusPaths.proof t w x z
    have htri := paths.2.2.2.2.1 z x y
    rw [paths.2.2.2.2.2.2.1 z x] at htri
    have hdist : (siteDist z y : ℝ) ≤ 1 + 2 * (L ^ (j + 1) : ℕ) := by
      exact_mod_cast htri.trans (Nat.add_le_add hz (tile_dist o (by positivity) x y hy))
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

private theorem retained_tile_subset {L J t w j : ℕ} (hL : 0 < L)
    (ht : L ^ J ∣ t) (hw : L ^ J ∣ w) {X : Finset (Site t w)} {o x : Site t w}
    {s : Site t w → ℝ} (hX : ∀ a ∈ X, screenTile o (L ^ J) a ⊆ X)
    (hx : x ∈ screenRetained X o L J j s) :
    screenTile o (L ^ j) x ⊆ screenRetained X o L J j s := by
  obtain ⟨hxX, hj, hgood, hfail⟩ := Finset.mem_filter.mp hx
  intro y hy
  have hsame (i : ℕ) (hji : j ≤ i) (hiJ : i ≤ J) :
      screenTile o (L ^ i) y = screenTile o (L ^ i) x :=
    tile_eq_at_member o (pow_pos hL _) (pow_dvd_pow L hji)
      ((pow_dvd_pow L hiJ).trans ht) ((pow_dvd_pow L hiJ).trans hw) hy
  have hyX : y ∈ X := by
    apply hX x hxX
    rw [← hsame J hj le_rfl]
    exact tile_mem_self o y (pow_pos hL _)
  refine Finset.mem_filter.mpr ⟨hyX, hj, ?_, fun i hi => ?_⟩
  · rwa [hsame j le_rfl hj]
  · obtain ⟨hji, hiJ⟩ := Finset.mem_Ioc.mp hi
    rw [hsame i hji.le hiJ]
    exact hfail i hi

private theorem retained_covers_iff {L J t w : ℕ} (hL : 0 < L)
    {X : Finset (Site t w)} {o x : Site t w} {s : Site t w → ℝ} (hx : x ∈ X) :
    (∃ j ≤ J, x ∈ screenRetained X o L J j s) ↔ 1 ≤ s x := by
  classical
  constructor
  · rintro ⟨j, _, hj⟩
    have hgood := (Finset.mem_filter.mp hj).2.2.1 x (tile_mem_self o x (pow_pos hL _))
    have hside : (1 : ℝ) ≤ (L ^ j : ℕ) := by
      exact_mod_cast (show 1 ≤ L ^ j from pow_pos hL j)
    exact hside.trans hgood
  · intro hspeed
    let eligible := (Finset.Iic J).filter fun j =>
      ∀ y ∈ screenTile o (L ^ j) x, (L ^ j : ℕ) ≤ s y
    have hmem (i : ℕ) : i ∈ eligible ↔ i ≤ J ∧
        ∀ y ∈ screenTile o (L ^ i) x, (L ^ i : ℕ) ≤ s y := by
      simp only [eligible, Finset.mem_filter, Finset.mem_Iic]
    have hne : eligible.Nonempty := by
      refine ⟨0, (hmem 0).mpr ⟨Nat.zero_le J, ?_⟩⟩
      simpa [tile_one] using hspeed
    let j := eligible.max' hne
    obtain ⟨hj, hgood⟩ := (hmem j).mp (Finset.max'_mem eligible hne)
    refine ⟨j, hj, Finset.mem_filter.mpr ⟨hx, hj, hgood, fun i hi => ?_⟩⟩
    obtain ⟨hji, hiJ⟩ := Finset.mem_Ioc.mp hi
    by_contra! hno
    have hiEligible : i ∈ eligible := (hmem i).mpr ⟨hiJ, hno⟩
    exact hji.not_ge (Finset.le_max' eligible i hiEligible)

private theorem retained_levels_disjoint {L J t w j k : ℕ}
    (hjk : j ≠ k) (X : Finset (Site t w)) (o : Site t w) (s : Site t w → ℝ) :
    Disjoint (screenRetained X o L J j s) (screenRetained X o L J k s) := by
  have hconflict {i l : ℕ} {x : Site t w} (hil : i < l)
      (hi : x ∈ screenRetained X o L J i s) (hl : x ∈ screenRetained X o L J l s) :
      False := by
    obtain ⟨_, hlJ, hgood, _⟩ := Finset.mem_filter.mp hl
    obtain ⟨y, hy, hslow⟩ :=
      (Finset.mem_filter.mp hi).2.2.2 l (Finset.mem_Ioc.mpr ⟨hil, hlJ⟩)
    exact hslow.not_ge (hgood y hy)
  refine Finset.disjoint_left.mpr fun x hxj hxk => ?_
  rcases lt_or_gt_of_ne hjk with h | h
  · exact hconflict h hxj hxk
  · exact hconflict h hxk hxj

theorem ScreenRetained.proof : ScreenRetained.Stmt := by
  intro L hL
  have hLp : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLp
  refine ⟨4 * L, by positivity, ?_⟩
  intro εloc hloc hloc₁ J t w ht hw X E o hEX hX ε hε hεloc s
  have htop : (1 : ℝ) ≤ (L : ℝ) ^ J := by
    exact_mod_cast (show 1 ≤ L ^ J from pow_pos hLp J)
  have hperiod {m : ℕ} (hm : m = 0 ∨ 3 ≤ m ∧ L ^ J ∣ m) : L ^ J ∣ m := by
    rcases hm with rfl | h
    · exact dvd_zero _
    · exact h.2
  obtain ⟨hcap, _, hlip, _⟩ := ScreenSpeed.proof εloc hloc hloc₁ t w
    (ht.imp id And.left) (hw.imp id And.left) ((L : ℝ) ^ J) ε htop hε hεloc X E hEX
  refine ⟨fun j _ x hx => ?_, fun j hj x hx => retained_near hL hloc hloc₁ hε hj hx,
    fun j _ x hx => retained_tile_subset hLp (hperiod ht) (hperiod hw) hX hx,
    fun x hx => ?_, fun j k hjk => retained_levels_disjoint hjk X o s⟩
  · have hgood := (Finset.mem_filter.mp hx).2.2.1 x (tile_mem_self o x (pow_pos hLp _))
    refine ⟨hgood, retained_neighbor_bound hL hloc₁ ?_ hlip hx⟩
    intro z
    simpa only [Nat.cast_pow] using (hcap z).2
  · rw [screenSlowSites, Finset.mem_filter, retained_covers_iff hLp hx, not_le]
    exact and_iff_right hx

end SigmaModel
