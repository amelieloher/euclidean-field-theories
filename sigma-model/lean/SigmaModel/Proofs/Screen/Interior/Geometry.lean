module

public import SigmaModel.Defs.Screen.Profiles
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Geometry for ScreenInterior

The boundary distance and cutoff of L6015, and the tiled strip of L6019.
-/

public section

namespace SigmaModel.ScreenInterior

open Bg.PathGeometry

private def chart {t w : ℕ} (a : Site t w) (i j : ℕ) : Site t w :=
  a + ((i : ZMod t), (j : ZMod w))

private theorem mem_chart {t w S : ℕ} {a x : Site t w} :
    x ∈ square a S ↔ ∃ i < S, ∃ j < S, x = chart a i j := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

private theorem chart_val {p S i : ℕ} (hp : p = 0 ∨ max 3 (S + 2) ≤ p) (hi : i ≤ S) :
    ((i : ZMod p)).val = i := by
  rcases hp with rfl | hp
  · exact Int.natAbs_natCast i
  · exact ZMod.val_natCast_of_lt (by omega)

private theorem chart_inj {t w S i j u v : ℕ} (hb : IsScreenBox t w S) (a : Site t w)
    (hi : i ≤ S) (hj : j ≤ S) (hu : u ≤ S) (hv : v ≤ S)
    (he : chart a i j = chart a u v) : i = u ∧ j = v := by
  have e₁ := congrArg (fun x : Site t w => (x.1 - a.1).val) he
  have e₂ := congrArg (fun x : Site t w => (x.2 - a.2).val) he
  exact ⟨by simpa [chart, chart_val hb.2.1 hi, chart_val hb.2.1 hu] using e₁,
    by simpa [chart, chart_val hb.2.2 hj, chart_val hb.2.2 hv] using e₂⟩

private theorem outside_square {t w S : ℕ} (hb : IsScreenBox t w S) (a : Site t w) :
    chart a S 0 ∉ square a S := by
  intro hx
  obtain ⟨i, hi, j, hj, he⟩ := mem_chart.mp hx
  have hi' := (chart_inj hb a le_rfl (Nat.zero_le _) hi.le hj.le he).1
  omega

/-- Distance in the lattice graph to the complement of the box. -/
noncomputable def boundaryDist {t w : ℕ} (X : Finset (Site t w)) (x : Site t w) : ℕ :=
  sInf {m : ℕ | ∃ y ∉ X, m = siteDist x y}

theorem boundaryDist_le {t w : ℕ} {X : Finset (Site t w)} (x : Site t w)
    {y : Site t w} (hy : y ∉ X) : boundaryDist X x ≤ siteDist x y :=
  Nat.sInf_le (s := {m | ∃ z ∉ X, m = siteDist x z}) ⟨y, hy, rfl⟩

private theorem boundaryDist_attained {t w S : ℕ} (hb : IsScreenBox t w S)
    (a x : Site t w) : ∃ y ∉ square a S, boundaryDist (square a S) x = siteDist x y :=
  Nat.sInf_mem (s := {m | ∃ y ∉ square a S, m = siteDist x y})
    ⟨siteDist x (chart a S 0), chart a S 0, outside_square hb a, rfl⟩

private theorem boundaryDist_triangle {t w S : ℕ} (hb : IsScreenBox t w S)
    (a x y : Site t w) :
    boundaryDist (square a S) x ≤ siteDist x y + boundaryDist (square a S) y := by
  obtain ⟨z, hz, he⟩ := boundaryDist_attained hb a y
  rw [he]
  exact (boundaryDist_le x hz).trans (dist_triangle x y z)

theorem cutoff_range {t w : ℕ} (X : Finset (Site t w)) (h : ℝ) (x : Site t w) :
    0 ≤ screenInteriorCutoff X h x ∧ screenInteriorCutoff X h x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem cutoff_edge {t w S : ℕ} (hb : IsScreenBox t w S) (a x y : Site t w)
    {h : ℝ} (hh : 0 < h) (hxy : siteDist x y ≤ 1) :
    |screenInteriorCutoff (square a S) h x - screenInteriorCutoff (square a S) h y| ≤ 1 / h := by
  let f : ℝ → ℝ := fun s => min 1 (max 0 s)
  have hf : LipschitzWith 1 f :=
    ((LipschitzWith.id (α := ℝ)).const_max 0).const_min 1
  have hx := (boundaryDist_triangle hb a x y).trans (Nat.add_le_add_right hxy _)
  have hy := (boundaryDist_triangle hb a y x).trans
    (Nat.add_le_add_right (dist_comm x y ▸ hxy) _)
  have hx' : (boundaryDist (square a S) x : ℝ) ≤
      1 + (boundaryDist (square a S) y : ℝ) := by exact_mod_cast hx
  have hy' : (boundaryDist (square a S) y : ℝ) ≤
      1 + (boundaryDist (square a S) x : ℝ) := by exact_mod_cast hy
  have he := hf.dist_le_mul
    (((boundaryDist (square a S) x : ℝ) - 2 * h) / h)
    (((boundaryDist (square a S) y : ℝ) - 2 * h) / h)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at he
  refine he.trans ?_
  rw [← sub_div, abs_div, abs_of_pos hh]
  apply div_le_div_of_nonneg_right ?_ hh.le
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem cutoff_zero_of_boundary {t w : ℕ} {X : Finset (Site t w)}
    {h : ℝ} (hh : 1 ≤ h) {x y : Site t w} (hy : y ∉ X) (hxy : siteDist x y ≤ 1) :
    screenInteriorCutoff X h x = 0 := by
  have he : (boundaryDist X x : ℝ) ≤ 1 := by
    exact_mod_cast (boundaryDist_le x hy).trans hxy
  have hn : ((boundaryDist X x : ℝ) - 2 * h) / h ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  change min 1 (max 0 (((boundaryDist X x : ℝ) - 2 * h) / h)) = 0
  rw [max_eq_left hn, min_eq_right zero_le_one]

theorem square_card {t w S : ℕ} (hb : IsScreenBox t w S) (a : Site t w) :
    (square a S).card = S * S := by
  rw [square, Finset.card_image_iff.mpr ?_, Finset.card_product, Finset.card_range]
  intro ij hij uv huv he
  rcases ij with ⟨i, j⟩
  rcases uv with ⟨u, v⟩
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range] at hij huv
  have h := chart_inj hb a hij.1.le hij.2.le huv.1.le huv.2.le he
  exact Prod.ext h.1 h.2

private theorem tile_mem {t w r S : ℕ} (hb : IsScreenBox t w S) {a x : Site t w}
    (hr : 0 < r) (hx : x ∈ square a S) :
    x ∈ costCell a r x := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_chart.mp hx
  have h₁ : ((chart a i j).1 - a.1).val = i := by
    simp [chart, chart_val hb.2.1 hi.le]
  have h₂ : ((chart a i j).2 - a.2).val = j := by
    simp [chart, chart_val hb.2.2 hj.le]
  unfold costCell
  rw [h₁, h₂]
  apply mem_chart.mpr
  refine ⟨i % r, Nat.mod_lt _ hr, j % r, Nat.mod_lt _ hr, ?_⟩
  simp only [chart, add_assoc, Prod.mk_add_mk, ← Nat.cast_add, Nat.div_add_mod']

theorem all_tiles_cover {t w r S : ℕ} (hb : IsScreenBox t w S) (a : Site t w) (hr : 0 < r)
    {x : Site t w} (hx : x ∈ square a S) :
    x ∈ (screenTiles (square a S) a r).biUnion id :=
  Finset.mem_biUnion.mpr ⟨costCell a r x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
    tile_mem hb hr hx⟩

private theorem tile_dist {t w r : ℕ} {a z x y : Site t w}
    (hx : x ∈ costCell a r z) (hy : y ∈ costCell a r z) : siteDist x y ≤ 2 * r := by
  unfold costCell at hx hy
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_chart.mp hx
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_chart.mp hy
  apply (dist_le_of_reduce _ _ ![(u : ℤ) - i, (v : ℤ) - j] ?_).trans
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h₁ : ((u : ℤ) - i).natAbs ≤ r := by omega
    have h₂ : ((v : ℤ) - j).natAbs ≤ r := by omega
    omega
  · apply Prod.ext <;>
      simp [Bg.reduceSite, chart, add_sub_add_left_eq_sub, Int.cast_sub]

private theorem chart_margin {t w S i j d : ℕ} (a : Site t w)
    (hi : d ≤ i) (hj : d ≤ j) (hi' : i + d < S) (hj' : j + d < S)
    {y : Site t w} (hy : siteDist (chart a i j) y ≤ d) :
    y ∈ square a S := by
  let x := chart a i j
  let u := Bg.centeredSite (y - x) 0
  let v := Bg.centeredSite (y - x) 1
  have hu : u.natAbs ≤ d := centered_coord_small x y d hy 0
  have hv : v.natAbs ≤ d := centered_coord_small x y d hy 1
  have hu₀ : 0 ≤ (i : ℤ) + u := by omega
  have hv₀ : 0 ≤ (j : ℤ) + v := by omega
  have huc := Int.toNat_of_nonneg hu₀
  have hvc := Int.toNat_of_nonneg hv₀
  refine mem_chart.mpr ⟨((i : ℤ) + u).toNat, by omega,
    ((j : ℤ) + v).toNat, by omega, ?_⟩
  have hcast₁ : (((i : ℤ) + u).toNat : ZMod t) = (i : ZMod t) + (u : ZMod t) := by
    rw [← Int.cast_natCast, huc, Int.cast_add, Int.cast_natCast]
  have hcast₂ : (((j : ℤ) + v).toNat : ZMod w) = (j : ZMod w) + (v : ZMod w) := by
    rw [← Int.cast_natCast, hvc, Int.cast_add, Int.cast_natCast]
  rw [chart, hcast₁, hcast₂]
  have he : ((u : ZMod t), (v : ZMod w)) = y - x := reduce_centered (y - x)
  have he' : a + ((i : ZMod t) + u, (j : ZMod w) + v) =
      x + ((u : ZMod t), (v : ZMod w)) := by
    simp only [x, chart, add_assoc, Prod.mk_add_mk]
  rw [he', he]
  abel

private def edgeIndices (S d : ℕ) : Finset ℕ :=
  Finset.range d ∪ (Finset.range d).image (fun i => S - 1 - i)

private theorem edgeIndices_card (S d : ℕ) : (edgeIndices S d).card ≤ 2 * d := by
  unfold edgeIndices
  exact (Finset.card_union_le _ _).trans (by
    have h := Finset.card_image_le (s := Finset.range d) (f := fun i => S - 1 - i)
    simp only [Finset.card_range] at h ⊢
    omega)

private theorem off_edgeIndices {S d i : ℕ} (hi : i < S) (he : i ∉ edgeIndices S d) :
    d ≤ i ∧ i + d < S := by
  have h₁ : i ∉ Finset.range d := fun h => he (Finset.mem_union_left _ h)
  have h₂ : S - 1 - i ∉ Finset.range d := by
    intro h
    exact he (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨S - 1 - i, h, by omega⟩))
  simp only [Finset.mem_range, not_lt] at h₁ h₂
  omega

private theorem strip_card {t w S : ℕ} (a : Site t w) (d : ℕ) (X : Finset (Site t w))
    (hX : X ⊆ square a S) (hd : ∀ x ∈ X, ∃ y ∉ square a S, siteDist x y ≤ d) :
    X.card ≤ 4 * d * S := by
  let F := (edgeIndices S d ×ˢ Finset.range S) ∪ (Finset.range S ×ˢ edgeIndices S d)
  let f : ℕ × ℕ → Site t w := fun ij => chart a ij.1 ij.2
  have hsub : X ⊆ F.image f := by
    intro x hx
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_chart.mp (hX hx)
    refine Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩
    by_cases hi' : i ∈ edgeIndices S d
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hi', Finset.mem_range.mpr hj⟩)
    by_cases hj' : j ∈ edgeIndices S d
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, hj'⟩)
    obtain ⟨y, hy, hxy⟩ := hd _ hx
    exact (hy (chart_margin a (off_edgeIndices hi hi').1 (off_edgeIndices hj hj').1
      (off_edgeIndices hi hi').2 (off_edgeIndices hj hj').2 hxy)).elim
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  unfold F
  refine (Finset.card_union_le _ _).trans ?_
  simp only [Finset.card_product, Finset.card_range]
  have h := Nat.mul_le_mul_right S (edgeIndices_card S d)
  rw [Nat.mul_comm S (edgeIndices S d).card, show 4 * d * S =
    (2 * d) * S + (2 * d) * S by ring]
  exact Nat.add_le_add h h

open Classical in
/-- Tiles containing a label on which the boundary cutoff differs from one. -/
noncomputable def stripTiles {t w : ℕ} (X : Finset (Site t w)) (a : Site t w)
    (r : ℕ) (h : ℝ) : Finset (Finset (Site t w)) :=
  (screenTiles X a r).filter fun D => ∃ x ∈ D, screenInteriorCutoff X h x ≠ 1

open Classical in
theorem stripTiles_spec {t w S r : ℕ} (hb : IsScreenBox t w S) (a : Site t w)
    (hr : 0 < r) {h : ℝ} (hrh : (r : ℝ) ≤ h) :
    let X := square a S
    let T := stripTiles X a r h
    T ⊆ screenTiles X a r ∧
      (∀ x ∈ X, x ∉ T.biUnion id → (1 - screenInteriorCutoff X h x) = 0) ∧
      ((T.biUnion id ∩ X).card : ℝ) ≤ 24 * h * S := by
  let X := square a S
  let T := stripTiles X a r h
  have hh : 1 ≤ h := (by exact_mod_cast hr : (1 : ℝ) ≤ r).trans hrh
  have hhp : 0 < h := by linarith
  refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx hnot
    rw [sub_eq_zero]
    symm
    by_contra he
    apply hnot
    exact Finset.mem_biUnion.mpr ⟨costCell a r x, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, x, tile_mem hb hr hx, he⟩, tile_mem hb hr hx⟩
  · let d := ⌈5 * h⌉₊
    have hends : ∀ x ∈ T.biUnion id ∩ X, ∃ y ∉ X, siteDist x y ≤ d := by
      intro x hx
      obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hx).1
      obtain ⟨hDX, z, hzD, hz⟩ := Finset.mem_filter.mp hD
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hDX
      obtain ⟨y, hy, he⟩ := boundaryDist_attained hb a z
      have hclose : (siteDist z y : ℝ) < 3 * h := by
        by_contra! hfar
        have hcut : 1 ≤ ((boundaryDist X z : ℝ) - 2 * h) / h :=
          (le_div_iff₀ hhp).2 (by rw [he]; linarith)
        apply hz
        change min 1 (max 0 (((boundaryDist X z : ℝ) - 2 * h) / h)) = 1
        exact min_eq_left (hcut.trans (le_max_right _ _))
      refine ⟨y, hy, ?_⟩
      have hnear : (siteDist x z : ℝ) ≤ 2 * r := by exact_mod_cast tile_dist hxD hzD
      have htri : (siteDist x y : ℝ) ≤ siteDist x z + siteDist z y := by
        exact_mod_cast dist_triangle x z y
      have hd := Nat.le_ceil (5 * h)
      exact_mod_cast (show (siteDist x y : ℝ) ≤ d by linarith)
    have hcardN := strip_card a d (T.biUnion id ∩ X) Finset.inter_subset_right hends
    have hcard : ((T.biUnion id ∩ X).card : ℝ) ≤ 4 * (d : ℝ) * S := by exact_mod_cast hcardN
    have hd : (d : ℝ) ≤ 6 * h := by
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ 5 * h by positivity)
      linarith
    calc
      _ ≤ 4 * (d : ℝ) * S := hcard
      _ ≤ 24 * h * S := by
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num :
          (0 : ℝ) ≤ 4)) (Nat.cast_nonneg S)
        linarith

theorem boxBond_symm {t w : ℕ} {X : Finset (Site t w)} (x y : X) :
    FormCalc.bondCount Subtype.val x y = FormCalc.bondCount Subtype.val y x :=
  Finset.sum_congr rfl fun _ _ => add_comm _ _

theorem boxBond_nonneg {t w : ℕ} {X : Finset (Site t w)} (x y : X) :
    0 ≤ FormCalc.bondCount Subtype.val x y := by
  unfold FormCalc.bondCount
  exact Finset.sum_nonneg fun _ _ => add_nonneg (by split <;> norm_num) (by split <;> norm_num)

theorem boxBond_row {t w : ℕ} {X : Finset (Site t w)} (x : X) :
    ∑ y : X, FormCalc.bondCount Subtype.val x y ≤ 4 := by
  classical
  have step_sum (z : Site t w) : (∑ y : X, if y.val = z then (1 : ℝ) else 0) ≤ 1 := by
    by_cases hz : z ∈ X
    · rw [Finset.sum_eq_single (⟨z, hz⟩ : X)]
      · simp
      · intro y _ hy
        rw [ite_eq_right (fun he => hy (Subtype.ext he))]
      · simp
    · have hy (y : X) : y.val ≠ z := fun he => hz (he ▸ y.property)
      simp [hy]
  unfold FormCalc.bondCount
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin 2, (2 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.sum_add_distrib, show (2 : ℝ) = 1 + 1 by norm_num]
      apply add_le_add (step_sum _)
      have he (y : X) : x.val = y.val + step t w i ↔ y.val = x.val - step t w i :=
        (sub_eq_iff_eq_add.symm).trans eq_comm
      simp only [he]
      exact step_sum (x.val - step t w i)
    _ = 4 := by norm_num

theorem boxBond_dist {t w : ℕ} {X : Finset (Site t w)} {x y : X}
    (hc : FormCalc.bondCount Subtype.val x y ≠ 0) :
    siteDist x.val y.val ≤ 1 := by
  classical
  have he : ∃ i : Fin 2, y.val = x.val + step t w i ∨ x.val = y.val + step t w i := by
    by_contra! hn
    apply hc
    simp [FormCalc.bondCount, (hn _).1, (hn _).2]
  obtain ⟨i, hi | hi⟩ := he
  · exact hi ▸ dist_step_le (x.val, i)
  · rw [dist_comm]
    exact hi ▸ dist_step_le (y.val, i)

theorem exteriorField_zero {n t w : ℕ} {X : Finset (Site t w)} {h : ℝ} (hh : 1 ≤ h)
    (η : Config (Site t w) n) (x : X) (hx : screenInteriorCutoff X h x ≠ 0) :
    Bg.exteriorField X η x = 0 := by
  have hp (i : Fin 2) : (x : Site t w) + step t w i ∈ X :=
    by_contradiction fun ho => hx (cutoff_zero_of_boundary hh ho (dist_step_le (x.val, i)))
  have hm (i : Fin 2) : (x : Site t w) - step t w i ∈ X := by
    by_contra ho
    apply hx (cutoff_zero_of_boundary hh ho ?_)
    rw [dist_comm]
    simpa only [sub_add_cancel] using dist_step_le (x.val - step t w i, i)
  simp [Bg.exteriorField, hp, hm]

end SigmaModel.ScreenInterior
