module
public import SigmaModel.Proofs.Screen.Interior.Geometry
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
public import SigmaModel.Proofs.Screen.CommTwo.Counting
public import SigmaModel.Statements.Cluster.Profile

/-! The support of the discarded score and lattice layers (L6024–L6070).
The square-chart calculations adapt sigma-model, `Proofs/Screen/Interior/Geometry.lean`. -/

public section
open scoped ENat
namespace SigmaModel.ScreenDecrease

open Bg PathGeometry ScreenInterior FormCalc

variable {t w : ℕ}

private def chart (a : Site t w) (i j : ℕ) : Site t w :=
  a + ((i : ZMod t), (j : ZMod w))

private theorem mem_chart {S : ℕ} {a x : Site t w} :
    x ∈ square a S ↔ ∃ i < S, ∃ j < S, x = chart a i j := by
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact ⟨i, j, ⟨hi, hj⟩, rfl⟩

theorem square_siteDist_le {s : ℕ} {a x y : Site t w}
    (hx : x ∈ square a s) (hy : y ∈ square a s) : siteDist x y ≤ 2*s := by
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_chart.mp hx
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_chart.mp hy
  apply (dist_le_of_reduce _ _ ![(u : ℤ) - i, (v : ℤ) - j] ?_).trans
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h₁ : ((u : ℤ) - i).natAbs ≤ s := by omega
    have h₂ : ((v : ℤ) - j).natAbs ≤ s := by omega
    omega
  · apply Prod.ext <;>
      simp [Bg.reduceSite, chart, add_sub_add_left_eq_sub, Int.cast_sub]

private theorem chart_val {p S i : ℕ} (hp : p = 0 ∨ max 3 (S + 2) ≤ p) (hi : i ≤ S) :
    ((i : ZMod p)).val = i := by
  rcases hp with rfl | hp
  · exact Int.natAbs_natCast i
  · exact ZMod.val_natCast_of_lt (by omega)

theorem square_exterior_nonempty {S : ℕ} (hb : IsScreenBox t w S) (a : Site t w) :
    ∃ x, x ∉ square a S := by
  refine ⟨chart a S 0, ?_⟩
  intro hx
  obtain ⟨i, hi, j, hj, he⟩ := mem_chart.mp hx
  have e := congrArg (fun x : Site t w => (x.1 - a.1).val) he
  have h' : S = i := by
    simpa [chart, chart_val hb.2.1 (le_refl S), chart_val hb.2.1 hi.le] using e
  omega

theorem outside_inf_le {X : Finset (Site t w)} (x : Site t w) {y : Site t w}
    (hy : y ∉ X) : sInf {m : ℕ | ∃ z ∉ X, m = siteDist x z} ≤ siteDist x y :=
  Nat.sInf_le ⟨y,hy,rfl⟩

theorem boundaryDist_triangle {X : Finset (Site t w)} (hX : ∃ x, x ∉ X) (x y : Site t w) :
    (sInf {m : ℕ | ∃ z ∉ X, m = siteDist x z}) ≤
      siteDist x y + (sInf {m : ℕ | ∃ z ∉ X, m = siteDist y z}) := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨z, hz, he⟩ := Nat.sInf_mem
    (s := {m : ℕ | ∃ z ∉ X, m = siteDist y z}) ⟨siteDist y a,a,ha,rfl⟩
  rw [he]
  exact (outside_inf_le x hz).trans (dist_triangle x y z)

open Classical in
/-- The unretained sites lie in the exterior strip of the announced width. -/
theorem bad_site_margin {S r : ℕ} (hb : IsScreenBox t w S) (a : Site t w)
    (hr : 0 < r) (v : ℝ) (x : square a S)
    (hx : x.val ∉ ((screenTiles (square a S) a r).filter
      (fun D => ∀ y ∈ D, ∀ z ∉ square a S, 4*v+10 ≤ siteDist y z)).biUnion id) :
    ((sInf {m : ℕ | ∃ z ∉ square a S, m = siteDist x z} : ℕ) : ℝ) ≤ 4*v+10+2*r := by
  classical
  obtain ⟨D, hD, hxD⟩ := Finset.mem_biUnion.mp (all_tiles_cover hb a hr x.property)
  have hn : ¬ (∀ y ∈ D, ∀ z ∉ square a S, 4*v+10 ≤ siteDist y z) := by
    intro h
    exact hx (Finset.mem_biUnion.mpr ⟨D, Finset.mem_filter.mpr ⟨hD,h⟩,hxD⟩)
  push Not at hn
  obtain ⟨y,hy,z,hz,hyz⟩ := hn
  obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hD
  have hxy : siteDist x y ≤ 2*r := square_siteDist_le hxD hy
  have hd := (outside_inf_le x.val hz).trans (dist_triangle x.val y z)
  have hd' : ((sInf {m : ℕ | ∃ z ∉ square a S, m = siteDist x z} : ℕ) : ℝ) ≤
      siteDist x y + siteDist y z := by
    exact_mod_cast hd
  have hxy' : (siteDist x y : ℝ) ≤ 2*r := by exact_mod_cast hxy
  linarith

/-- Distance layers measured from the exterior strip of thickness h. -/
noncomputable def boundaryLayer (X : Finset (Site t w)) (h : ℝ) (x : X) : ℕ∞ :=
  ((sInf {m : ℕ | ∃ z ∉ X, m = siteDist x z}) - ⌊h⌋₊ : ℕ)

theorem boundaryLayer_step {X : Finset (Site t w)} (hX : ∃ x, x ∉ X)
    (h : ℝ) (x y : X) (hxy : bondCount Subtype.val x y ≠ 0) :
    boundaryLayer X h x ≤ boundaryLayer X h y + 1 := by
  have hd := boundaryDist_triangle hX x.val y.val
  have hb := boxBond_dist hxy
  have hle : (sInf {m : ℕ | ∃ z ∉ X, m = siteDist x z}) - ⌊h⌋₊ ≤
      (sInf {m : ℕ | ∃ z ∉ X, m = siteDist y z}) - ⌊h⌋₊ + 1 := by omega
  unfold boundaryLayer
  exact_mod_cast hle

theorem layer_zero {X : Finset (Site t w)} {h : ℝ} (x : X)
    (hx : ((sInf {m : ℕ | ∃ z ∉ X, m = siteDist x z} : ℕ) : ℝ) ≤ h) : boundaryLayer X h x = 0 := by
  unfold boundaryLayer
  rw [Nat.sub_eq_zero_of_le ((Nat.le_floor_iff (le_trans (Nat.cast_nonneg _) hx)).mpr hx),
    Nat.cast_zero]

theorem cutoff_zero_before_layer {X : Finset (Site t w)} {h : ℝ} (hh : 0 < h) (x : X)
    (hx : ¬ (⌊h⌋₊ : ℕ∞) ≤ boundaryLayer X h x) : screenInteriorCutoff X h x = 0 := by
  have hn : ¬ ⌊h⌋₊ ≤ (sInf {m : ℕ | ∃ z ∉ X, m = siteDist x z}) - ⌊h⌋₊ := by
    intro ht
    apply hx
    unfold boundaryLayer
    exact_mod_cast ht
  have hd : (sInf {m : ℕ | ∃ z ∉ X, m = siteDist x z}) ≤ 2 * ⌊h⌋₊ := by omega
  have hd' : ((sInf {m : ℕ | ∃ z ∉ X, m = siteDist x z} : ℕ) : ℝ) ≤ 2*h := by
    have hd'' : ((sInf {m : ℕ | ∃ z ∉ X, m = siteDist x z} : ℕ) : ℝ) ≤
        2 * (⌊h⌋₊ : ℝ) := by exact_mod_cast hd
    linarith [Nat.floor_le hh.le]
  unfold screenInteriorCutoff
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd') hh.le),
    min_eq_right zero_le_one]

end SigmaModel.ScreenDecrease
