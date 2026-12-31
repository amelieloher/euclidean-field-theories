module

public import SigmaModel.Statements.Screen.Pair
public import SigmaModel.Proofs.Screen.GridScore.Retained
public import SigmaModel.Proofs.Screen.Interior.Geometry
public import SigmaModel.Proofs.Screen.HoleLabel.Geometry
public import SigmaModel.Proofs.Screen.Amplitude.Geometry
public import SigmaModel.Proofs.Cluster.Routing.ArcSupport
import Mathlib.Tactic.FinCases

/-! Geometry of the separated pair localizations, L5918–L5924. -/

public section

namespace SigmaModel.ScreenPairWedge

open ScreenRouting FormCalc

variable {t w : ℕ}

/-- Tiling data used at both the localization and the subdivision scales. -/
structure TileFamily (X : Finset (Site t w)) (ell : ℕ)
    (T : Finset (Finset (Site t w))) where
  anchor : T → Site t w
  square_eq : ∀ D : T, D.val = square (anchor D) ell
  anchor_mem : ∀ D : T, anchor D ∈ D.val
  sub : ∀ D : T, D.val ⊆ X
  card_eq : ∀ D : T, D.val.card = ell * ell
  disjoint : ∀ D E : T, D ≠ E → Disjoint D.val E.val
  diameter : ∀ D : T, ∀ x ∈ D.val, siteMaxDist (anchor D) x ≤ 2 * ell

noncomputable def tileFamily {S ell : ℕ} (hboxS : IsScreenBox t w S)
    (a : Site t w) (he : 0 < ell) (hd : ell ∣ S) :
    TileFamily (square a S) ell (screenTiles (square a S) a ell) := by
  classical
  let X := square a S
  let T := screenTiles X a ell
  have hex (D : T) : ∃ b, D.val = costCell a ell b ∧ b ∈ X := by
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp D.property
    exact ⟨b, he.symm, hb⟩
  choose b hb hx using hex
  have hsub (D : T) : D.val ⊆ X := by
    rw [hb]
    exact ScreenGridScore.tile_sub hboxS he hd (hx D)
  have hs : ell ≤ S := Nat.le_of_dvd hboxS.1 hd
  have hbox : IsScreenBox t w ell :=
    ⟨he, hboxS.2.1.imp_right (by omega), hboxS.2.2.imp_right (by omega)⟩
  let c (D : T) : Site t w :=
    a + (((((b D).1 - a.1).val / ell * ell : ℕ) : ZMod t),
      ((((b D).2 - a.2).val / ell * ell : ℕ) : ZMod w))
  have hsq (D : T) : D.val = square (c D) ell := hb D
  have hmem (D : T) : c D ∈ D.val := by
    rw [hsq]
    exact ScreenGridScore.mem_sq.mpr ⟨0, he, 0, he, by simp⟩
  refine ⟨c, hsq, hmem, hsub, fun D => hsq D ▸ ScreenInterior.square_card hbox (c D),
    ?_, ?_⟩
  · intro D E hDE
    refine Finset.disjoint_left.mpr fun z hz hz' => hDE (Subtype.ext ?_)
    have h₁ := ScreenGridScore.tile_eq_at_member hboxS he hd (dvd_refl ell) (hx D)
      (hb D ▸ hz)
    have h₂ := ScreenGridScore.tile_eq_at_member hboxS he hd (dvd_refl ell) (hx E)
      (hb E ▸ hz')
    exact (hb D).trans (h₁.symm.trans (h₂.trans (hb E).symm))
  · intro D x hDx
    have h₁ := ScreenGridScore.tile_eq_at_member hboxS he hd (dvd_refl ell) (hx D)
      (hb D ▸ hmem D)
    have h₂ := ScreenGridScore.tile_dist hboxS he (hsub D (hmem D))
      (h₁.symm ▸ (hb D ▸ hDx))
    exact (maxDist_le_dist _ _).trans h₂

/-- Subdivision of a tile into its aligned subtiles. -/
theorem subdivide {S ell s : ℕ} (hb : IsScreenBox t w S) {a : Site t w}
    (he : 0 < ell) (hs : 0 < s) (hd : ell ∣ S) (hds : s ∣ ell)
    {D : Finset (Site t w)} (hD : D ∈ screenTiles (square a S) a ell) :
    ∃ F : Finset (Finset (Site t w)),
      (∀ E ∈ F, ∃ b ∈ E, E = square b s ∧ E ⊆ D) ∧
      (↑F : Set (Finset (Site t w))).PairwiseDisjoint id ∧ F.biUnion id = D := by
  classical
  obtain ⟨hU, hclosed⟩ := ScreenAmplitude.selected_union hb he hd
    (show {D} ⊆ screenTiles (square a S) a ell from Finset.singleton_subset_iff.mpr hD)
  simp only [Finset.singleton_biUnion, id_eq] at hU hclosed
  obtain ⟨hF, hdis, hcover⟩ :=
    ScreenAmplitude.selected_cell_properties hb hs he hd hds hU hclosed
  refine ⟨_, ?_, hdis, hcover⟩
  intro E hE
  obtain ⟨b, _, hEq, hbE, hED⟩ := hF E hE
  exact ⟨b, hbE, hEq, hED⟩

open MeasureTheory

noncomputable section

variable {X : Finset (Site t w)} {ell : ℕ} {T : Finset (Finset (Site t w))}

/-- A cutoff equal to one throughout the tile, tapering to zero at distance three widths. -/
@[expose] def tileCutoff (F : TileFamily X ell T) (D : T) (x : Site t w) : ℝ :=
  min 1 (max 0 (3 - (siteMaxDist (F.anchor D) x : ℝ) / ell))

theorem tileCutoff_range (F : TileFamily X ell T) (D : T) (x : Site t w) :
    0 ≤ tileCutoff F D x ∧ tileCutoff F D x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

theorem tileCutoff_one (F : TileFamily X ell T) (he : 0 < ell)
    (D : T) {x : Site t w} (hx : x ∈ D.val) : tileCutoff F D x = 1 := by
  have h : (siteMaxDist (F.anchor D) x : ℝ) ≤ 2 * ell := by
    exact_mod_cast F.diameter D x hx
  have h' : (siteMaxDist (F.anchor D) x : ℝ) / ell ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).2
    exact h
  unfold tileCutoff
  apply min_eq_left
  exact le_max_of_le_right (by linarith)

theorem tileCutoff_near (F : TileFamily X ell T) (he : 0 < ell)
    (D : T) {x : Site t w} (hx : tileCutoff F D x ≠ 0) :
    siteMaxDist (F.anchor D) x ≤ 3 * ell := by
  by_contra! h
  have h' : (3 : ℝ) < (siteMaxDist (F.anchor D) x : ℝ) / ell := by
    apply (lt_div_iff₀ (by positivity)).2
    exact_mod_cast h
  exact hx (by simp [tileCutoff, max_eq_left (sub_nonpos.mpr h'.le)])

theorem tileCutoff_diff (F : TileFamily X ell T) (he : 0 < ell)
    (D : T) {x y : Site t w} (hxy : siteDist x y = 1) :
    |tileCutoff F D x - tileCutoff F D y| ≤ 1 / ell := by
  let f : ℝ → ℝ := fun z => min 1 (max 0 z)
  have hf : LipschitzWith 1 f :=
    ((LipschitzWith.id (α := ℝ)).const_max 0).const_min 1
  have h₁ := (maxDist_triangle (F.anchor D) x y).trans
    (Nat.add_le_add_left ((maxDist_le_dist x y).trans hxy.le) _)
  have hyx : siteMaxDist y x ≤ 1 := by
    rw [maxDist_comm y x]
    exact (maxDist_le_dist x y).trans hxy.le
  have h₂ := (maxDist_triangle (F.anchor D) y x).trans (Nat.add_le_add_left hyx _)
  have hd₁ : (siteMaxDist (F.anchor D) y : ℝ) ≤ siteMaxDist (F.anchor D) x + 1 := by
    exact_mod_cast h₁
  have hd₂ : (siteMaxDist (F.anchor D) x : ℝ) ≤ siteMaxDist (F.anchor D) y + 1 := by
    exact_mod_cast h₂
  refine (hf.dist_le_mul _ _).trans ?_
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rw [show (3 - (siteMaxDist (F.anchor D) x : ℝ) / ell) -
      (3 - (siteMaxDist (F.anchor D) y : ℝ) / ell) =
      ((siteMaxDist (F.anchor D) y : ℝ) - siteMaxDist (F.anchor D) x) / ell by ring,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < ell)]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)

@[expose] def enlargement (F : TileFamily X ell T) (D : T) : Finset (Site t w) :=
  screenBall X (F.anchor D) (3 * ell)

theorem enlargement_sub (F : TileFamily X ell T) (D : T) :
    enlargement F D ⊆ X := Finset.filter_subset _ _

theorem tile_sub_enlargement (F : TileFamily X ell T) (D : T) :
    D.val ⊆ enlargement F D := by
  intro x hx
  refine Finset.mem_filter.mpr ⟨F.sub D hx, ?_⟩
  have h := F.diameter D x hx
  exact_mod_cast (h.trans (by omega : 2 * ell ≤ 3 * ell))

theorem cutoffs_disjoint (F : TileFamily X ell T) (he : 0 < ell)
    (D E : T) (hsep : 10 * ell ≤ siteMaxDist (F.anchor D) (F.anchor E)) :
    Disjoint (enlargement F D) (enlargement F E) ∧
      (∀ x ∈ enlargement F D, ∀ y ∈ enlargement F E, 1 < siteMaxDist x y) := by
  have h (x) (hx : x ∈ enlargement F D) (y) (hy : y ∈ enlargement F E) :
      1 < siteMaxDist x y := by
    have h₁ : siteMaxDist (F.anchor D) x ≤ 3 * ell := by
      exact_mod_cast (Finset.mem_filter.mp hx).2
    have h₂ : siteMaxDist y (F.anchor E) ≤ 3 * ell := by
      rw [maxDist_comm]
      exact_mod_cast (Finset.mem_filter.mp hy).2
    have h₃ := maxDist_triangle (F.anchor D) x (F.anchor E)
    have h₄ := maxDist_triangle x y (F.anchor E)
    omega
  refine ⟨Finset.disjoint_left.mpr fun x hx hy => ?_, h⟩
  have hh := h x hx x hy
  simp [siteMaxDist] at hh

/-- Bounded overlap by comparing the area of disjoint tiles in a ball. -/
theorem tileCutoff_count (F : TileFamily X ell T) (he : 0 < ell) (x : Site t w) :
    (Finset.univ.filter fun D : T => tileCutoff F D x ≠ 0).card ≤ 225 := by
  classical
  let U := Finset.univ.filter fun D : T => tileCutoff F D x ≠ 0
  have hsub : U.biUnion Subtype.val ⊆ screenBall X x (5 * ell) := by
    intro z hz
    obtain ⟨D, hD, hzD⟩ := Finset.mem_biUnion.mp hz
    refine Finset.mem_filter.mpr ⟨F.sub D hzD, ?_⟩
    have h₁ := tileCutoff_near F he D (Finset.mem_filter.mp hD).2
    rw [maxDist_comm] at h₁
    exact_mod_cast (show siteMaxDist x z ≤ 5 * ell from by
      have h₂ := maxDist_triangle x (F.anchor D) z
      have h₃ := F.diameter D z hzD
      omega)
  have hcard : (U.biUnion Subtype.val).card = U.card * (ell * ell) := by
    rw [Finset.card_biUnion (fun a _ b _ hab => F.disjoint a b hab)]
    simp [F.card_eq, Finset.sum_const]
  have h₁ := Finset.card_le_card hsub
  have h₂ := ScreenHoleLabelEnergy.ball_card_le X x (r := (5 * ell : ℝ))
    (by
      have hh : (1 : ℝ) ≤ ell := by exact_mod_cast he
      linarith)
  rw [hcard] at h₁
  have h₃ : (U.card : ℝ) * ((ell : ℝ) * ell) ≤ 9 * (5 * ell) ^ 2 :=
    (by exact_mod_cast h₁ : (U.card : ℝ) * ((ell : ℝ) * ell) ≤ _).trans h₂
  have h₄ : (U.card : ℝ) ≤ 225 := by
    apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < (ell : ℝ) * ell)).mp
    linarith only [h₃]
  exact_mod_cast h₄

theorem tileCutoff_sum_sq (F : TileFamily X ell T) (he : 0 < ell) (x : Site t w) :
    ∑ D : T, tileCutoff F D x ^ 2 ≤ 225 := by
  classical
  let U := Finset.univ.filter fun D : T => tileCutoff F D x ≠ 0
  have hsum : ∑ D : T, tileCutoff F D x ^ 2 = ∑ D ∈ U, tileCutoff F D x ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro D _ hD
    have hz : tileCutoff F D x = 0 := by simpa [U] using hD
    simp [hz]
  rw [hsum]
  calc
    _ ≤ ∑ _D ∈ U, (1 : ℝ) := Finset.sum_le_sum fun D _ =>
      (pow_le_pow_left₀ (tileCutoff_range F D x).1 (tileCutoff_range F D x).2 2).trans_eq
        (one_pow _)
    _ ≤ 225 := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast
      tileCutoff_count F he x

theorem tileCutoff_sum_diff (F : TileFamily X ell T) (he : 0 < ell)
    {x y : Site t w} (hxy : siteDist x y = 1) :
    ∑ D : T, (tileCutoff F D x - tileCutoff F D y) ^ 2 ≤ 450 * (1 / ell : ℝ) ^ 2 := by
  classical
  let U := Finset.univ.filter fun D : T => tileCutoff F D x ≠ 0
  let V := Finset.univ.filter fun D : T => tileCutoff F D y ≠ 0
  have hcard : (U ∪ V).card ≤ 450 :=
    (Finset.card_union_le U V).trans
      (Nat.add_le_add (tileCutoff_count F he x) (tileCutoff_count F he y))
  have hsum : ∑ D : T, (tileCutoff F D x - tileCutoff F D y) ^ 2 =
      ∑ D ∈ U ∪ V, (tileCutoff F D x - tileCutoff F D y) ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro D _ hD
    have hx : tileCutoff F D x = 0 := by simpa [U, V] using (not_or.mp
      (show ¬ (D ∈ U ∨ D ∈ V) by simpa only [Finset.mem_union] using hD)).1
    have hy : tileCutoff F D y = 0 := by simpa [U, V] using (not_or.mp
      (show ¬ (D ∈ U ∨ D ∈ V) by simpa only [Finset.mem_union] using hD)).2
    simp [hx, hy]
  rw [hsum]
  calc
    _ ≤ ∑ _D ∈ U ∪ V, (1 / ell : ℝ) ^ 2 := Finset.sum_le_sum fun D _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (tileCutoff_diff F he D hxy) 2
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)

end

end SigmaModel.ScreenPairWedge


