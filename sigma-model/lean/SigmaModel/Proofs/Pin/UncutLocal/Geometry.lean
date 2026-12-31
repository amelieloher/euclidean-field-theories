module

public import SigmaModel.Proofs.Pin.UncutLocal.ColumnLocal
public import SigmaModel.Statements.Pin.Local

/-! Radius enlargement and fine distances for the common pin patch, L4517–L4522. -/

public section

namespace SigmaModel.PinUncutLocal

open LiftRange LiftUncut Tools

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L}

local notation "s" => Real.log D.strength
local notation "r" => Real.log D.strength ^ 11
local notation "T" => auxFinePeriod D
local notation "U" => auxCoarsePeriod D

theorem fineDist_le_parentDist (h : AuxGeometry D) (x y : Fine D) :
    (T).dist x y ≤ blockRadius D (D.chart.parent x) (D.chart.parent y) + 2 * D.grid.side := by
  let P := D.grid.blockPlace ((U).lift (D.chart.parent x))
  let Q := D.grid.blockPlace ((U).lift (D.chart.parent y))
  have hx : (T).placeDist ((T).sitePlace x) P ≤ D.grid.side :=
    place_near_parent h.lawful T U h.coarse x
  have hy : (T).placeDist ((T).sitePlace y) Q ≤ D.grid.side :=
    place_near_parent h.lawful T U h.coarse y
  have ht := placeDist_triangle T ((T).sitePlace x) P ((T).sitePlace y)
  rw [site_place_dist] at ht
  have ht' := placeDist_triangle T P Q ((T).sitePlace y)
  rw [placeDist_symm T Q ((T).sitePlace y)] at ht'
  have he : (T).placeDist P Q = blockRadius D (D.chart.parent x) (D.chart.parent y) := by
    unfold P Q blockRadius
    rw [block_place_dist h.lawful T U h.coarse, dist_symm]
  linarith

structure RadiusBudget (D : LiftStepData n L) (J : ℕ) : Prop where
  log : 4 ≤ Real.log D.strength
  side : (D.grid.side : ℝ) ≤ Real.log D.strength
  column : correctionRadius D + inverseRadius D ≤ Real.log D.strength ^ 11
  inverse : (2 * (J : ℝ) + 2) * inverseRadius D ≤ Real.log D.strength ^ 11

omit [NeZero L] in
theorem radiusBudget (hs : 4 ≤ s) (hL : (D.grid.side : ℝ) ≤ s)
    (hJ : 4000 * ((D.order : ℝ) + 2) ≤ s) (J : ℕ)
    (hJ' : 4000 * ((J : ℝ) + 2) ≤ s) : RadiusBudget D J := by
  have h := correction_fits D hL hJ
  let D' : LiftStepData n L := {D with order := J}
  have h' := correction_fits D' (show (D'.grid.side : ℝ) ≤ Real.log D'.strength from hL)
    (show 4000 * ((D'.order : ℝ) + 2) ≤ Real.log D'.strength from hJ')
  have hs₀ : 0 ≤ (D.grid.side : ℝ) := by positivity
  refine ⟨hs, hL, by linarith, ?_⟩
  unfold correctionRadius at h'
  change 2 * baseRadius D + (2 * (J : ℝ) + 1) * inverseRadius D +
    inverseRadius D + D.grid.side ≤ r at h'
  linarith [AuxGeometry.radius_nonneg (D := D)]

namespace RadiusBudget

variable {J : ℕ} (h : RadiusBudget D J)

include h in
omit [NeZero L] in
theorem r_nonneg : 0 ≤ r := pow_nonneg (by linarith [h.log]) _

include h in
omit [NeZero L] in
theorem inverse_le : inverseRadius D ≤ r := by
  have hh := h.inverse
  nlinarith [inverseRadius_nonneg D, Nat.cast_nonneg (α := ℝ) J]

include h in
omit [NeZero L] in
theorem cap_fits : 3*r + (2 * (J : ℝ) + 1) * inverseRadius D ≤ 4*r := by
  linarith [h.inverse, inverseRadius_nonneg D]

include h in
omit [NeZero L] in
theorem fine_fits : 10*r + 2 * D.grid.side ≤ s^13 := by
  have hs : 1 ≤ s := by linarith [h.log]
  have hside := h.side.trans (by simpa only [pow_one] using
    (pow_le_pow_right₀ hs (by decide : 1 ≤ 11)))
  have hs2 : (12 : ℝ) ≤ s^2 := by nlinarith [h.log]
  calc
    _ ≤ 12*r := by linarith
    _ ≤ s^2*r := mul_le_mul_of_nonneg_right hs2 h.r_nonneg
    _ = _ := by ring

include h in
theorem diameter_fits (hg : AuxGeometry D) (S : PinSource (Coarse D) n)
    (hs : sourceSpan D S ≤ 2*r) (x y : Fine D)
    (hx : blockRadius D (sourceAnchor S) (D.chart.parent x) ≤ 4*r)
    (hy : blockRadius D (sourceAnchor S) (D.chart.parent y) ≤ 4*r) :
    D.pinDiameter S x y ≤ s^13 := by
  have ht := radius_triangle D (D.chart.parent x) (sourceAnchor S) (D.chart.parent y)
  rw [radius_symm D (D.chart.parent x) (sourceAnchor S)] at ht
  have hf := fineDist_le_parentDist hg x y
  have hxy : (T).dist x y ≤ s^13 := by linarith [h.fine_fits, h.r_nonneg]
  have hd (z : Fine D) (Y : Coarse D)
      (hz : blockRadius D (sourceAnchor S) (D.chart.parent z) ≤ 4*r)
      (hY : blockRadius D (sourceAnchor S) Y ≤ 2*r) :
      (liftAux L D.strength).liftParentDist D.grid 0 z Y ≤ s^13 := by
    have ht := radius_triangle D Y (sourceAnchor S) (D.chart.parent z)
    rw [radius_symm D Y (sourceAnchor S)] at ht
    linarith [hg.parentDist_le_radius Y z, h.fine_fits, h.r_nonneg,
      Nat.cast_nonneg (α := ℝ) D.grid.side]
  rcases S with a | ⟨a,b⟩
  · change max ((T).dist x y) (max ((liftAux L D.strength).liftParentDist D.grid 0 x a.1)
      ((liftAux L D.strength).liftParentDist D.grid 0 y a.1)) ≤ s^13
    have ha : blockRadius D a.1 a.1 ≤ 2*r := by rw [radius_self]; linarith [h.r_nonneg]
    exact max_le hxy (max_le (hd x a.1 hx ha) (hd y a.1 hy ha))
  · have ha : blockRadius D a.1 a.1 ≤ 2*r := by rw [radius_self]; linarith [h.r_nonneg]
    change blockRadius D a.1 b.1 ≤ 2*r at hs
    have hb : (L : ℝ) * (U).dist a.1 b.1 ≤ s^13 := by
      have he : blockRadius D a.1 b.1 = (L : ℝ) * (U).dist a.1 b.1 := by
        unfold blockRadius
        rw [hg.side, dist_symm]
      rw [he] at hs
      linarith [h.fine_fits, h.r_nonneg, Nat.cast_nonneg (α := ℝ) D.grid.side]
    unfold LiftStepData.pinDiameter
    exact max_le (max_le hxy (max_le (max_le (hd x a.1 hx ha) (hd y a.1 hy ha))
      (max_le (hd x b.1 hx hs) (hd y b.1 hy hs)))) hb

include h in
theorem read_fine (hg : AuxGeometry D) (Y : Coarse D) (x y : Fine D)
    (hx : blockRadius D Y (D.chart.parent x) ≤ 4*r)
    (hy : blockRadius D Y (D.chart.parent y) ≤ 4*r) :
    (T).dist x y ≤ s^13 := by
  have ht := radius_triangle D (D.chart.parent x) Y (D.chart.parent y)
  rw [radius_symm D (D.chart.parent x) Y] at ht
  linarith [fineDist_le_parentDist hg x y, h.fine_fits, h.r_nonneg]

include h in
theorem read_parent (hg : AuxGeometry D) (Y W : Coarse D) (x : Fine D)
    (hx : blockRadius D Y (D.chart.parent x) ≤ 4*r)
    (hW : blockRadius D Y W ≤ 4*r + inverseRadius D) :
    (liftAux L D.strength).liftParentDist D.grid 0 x W ≤ s^13 := by
  have ht := radius_triangle D W Y (D.chart.parent x)
  rw [radius_symm D W Y] at ht
  linarith [hg.parentDist_le_radius W x, h.fine_fits, h.inverse_le, h.r_nonneg,
    Nat.cast_nonneg (α := ℝ) D.grid.side]

end RadiusBudget
end SigmaModel.PinUncutLocal

