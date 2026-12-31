module

public import SigmaModel.Defs.Range.Tests
public import SigmaModel.Proofs.Point.Limit.Geometry

/-! Geometry of the opposite unit bonds, P2:L6360–6374. -/

public section

namespace SigmaModel.RangeBonds

private theorem coord_dist {R : ℕ} (hR : 3 ≤ R) (i j : ℤ)
    (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) :
    ((i : ZMod R) - (j : ZMod R)).valMinAbs.natAbs = (i - j).natAbs := by
  rw [← Int.cast_sub, Bg.PathGeometry.centered_cast]
  right
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> constructor <;> omega

theorem bond_plane_dist (x : Site 0 0) (hx : x ∈ ({0, step 0 0 1} : Finset _))
    (y : Site 0 0) (hy : y ∈ ({step 0 0 0, step 0 0 0 + step 0 0 1} : Finset _)) :
    1 ≤ siteDist x y := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

private theorem coords_square (x : Site 0 0)
    (hx : x ∈ ({0, step 0 0 1} ∪ {step 0 0 0, step 0 0 0 + step 0 0 1} : Finset _)) :
    (coordInt x.1 = 0 ∨ coordInt x.1 = 1) ∧ (coordInt x.2 = 0 ∨ coordInt x.2 = 1) := by
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with (rfl | rfl) | (rfl | rfl) <;> decide

theorem bond_plane_diam (x : Site 0 0)
    (hx : x ∈ ({0, step 0 0 1} ∪ {step 0 0 0, step 0 0 0 + step 0 0 1} : Finset _))
    (y : Site 0 0)
    (hy : y ∈ ({0, step 0 0 1} ∪ {step 0 0 0, step 0 0 0 + step 0 0 1} : Finset _)) :
    siteDist x y ≤ 2 := by
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with (rfl | rfl) | (rfl | rfl) <;>
    rcases hy with (rfl | rfl) | (rfl | rfl) <;> decide

theorem bond_dist_project {R : ℕ} (hR : 3 ≤ R) (x : Site 0 0)
    (hx : x ∈ ({0, step 0 0 1} ∪ {step 0 0 0, step 0 0 0 + step 0 0 1} : Finset _))
    (y : Site 0 0)
    (hy : y ∈ ({0, step 0 0 1} ∪ {step 0 0 0, step 0 0 0 + step 0 0 1} : Finset _)) :
    siteDist (toTorus R x) (toTorus R y) = siteDist x y := by
  obtain ⟨hx₁, hx₂⟩ := coords_square x hx
  obtain ⟨hy₁, hy₂⟩ := coords_square y hy
  unfold siteDist toTorus
  rw [coord_dist hR _ _ hx₁ hy₁, coord_dist hR _ _ hx₂ hy₂]
  rfl

theorem project_origin (R : ℕ) : toTorus R (0 : Site 0 0) = 0 := by
  change (((0 : ℤ) : ZMod R), ((0 : ℤ) : ZMod R)) = (0, 0)
  simp

theorem project_bondF (R : ℕ) :
    ({0, step 0 0 1} : Finset (Site 0 0)).image (toTorus R) = {0, step R R 1} := by
  simp [Finset.image_insert, PointLimit.toTorus_step, project_origin]

theorem project_bondG (R : ℕ) :
    ({step 0 0 0, step 0 0 0 + step 0 0 1} : Finset (Site 0 0)).image (toTorus R) =
      {step R R 0, step R R 0 + step R R 1} := by
  simp [Finset.image_insert, PointLimit.toTorus_step, PointLimit.toTorus_add]

theorem rangeLength_bond_bounds (n : ℕ) {β z C₀ : ℝ} (hβ : 0 < β)
    (hC : 2 ≤ C₀) (hr : 1 ≤ rBeta n β) (hz : β / C₀ ^ 2 ≤ z) (hz' : z ≤ β) :
    1 / 2 ≤ rangeLength n β z ∧ rangeLength n β z ≤ C₀ := by
  have hCpos : 0 < C₀ := by linarith
  have hz0 : 0 ≤ z := (by positivity : 0 ≤ β / C₀ ^ 2).trans hz
  unfold rangeLength
  rw [show (-2 : ℤ) = -(2 : ℤ) by decide, zpow_neg, zpow_ofNat]
  have hrpos : 0 < rBeta n β := zero_lt_one.trans_le hr
  let w := (rBeta n β ^ 2)⁻¹ + z / β
  have hw : 0 < w := add_pos_of_pos_of_nonneg (by positivity) (div_nonneg hz0 hβ.le)
  have hw1 : w ≤ 2 := by
    have hh : (rBeta n β ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hr)
    have hh' := (div_le_one hβ).2 hz'
    dsimp [w]
    linarith
  have hw2 : C₀⁻¹ ^ 2 ≤ w := by
    have h := (div_le_div_of_nonneg_right hz hβ.le)
    have he : β / C₀ ^ 2 / β = C₀⁻¹ ^ 2 := by field_simp
    rw [he] at h
    exact h.trans (le_add_of_nonneg_left (by positivity))
  have hroot : 0 < √w := Real.sqrt_pos.2 hw
  have hroot2 : √w ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
  have hrootC : C₀⁻¹ ≤ √w := Real.le_sqrt_of_sq_le hw2
  change 1 / 2 ≤ (√w)⁻¹ ∧ (√w)⁻¹ ≤ C₀
  constructor
  · rw [one_div]
    exact (inv_le_inv₀ (by norm_num : 0 < (2 : ℝ)) hroot).2 hroot2
  · exact (inv_le_comm₀ hroot hCpos).2 hrootC

end SigmaModel.RangeBonds
