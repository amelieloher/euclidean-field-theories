module

public import SigmaModel.Proofs.Mass.AngleMoments.Geometry
public import SigmaModel.Proofs.Obs.Initial.SquareWeights

/-! L7363 and L7377–L7379: the two planar angle supports fit in the common patch,
and reduction modulo any admitted period preserves their graph distances. -/

public section

namespace SigmaModel.RangeTests

open CostTuples

/-- The common supports use the actual lifted square coordinates. -/
private theorem coords {ℓ m b : ℕ} {x : Site 0 0}
    (hx : x ∈ massAngleSupport (0, (b : ZMod 0)) (massAngleLong ℓ m) ℓ) :
    ∃ i k : ℕ, i < m * ℓ + ℓ ∧ b ≤ k ∧ k < b + ℓ ∧
      x = ((i : ZMod 0), (k : ZMod 0)) := by
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨i, hi, k, hk, rfl⟩ := mem_square_coords.mp hx
    exact ⟨i, b + k, by omega, by omega, by omega, by simp [squareCorner]⟩
  · obtain ⟨i, hi, k, hk, rfl⟩ := mem_square_coords.mp hx
    exact ⟨m * ℓ + i, b + k, by omega, by omega, by omega,
      by simp [squareCorner, massAngleLong]⟩

private theorem plane_dist (i k i' k' : ℕ) :
    siteDist ((i : ZMod 0), (k : ZMod 0)) ((i' : ZMod 0), (k' : ZMod 0)) =
      ((i : ℤ) - i').natAbs + ((k : ℤ) - k').natAbs := by
  rfl

private theorem coord_nat (i : ℕ) : coordInt (i : ZMod 0) = (i : ℤ) := rfl

private theorem cast_dist {R : ℕ} (i k i' k' : ℕ)
    (hi : ((i : ℤ) - i').natAbs ≤ R / 2) (hk : ((k : ℤ) - k').natAbs ≤ R / 2) :
    siteDist (toTorus R ((i : ZMod 0), (k : ZMod 0)))
        (toTorus R ((i' : ZMod 0), (k' : ZMod 0))) =
      siteDist ((i : ZMod 0), (k : ZMod 0)) ((i' : ZMod 0), (k' : ZMod 0)) := by
  rw [plane_dist]
  simp only [siteDist, toTorus, coord_nat, Int.cast_natCast]
  have he (a b : ℕ) (h : ((a : ℤ) - b).natAbs ≤ R / 2) :
      ((a : ZMod R) - b).valMinAbs.natAbs = ((a : ℤ) - b).natAbs := by
    let d : ℤ := (a : ℤ) - b
    have hd : (d : ZMod R) = (a : ZMod R) - b := by simp [d]
    apply le_antisymm
    · rw [← hd]
      cases R with
      | zero => rfl
      | succ R =>
        apply ZMod.natAbs_min_of_le_div_two (R + 1) _ d (ZMod.coe_valMinAbs _)
        exact ZMod.natAbs_valMinAbs_le _
    · exact ZMod.natAbs_min_of_le_div_two R d _ (hd.trans (ZMod.coe_valMinAbs _).symm) h
  rw [he i i' hi, he k k' hk]

theorem common_geometry {ℓ m : ℕ} (hl : 0 < ℓ) (hm : 1 ≤ m) :
    let S := massAngleSupport (0 : Site 0 0) (massAngleLong ℓ m) ℓ
    let T := massAngleSupport (massAngleAcross (R := 0) ℓ) (massAngleLong ℓ m) ℓ
    S.Nonempty ∧ T.Nonempty ∧
    (∀ x ∈ S, ∀ y ∈ T, ℓ ≤ siteDist x y) ∧
    (∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, siteDist x y ≤ 5 * (m * ℓ)) ∧
    ∀ R : ℕ, 40 * (m * ℓ) ≤ R → ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T,
      siteDist (toTorus R x) (toTorus R y) = siteDist x y := by
  dsimp only
  have hℓm : ℓ ≤ m * ℓ := by
    simpa using Nat.mul_le_mul_right ℓ hm
  have hS {x : Site 0 0} (hx : x ∈
      massAngleSupport (0 : Site 0 0) (massAngleLong ℓ m) ℓ) := coords (b := 0) hx
  have hT {x : Site 0 0} (hx : x ∈
      massAngleSupport (massAngleAcross (R := 0) ℓ) (massAngleLong ℓ m) ℓ) :=
    coords (b := 2 * ℓ) hx
  have hU {x : Site 0 0} (hx : x ∈
      massAngleSupport (0 : Site 0 0) (massAngleLong ℓ m) ℓ ∪
      massAngleSupport (massAngleAcross (R := 0) ℓ) (massAngleLong ℓ m) ℓ) :
      ∃ i k : ℕ, i < 2 * (m * ℓ) ∧ k < 3 * (m * ℓ) ∧
        x = ((i : ZMod 0), (k : ZMod 0)) := by
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨i, k, hi, _, hk, rfl⟩ := hS hx
      exact ⟨i, k, by omega, by omega, rfl⟩
    · obtain ⟨i, k, hi, _, hk, rfl⟩ := hT hx
      exact ⟨i, k, by omega, by omega, rfl⟩
  refine ⟨⟨0, Finset.mem_union_left _
    (mem_square_coords.mpr ⟨0, hl, 0, hl, by rfl⟩)⟩,
    ⟨massAngleAcross ℓ, Finset.mem_union_left _
      (mem_square_coords.mpr ⟨0, hl, 0, hl, by simp [squareCorner]⟩)⟩, ?_, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨i, k, _, _, hk, rfl⟩ := hS hx
    obtain ⟨i', k', _, hk', _, rfl⟩ := hT hy
    rw [plane_dist]
    omega
  · intro x hx y hy
    obtain ⟨i, k, hi, hk, rfl⟩ := hU hx
    obtain ⟨i', k', hi', hk', rfl⟩ := hU hy
    rw [plane_dist]
    omega
  · intro R hR x hx y hy
    obtain ⟨i, k, hi, hk, rfl⟩ := hU hx
    obtain ⟨i', k', hi', hk', rfl⟩ := hU hy
    exact cast_dist i k i' k' (by omega) (by omega)

theorem project_mobSite {R ℓ : ℕ} (o : Site 0 0) (d : MobOffset ℓ) :
    toTorus R (mobSite o d) = mobSite (toTorus R o) d := by
  rw [mobSite, InitialSquare.toTorus_add, mobSite]
  simp [toTorus, coord_nat]

theorem image_support {R ℓ : ℕ} (o v : Site 0 0) :
    massAngleSupport (toTorus R o) (toTorus R v) ℓ =
      (massAngleSupport o v ℓ).image (toTorus R) := by
  have hs (a : Site 0 0) : square (toTorus R a) ℓ = (square a ℓ).image (toTorus R) := by
    ext x
    rw [Finset.mem_image, mem_square_coords]
    constructor
    · rintro ⟨i, hi, k, hk, rfl⟩
      refine ⟨squareCorner a i k, mem_square_coords.mpr ⟨i, hi, k, hk, rfl⟩, ?_⟩
      rw [squareCorner, InitialSquare.toTorus_add, squareCorner]
      simp [toTorus, coord_nat]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi, k, hk, rfl⟩ := mem_square_coords.mp hy
      refine ⟨i, hi, k, hk, ?_⟩
      rw [squareCorner, InitialSquare.toTorus_add, squareCorner]
      simp [toTorus, coord_nat]
  simp only [massAngleSupport, Finset.image_union, ← InitialSquare.toTorus_add, hs]

end SigmaModel.RangeTests


