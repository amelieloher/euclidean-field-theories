module

public import SigmaModel.Statements.Mass.Angles
public import SigmaModel.Proofs.Cost.Tuples.Geometry

/-! Geometry of the interior and exterior cells in MassAngleTrial, L6300, L6361. -/

public section

namespace SigmaModel.MassTrial

open CostTuples

variable {R ℓ M : ℕ} [NeZero R]

omit [NeZero R] in
/-- A cell offset belongs to the centred rotation box, where the profile is one. -/
theorem cell_profile (o : Site R R) (hM : ℓ ≤ M) (hR : 4 * M ≤ R)
    (d : MobOffset ℓ) :
    mobSite o d ∈ massRotationBox o ℓ M ∧
    massRotationProfile o ℓ M (mobSite o d) = 1 := by
  let c := (M - ℓ) / 2
  have hc : c + ℓ ≤ M := by omega
  have hx : mobSite o d ∈ massRotationBox o ℓ M := by
    apply mem_square_coords.mpr
    refine ⟨c + d.1.val, by omega, c + d.2.val, by omega, ?_⟩
    change o + ((d.1.val : ZMod R), (d.2.val : ZMod R)) =
      o - ((c : ZMod R), (c : ZMod R)) +
        (((c + d.1.val : ℕ) : ZMod R), ((c + d.2.val : ℕ) : ZMod R))
    push_cast
    ext <;> simp <;> abel
  refine ⟨hx, ?_⟩
  unfold massRotationProfile
  rw [ite_eq_left hx]
  have h1 : ((mobSite o d).1 - o.1).valMinAbs = (d.1.val : ℤ) := by
    simp only [mobSite, Prod.fst_add, add_sub_cancel_left]
    exact ZMod.valMinAbs_natCast_of_le_half (by omega)
  have h2 : ((mobSite o d).2 - o.2).valMinAbs = (d.2.val : ℤ) := by
    simp only [mobSite, Prod.snd_add, add_sub_cancel_left]
    exact ZMod.valMinAbs_natCast_of_le_half (by omega)
  rw [h1, h2]
  unfold massLogProfile
  apply ite_eq_left
  push_cast
  apply max_le
  all_goals
    apply abs_le.mpr
    have hd1 : (d.1.val : ℝ) < ℓ := by exact_mod_cast d.1.isLt
    have hd2 : (d.2.val : ℝ) < ℓ := by exact_mod_cast d.2.isLt
    have hℓ : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d.1.val,
      Nat.cast_nonneg (α := ℝ) d.2.val]

/-- A coordinate of a point in the rotation box has a small signed displacement. -/
private theorem box_coord (o x : Site R R) (hM : ℓ ≤ M) (hR : 4 * M ≤ R)
    (hx : x ∈ massRotationBox o ℓ M) :
    (x.1 - o.1).valMinAbs < (M : ℤ) ∧ (x.2 - o.2).valMinAbs < (M : ℤ) := by
  let c := (M - ℓ) / 2
  have hc : c ≤ M := by omega
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hx
  have hin (u : ℕ) (hu : u < M) :
      ((u : ZMod R) - (c : ZMod R)).valMinAbs = (u : ℤ) - c := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨by push_cast; rfl, ?_⟩
    change -(R : ℤ) < ((u : ℤ) - c) * 2 ∧ ((u : ℤ) - c) * 2 ≤ R
    omega
  constructor
  · have he : ((squareCorner (o - ((c : ZMod R), (c : ZMod R))) i j).1 - o.1) =
        (i : ZMod R) - (c : ZMod R) := by simp [squareCorner]; abel
    rw [he, hin i hi]
    omega
  · have he : ((squareCorner (o - ((c : ZMod R), (c : ZMod R))) i j).2 - o.2) =
        (j : ZMod R) - (c : ZMod R) := by simp [squareCorner]; abel
    rw [he, hin j hj]
    omega

/-- A cell shifted longitudinally by at least M is exterior to the short box. -/
theorem long_outside (o : Site R R) (t : ℕ) (ht : M ≤ t) (hM : ℓ ≤ M)
    (hR : 4 * M ≤ R) (hfit : 2 * (t + ℓ) ≤ R) (d : MobOffset ℓ) :
    mobSite (o + ((t : ZMod R), 0)) d ∉ massRotationBox o ℓ M := by
  intro hx
  have hh := (box_coord o _ hM hR hx).1
  have he : (mobSite (o + ((t : ZMod R), 0)) d).1 - o.1 =
      ((t + d.1.val : ℕ) : ZMod R) := by
    simp [mobSite, add_assoc, Nat.cast_add]
  rw [he, ZMod.valMinAbs_natCast_of_le_half (by omega)] at hh
  omega

/-- The weight's replacement cell is exterior to the short box. -/
theorem across_outside (o : Site R R) (hM : ℓ ≤ M)
    (hR : 8 * (M + 2) ≤ R) (d : MobOffset ℓ) :
    mobSite (o + massAngleAcross M) d ∉ massRotationBox o ℓ M := by
  intro hx
  have hh := (box_coord o _ hM (by omega) hx).2
  have he : (mobSite (o + massAngleAcross M) d).2 - o.2 =
      ((2 * M + d.2.val : ℕ) : ZMod R) := by
    simp [mobSite, massAngleAcross, add_assoc, Nat.cast_add]
  rw [he, ZMod.valMinAbs_natCast_of_le_half (by omega)] at hh
  omega

end SigmaModel.MassTrial

