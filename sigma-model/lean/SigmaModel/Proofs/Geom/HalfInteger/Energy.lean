module

public import SigmaModel.Proofs.Geom.HalfInteger.BondRow
public import SigmaModel.Proofs.Geom.HalfInteger.PowerSum
public import SigmaModel.Proofs.Geom.Profile.Chord

/-! InsertionUncutLatticeEnergy, P2:L3960–3974. -/

public section

open MeasureTheory

namespace SigmaModel.HalfInteger

private theorem half_ne_zero (l : ℤ) : (l : ℝ) + 1 / 2 ≠ 0 := by
  intro h
  have he : (2 * l + 1 : ℤ) = 0 := by
    exact_mod_cast (show (2 : ℝ) * l + 1 = 0 by linarith)
  omega

private theorem face_ne_zero (x : ℤ × ℤ) : faceSite x ≠ 0 := by
  intro h
  have he := congrArg (fun v : E2 => v 0) h
  change (x.1 : ℝ) + 1 / 2 = 0 at he
  exact half_ne_zero x.1 he

private theorem face_norm_sq (x : ℤ × ℤ) :
    ‖faceSite x‖ ^ 2 = ((x.1 : ℝ) + 1 / 2) ^ 2 + ((x.2 : ℝ) + 1 / 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [faceSite, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private theorem face_bond_norm (x : ℤ × ℤ) :
    ‖faceSite x - faceSite (x.1 + 1, x.2)‖ ^ 2 = 1 ∧
    ‖faceSite x - faceSite (x.1, x.2 + 1)‖ ^ 2 = 1 := by
  constructor <;> rw [EuclideanSpace.norm_sq_eq] <;>
    simp [faceSite, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private theorem integral_power_one (v : ℝ) (hv : 0 < v) :
    (∫ x : ℝ, (v + x ^ 2)⁻¹) = Real.pi / Real.sqrt v := by
  have h := (quadratic_power_integral v 1 hv (by norm_num)).2
  simp only [Real.rpow_neg_one, Real.Gamma_one, div_one] at h
  rw [h]
  norm_num
  rw [Real.Gamma_one_half_eq, Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow]
  have hp := Real.sq_sqrt Real.pi_pos.le
  calc
    _ = (Real.sqrt Real.pi)^2 / Real.sqrt v := by ring
    _ = _ := by rw [hp]

private theorem integral_power_three_halves (v : ℝ) (hv : 0 < v) :
    (∫ x : ℝ, (v + x ^ 2) ^ (-(3 / 2 : ℝ))) = 2 / v := by
  rw [(quadratic_power_integral v (3 / 2) hv (by norm_num)).2]
  norm_num
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.rpow_neg_one]
  field_simp [ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)]

private noncomputable def row (t : ℝ) (y l : ℤ) : ℝ :=
  2 * t ^ 2 * ((t ^ 2 + ((y : ℝ) + 1 / 2) ^ 2 + ((l : ℝ) + 1 / 2) ^ 2) *
    (t ^ 2 + ((y : ℝ) + 1 / 2) ^ 2 + (((l + 1 : ℤ) : ℝ) + 1 / 2) ^ 2))⁻¹

private theorem row_bound (t : ℝ) (y : ℤ) :
    Summable (row t y) ∧
    (∑' l, row t y l) ≤ Real.pi * t ^ 2 *
      (t ^ 2 + ((y : ℝ) + 1 / 2) ^ 2) ^ (-(3 / 2 : ℝ)) := by
  let v := t ^ 2 + ((y : ℝ) + 1 / 2) ^ 2
  have hv : 0 < v := by
    dsimp [v]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (half_ne_zero y))
  obtain ⟨hs, _, he⟩ := HalfIntegerBondRow.proof v hv
  obtain ⟨hs', _, hle⟩ := HalfIntegerPowerSum.proof v 1 hv (by norm_num)
  simp only [Real.rpow_neg_one] at hle
  have hb : (∑' l : ℤ, (v + ((l : ℝ) + 1 / 2) ^ 2)⁻¹) ≤
      Real.pi / Real.sqrt v := hle.trans_eq (integral_power_one v hv)
  refine ⟨hs.mul_left (2 * t ^ 2), ?_⟩
  unfold row
  rw [hs.tsum_mul_left, he]
  calc
    _ ≤ 2 * t ^ 2 * (2 / (1 + 4 * v) * (Real.pi / Real.sqrt v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)
    _ ≤ Real.pi * t ^ 2 * v ^ (-(3 / 2 : ℝ)) := by
      rw [show -(3 / 2 : ℝ) = -1 + -(1 / 2) by norm_num, Real.rpow_add hv,
        Real.rpow_neg_one, Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow]
      have hv' : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
      have hden : 0 < 1 + 4 * v := by positivity
      apply sub_nonneg.mp
      have heq : Real.pi * t ^ 2 * (v⁻¹ * (Real.sqrt v)⁻¹) -
          2 * t ^ 2 * (2 / (1 + 4 * v) * (Real.pi / Real.sqrt v)) =
          Real.pi * t ^ 2 / (v * (1 + 4 * v) * Real.sqrt v) := by
        field_simp
        ring
      rw [heq]
      positivity

private theorem rows_bound (t : ℝ) (ht : 0 < t) :
    Summable (fun x : ℤ × ℤ => row t x.1 x.2) ∧
    (∑' x : ℤ × ℤ, row t x.1 x.2) ≤ 2 * Real.pi := by
  obtain ⟨hs, _, hle⟩ := HalfIntegerPowerSum.proof (t ^ 2) (3 / 2)
    (sq_pos_of_pos ht) (by norm_num)
  let F (y : ℤ) := Real.pi * t ^ 2 *
    (t ^ 2 + ((y : ℝ) + 1 / 2) ^ 2) ^ (-(3 / 2 : ℝ))
  have hF : Summable F := hs.mul_left _
  have hrows : Summable (fun y => ∑' l, row t y l) :=
    hF.of_nonneg_of_le (fun y => tsum_nonneg fun l => by unfold row; positivity)
      (fun y => (row_bound t y).2)
  have hall : Summable (fun x : ℤ × ℤ => row t x.1 x.2) :=
    (summable_prod_of_nonneg (fun x => by unfold row; positivity)).2
      ⟨fun y => (row_bound t y).1, hrows⟩
  refine ⟨hall, ?_⟩
  rw [hall.tsum_prod' (fun y => (row_bound t y).1)]
  calc
    _ ≤ ∑' y, F y := hrows.tsum_le_tsum (fun y => (row_bound t y).2) hF
    _ = Real.pi * t ^ 2 * ∑' y : ℤ, (t ^ 2 + ((y : ℝ) + 1 / 2) ^ 2) ^
        (-(3 / 2 : ℝ)) := hs.tsum_mul_left _
    _ ≤ Real.pi * t ^ 2 * (2 / t ^ 2) := by
      rw [← integral_power_three_halves (t ^ 2) (sq_pos_of_pos ht)]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    _ = _ := by field_simp

private theorem chord_rows (t : ℝ) (ht : 0 ≤ t) (x : ℤ × ℤ) :
    let q := insertionProfile (fun _ => 1) 1 t (ContinuousLinearEquiv.refl ℝ E2)
    (‖q (faceSite x) - q (faceSite (x.1 + 1, x.2))‖ ^ 2 +
      ‖q (faceSite x) - q (faceSite (x.1, x.2 + 1))‖ ^ 2) / 2 =
      row t x.2 x.1 + row t x.1 x.2 := by
  dsimp only
  have chord (a b : ℤ × ℤ) := (InsertionProfileChord.proof t ht (faceSite a) (faceSite b)
    (Or.inr (face_ne_zero a)) (Or.inr (face_ne_zero b))).2
  rw [add_div, chord, chord, (face_bond_norm x).1, (face_bond_norm x).2]
  simp only [face_norm_sq, row]
  ring_nf

end SigmaModel.HalfInteger

namespace SigmaModel

theorem InsertionUncutLatticeEnergy.proof : InsertionUncutLatticeEnergy.Stmt := by
  intro t ht
  dsimp only
  simp_rw [HalfInteger.chord_rows t ht]
  rcases ht.eq_or_lt with rfl | ht'
  · simp [HalfInteger.row, Real.pi_pos.le]
  · obtain ⟨hs, hle⟩ := HalfInteger.rows_bound t ht'
    have hswap : Summable (fun x : ℤ × ℤ => HalfInteger.row t x.2 x.1) :=
      (Equiv.prodComm ℤ ℤ).summable_iff.mpr hs
    have hsum : (∑' x : ℤ × ℤ, HalfInteger.row t x.2 x.1) =
        ∑' x : ℤ × ℤ, HalfInteger.row t x.1 x.2 :=
      (Equiv.prodComm ℤ ℤ).tsum_eq (fun x : ℤ × ℤ => HalfInteger.row t x.1 x.2)
    refine ⟨hswap.add hs, ?_⟩
    rw [hswap.tsum_add hs, hsum]
    linarith

end SigmaModel
