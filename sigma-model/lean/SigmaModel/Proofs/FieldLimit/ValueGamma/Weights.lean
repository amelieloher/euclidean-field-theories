module

public import SigmaModel.Proofs.FieldLimit.Weights.Weights
public import SigmaModel.Proofs.FieldLimit.WeightCovariance.Proof
public import SigmaModel.Proofs.FieldLimit.CouplingDirection.Profiles
public import SigmaModel.Proofs.FieldLimit.ValueGamma.Disjoint

/-! FieldValueGamma (L7943–L7946, L7959–L7964): support, mass, and covariance
of the planar cell weights. -/

public section

namespace SigmaModel.FieldValueGamma

open MeasureTheory
open scoped ENNReal

noncomputable section

theorem weight_coord {f : E2 → ℝ} {m : ℝ} (hm : 1 ≤ m)
    (hf : ∀ x, 2 * m < ‖x‖ → f x = 0)
    {z : Lattice} (hz : fieldWeight m⁻¹ f z ≠ 0) (i : Fin 2) :
    |(z i : ℝ)| ≤ 3 * m ^ 2 := by
  have hx : ∃ x ∈ Bg.gridCell 0 m⁻¹ z, f x ≠ 0 := by
    by_contra! h
    apply hz
    unfold fieldWeight Bg.cellMass
    rw [setIntegral_congr_fun (Bg.Cell.measurableSet_gridCell _ _ _) (g := fun _ => 0) h]
    simp
  obtain ⟨x, hx, hfx⟩ := hx
  have hb : ‖x‖ ≤ 2 * m := le_of_not_gt fun h => hfx (hf x h)
  have hc := abs_le.mp ((PiLp.norm_apply_le x i).trans hb)
  have he := (Bg.Cell.mem_gridCell_iff 0 x (inv_pos.mpr (by linarith)) z).mp hx i
  simp only [PiLp.zero_apply, sub_zero, div_inv_eq_mul] at he
  have h1 := Int.floor_le (x i * m)
  have h2 := Int.lt_floor_add_one (x i * m)
  rw [he] at h1 h2
  exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_right hc.1 (by linarith : 0 ≤ m)],
    by nlinarith [mul_le_mul_of_nonneg_right hc.2 (by linarith : 0 ≤ m)]⟩

private def offset {s : ℕ} (x : MobOffset s) (i : Fin 2) : ℕ :=
  if i = 0 then x.1.val else x.2.val

private theorem offset_lt {s : ℕ} (x : MobOffset s) (i : Fin 2) : offset x i < s := by
  unfold offset
  split <;> exact Fin.isLt _

private theorem offset_coordinate {R s : ℕ} (z : Lattice) (x : MobOffset s) (i : Fin 2) :
    (if i = 0 then (mobSite (fieldCorner R R s z) x).1
      else (mobSite (fieldCorner R R s z) x).2) =
      (((s : ℤ) * z i + offset x i : ℤ) : ZMod R) := by
  fin_cases i <;> simp [offset, mobSite, fieldCorner, Bg.reduceSite]

/-- All reads of cells in a bounded coordinate box are injective before and
after period reduction when the box fits in the period. -/
theorem read_injective {R s : ℕ} {m : ℝ} (hm : 1 ≤ m) (hs : 0 < s)
    (hR : 8 * m ^ 2 * s < R)
    {z w : Lattice} (hz : ∀ i, |(z i : ℝ)| ≤ 3 * m ^ 2)
    (hw : ∀ i, |(w i : ℝ)| ≤ 3 * m ^ 2) {x y : MobOffset s}
    (h : mobSite (fieldCorner R R s z) x = mobSite (fieldCorner R R s w) y) :
    z = w ∧ x = y := by
  have hcoord (i : Fin 2) : (s : ℤ) * z i + offset x i = (s : ℤ) * w i + offset y i := by
    have he := congrArg (fun a : Site R R => if i = 0 then a.1 else a.2) h
    simp only [offset_coordinate] at he
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ R).mp he
    have h1 := abs_le.mp (hz i)
    have h2 := abs_le.mp (hw i)
    have hxs : (offset x i : ℝ) < s := by exact_mod_cast offset_lt x i
    have hys : (offset y i : ℝ) < s := by exact_mod_cast offset_lt y i
    have hb : (1 : ℝ) ≤ m ^ 2 := by nlinarith
    have hs' : 0 ≤ (s : ℝ) := by positivity
    have hdiff : |(s : ℝ) * w i + offset y i - ((s : ℝ) * z i + offset x i)| < R := by
      rw [abs_lt]
      constructor <;> nlinarith only [hR, hxs, hys, Nat.cast_nonneg (α := ℝ) (offset x i),
        Nat.cast_nonneg (α := ℝ) (offset y i), mul_le_mul_of_nonneg_left h1.1 hs',
        mul_le_mul_of_nonneg_left h1.2 hs', mul_le_mul_of_nonneg_left h2.1 hs',
        mul_le_mul_of_nonneg_left h2.2 hs', mul_le_mul_of_nonneg_right hb hs']
    have hl' : -(R : ℤ) < (s : ℤ) * w i + offset y i - ((s : ℤ) * z i + offset x i) := by
      exact_mod_cast (abs_lt.mp hdiff).1
    have hu' : (s : ℤ) * w i + offset y i - ((s : ℤ) * z i + offset x i) < R := by
      exact_mod_cast (abs_lt.mp hdiff).2
    have he' := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega
  have hz' : z = w := by
    funext i
    have hdiv := congrArg (fun t : ℤ => t / s) (hcoord i)
    have hzero (x : MobOffset s) : ((offset x i : ℕ) : ℤ) / s = 0 :=
      Int.ediv_eq_zero_of_lt_abs (by positivity) (by
        rw [abs_of_nonneg (by positivity : 0 ≤ (s : ℤ))]
        exact_mod_cast offset_lt x i)
    rw [add_comm ((s : ℤ) * z i), add_comm ((s : ℤ) * w i),
      Int.add_mul_ediv_left _ _ (by positivity : (s : ℤ) ≠ 0),
      Int.add_mul_ediv_left _ _ (by positivity : (s : ℤ) ≠ 0),
      hzero x, hzero y, zero_add, zero_add] at hdiv
    exact hdiv
  refine ⟨hz', Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
  · have h := hcoord 0
    rw [hz'] at h
    simp [offset] at h
    exact_mod_cast h
  · have h := hcoord 1
    rw [hz'] at h
    simp [offset] at h
    exact_mod_cast h

/-- The signed weights have bounded absolute product mass after multiplication
by the inverse cell area. -/
theorem weight_product_bound {D : Finset Lattice} {w v : Lattice → ℝ} {m A B : ℝ}
    (hm : 0 < m) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hw : m * Real.sqrt (∑ z ∈ D, w z ^ 2) ≤ A)
    (hv : m * Real.sqrt (∑ z ∈ D, v z ^ 2) ≤ B) :
    m ^ 2 * ∑ z ∈ D, |w z * v z| ≤ A * B := by
  have hc : (∑ z ∈ D, |w z * v z|) ≤ Real.sqrt (∑ z ∈ D, w z ^ 2) *
      Real.sqrt (∑ z ∈ D, v z ^ 2) := by
    simp_rw [abs_mul]
    exact Real.sum_mul_le_sqrt_mul_sqrt D (fun z => |w z|) (fun z => |v z|) |>.trans_eq
      (by simp only [sq_abs])
  calc
    _ ≤ m ^ 2 * (Real.sqrt (∑ z ∈ D, w z ^ 2) *
        Real.sqrt (∑ z ∈ D, v z ^ 2)) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = (m * Real.sqrt (∑ z ∈ D, w z ^ 2)) *
        (m * Real.sqrt (∑ z ∈ D, v z ^ 2)) := by ring
    _ ≤ A * B := mul_le_mul hw hv (by positivity) hA

end

end SigmaModel.FieldValueGamma
