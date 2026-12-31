module

public import SigmaModel.Proofs.FieldLimit.Weights.Cells
public import SigmaModel.Proofs.Bg.Lattice.Cell.Jensen
public import SigmaModel.Statements.FieldLimit.Increments
public import SigmaModel.Proofs.Cost.Tuples.Geometry

/-! FieldShortRefinement, L8120–L8135. Geometry and squared weights of the
microscopic cells meeting a bounded test. -/

public section

namespace SigmaModel.FieldShortRefinementAux

open MeasureTheory
open scoped ENNReal

private def offset {s : ℕ} (x : MobOffset s) (i : Fin 2) : ℕ :=
  if i = 0 then x.1.val else x.2.val

private theorem offset_lt {s : ℕ} (x : MobOffset s) (i : Fin 2) : offset x i < s := by
  unfold offset
  split <;> exact Fin.isLt _

private theorem weight_read_bound {f : E2 → ℝ} {A V r : ℝ} {s : ℕ}
    (hf : IsFieldBV f A V) (hr : 0 < r) (hs : 0 < s)
    (z : Lattice) (hz : fieldWeight (s / r) f z ≠ 0)
    (x : MobOffset s) (i : Fin 2) :
    |(s : ℝ) * z i + offset x i| ≤ A * r + s := by
  have hs' : 0 < (s : ℝ) / r := by positivity
  have hx : ∃ t ∈ Bg.gridCell 0 ((s : ℝ) / r) z, f t ≠ 0 := by
    by_contra! hn
    apply hz
    unfold fieldWeight Bg.cellMass
    rw [setIntegral_congr_fun (Bg.Cell.measurableSet_gridCell _ _ _) (g := fun _ => 0) hn]
    simp
  obtain ⟨t, ht, hft⟩ := hx
  have htA : ‖t‖ ≤ A := le_of_not_gt fun h => hft (hf.2.2.2.2.1 t h)
  have hcoord := abs_le.mp ((PiLp.norm_apply_le t i).trans htA)
  have hcell := (Bg.Cell.mem_gridCell_iff 0 t hs' z).mp ht i
  simp only [PiLp.zero_apply, sub_zero, div_div_eq_mul_div] at hcell
  have hcell₁ := Int.floor_le (t i * r / s)
  have hcell₂ := Int.lt_floor_add_one (t i * r / s)
  rw [hcell] at hcell₁ hcell₂
  have h1 := (le_div_iff₀ (show 0 < (s : ℝ) by positivity)).mp hcell₁
  have h2 := (div_lt_iff₀ (show 0 < (s : ℝ) by positivity)).mp hcell₂
  have ho : (offset x i : ℝ) < s := by exact_mod_cast offset_lt x i
  apply abs_le.mpr
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hcoord.1 hr.le,
    mul_le_mul_of_nonneg_right hcoord.2 hr.le, Nat.cast_nonneg (α := ℝ) (offset x i)]

private theorem offset_coordinate {R s : ℕ} (z : Lattice) (x : MobOffset s) (i : Fin 2) :
    (if i = 0 then (mobSite (fieldCorner R R s z) x).1
      else (mobSite (fieldCorner R R s z) x).2) =
      (((s : ℤ) * z i + offset x i : ℤ) : ZMod R) := by
  fin_cases i <;> simp [offset, mobSite, fieldCorner, Bg.reduceSite]

/-- Two offset reads of cells with nonzero weights agree only at identical
cell and offset indices, provided the whole support embeds in the period. -/
theorem read_injective_on_weights {f : E2 → ℝ} {A V r : ℝ} {R s : ℕ}
    (hf : IsFieldBV f A V) (hr : 0 < r) (hs : 0 < s)
    (hR : 2 * (A * r + s) < R)
    {z w : Lattice} (hz : fieldWeight (s / r) f z ≠ 0)
    (hw : fieldWeight (s / r) f w ≠ 0) {x y : MobOffset s}
    (h : mobSite (fieldCorner R R s z) x = mobSite (fieldCorner R R s w) y) :
    z = w ∧ x = y := by
  have hcoord (i : Fin 2) : (s : ℤ) * z i + offset x i = (s : ℤ) * w i + offset y i := by
    have he := congrArg (fun a : Site R R => if i = 0 then a.1 else a.2) h
    simp only [offset_coordinate] at he
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ R).mp he
    have h1 := abs_le.mp (weight_read_bound hf hr hs z hz x i)
    have h2 := abs_le.mp (weight_read_bound hf hr hs w hw y i)
    have hl : -(R : ℝ) < (s : ℝ) * w i + offset y i - ((s : ℝ) * z i + offset x i) := by
      linarith
    have hu : (s : ℝ) * w i + offset y i - ((s : ℝ) * z i + offset x i) < R := by
      linarith
    have hl' : -(R : ℤ) < (s : ℤ) * w i + offset y i - ((s : ℤ) * z i + offset x i) := by
      exact_mod_cast hl
    have hu' : (s : ℤ) * w i + offset y i - ((s : ℤ) * z i + offset x i) < R := by
      exact_mod_cast hu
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

/-- Cell Jensen in the Lp normalization of the statement. -/
theorem square_weight_sum {f : E2 → ℝ} {A V s : ℝ}
    (hf : IsFieldBV f A V) (hs : 0 < s) (D : Finset Lattice) :
    (∑ z ∈ D, fieldWeight s f z ^ 2) ≤ s ^ 2 * (eLpNorm f 2 volume).toReal ^ 2 := by
  obtain ⟨_, hsum, hbound⟩ := Bg.CellJensen.proof f hf.2.2.1 0 s hs
  have hnorm : (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, |f x| ^ 2 := by
    rw [hf.2.2.1.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two]
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by ring, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
  exact (hsum.sum_le_tsum D (fun z _ => sq_nonneg _)).trans (hnorm ▸ hbound)

end SigmaModel.FieldShortRefinementAux
