module

public import SigmaModel.Proofs.Bg.Lattice.Cell.Geometry
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Data.Pi.Interval

/-! Grid mass estimates and translations for L7896 and L7942–L7946. -/

public section

open MeasureTheory Set

namespace SigmaModel.Bg.Cell

/-- Absolute cell masses are bounded in sum by the integral of the absolute value. -/
theorem cellMass_tsum_abs_le {f : Amb 2 → ℝ} (hf : Integrable f)
    (a : Amb 2) {s : ℝ} (hs : 0 < s) :
    (∑' z, |cellMass f a s z|) ≤ ∫ x, |f x| := by
  have hsum := hasSum_gridIntegral a hs (f := fun x => |f x|) hf.abs
  have hle (z : Lattice) : |cellMass f a s z| ≤ cellMass (fun x => |f x|) a s z := by
    simpa only [cellMass, Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := volume.restrict (gridCell a s z)) f
  rw [← hsum.tsum_eq]
  exact (Summable.of_nonneg_of_le (fun z => abs_nonneg _) hle hsum.summable).tsum_le_tsum
    hle hsum.summable

/-- Translating by a cell side times an integer offset translates cell masses. -/
theorem cellMass_translate {f : Amb 2 → ℝ} (a : Amb 2) (s : ℝ) (z d : Lattice) :
    cellMass (fun x => f (x + s • WithLp.toLp 2 (fun i => (d i : ℝ)))) a s z =
      cellMass f a s (z + d) := by
  let v : Amb 2 := s • WithLp.toLp 2 (fun i => (d i : ℝ))
  have hp : (fun x => x + v) ⁻¹' gridCell a s (z + d) = gridCell a s z := by
    unfold gridCell
    rw [preimage_add_planeCell]
    congr 1
    ext i
    change a i + s * ((z i + d i : ℤ) : ℝ) - s * (d i : ℝ) = a i + s * (z i : ℝ)
    push_cast
    ring
  have hm := (measurePreserving_add_right (volume : Measure (Amb 2)) v).setIntegral_preimage_emb
    (MeasurableEquiv.addRight v).measurableEmbedding f (gridCell a s (z + d))
  change (∫ x in (fun x => x + v) ⁻¹' gridCell a s (z + d), f (x + v)) = _ at hm
  rw [hp] at hm
  exact hm

/-- Adjacent-cell differences are cell masses of a translated difference. -/
theorem cellMass_difference {f : Amb 2 → ℝ} (hf : Integrable f)
    (a : Amb 2) (s : ℝ) (z d : Lattice) :
    cellMass f a s (z + d) - cellMass f a s z =
      cellMass (fun x => f (x + s • WithLp.toLp 2 (fun i => (d i : ℝ))) - f x) a s z := by
  rw [← cellMass_translate (f := f) a s z d]
  exact (integral_sub (hf.comp_add_right _).integrableOn hf.integrableOn).symm

/-- A function vanishing outside a bounded ball has only finitely many nonzero cell masses. -/
theorem cellMass_finite_support {f : Amb 2 → ℝ} {R : ℝ}
    (hf : ∀ x, R < ‖x‖ → f x = 0) (a : Amb 2) {s : ℝ} (hs : 0 < s) :
    (Function.support (cellMass f a s)).Finite := by
  let S : Set ℤ := Icc ⌊(-R - ‖a‖) / s⌋ ⌊(R + ‖a‖) / s⌋
  refine (Set.Finite.pi (t := fun _ : Fin 2 => S)
    (fun _ => finite_Icc _ _)).subset ?_
  intro z hz
  have hx : ∃ x ∈ gridCell a s z, f x ≠ 0 := by
    by_contra! hn
    apply hz
    unfold cellMass
    rw [setIntegral_congr_fun (measurableSet_gridCell a s z) (g := fun _ => 0) hn]
    simp
  obtain ⟨x, hx, hfx⟩ := hx
  have hR : ‖x‖ ≤ R := le_of_not_gt fun h => hfx (hf x h)
  intro i hi
  have hcoord (v : Amb 2) : |v i| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le v i)
  have hx' := abs_le.mp ((hcoord x).trans hR)
  have ha' := abs_le.mp (hcoord a)
  rw [← (mem_gridCell_iff a x hs z).mp hx i]
  exact ⟨Int.floor_mono ((div_le_div_iff_of_pos_right hs).2 (by linarith)),
    Int.floor_mono ((div_le_div_iff_of_pos_right hs).2 (by linarith))⟩

end SigmaModel.Bg.Cell
