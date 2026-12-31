module

public import SigmaModel.Proofs.FieldLimit.Weights.Cells
public import SigmaModel.Proofs.FieldLimit.Weights.JetBounds

/-! Weighted summability of the plane cell averages, L8064–L8076. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.FieldKineticWeight

/-- Integer offset as a Euclidean vector. -/
@[expose] def offset (s : ℝ) (v : Lattice) : E2 :=
  s • WithLp.toLp 2 (fun i => (v i : ℝ))

theorem norm_offset (s : ℝ) (v : Lattice) : ‖offset s v‖ = |s| * Bg.latticeRadius v := by
  rw [offset, norm_smul, Real.norm_eq_abs, Bg.latticeRadius]

private theorem cell_radius {s : ℝ} (hs : 0 < s) (z : Lattice) {x : E2}
    (hx : x ∈ Bg.gridCell 0 s z) :
    s * Bg.latticeRadius z ≤ ‖x‖ + 2 * s := by
  have h : ‖offset s z - x‖ ^ 2 ≤ 2 * s ^ 2 := by
    apply Bg.Cell.norm_sq_le_of_coords
    intro i
    have hi := hx i
    change (0 : ℝ) + s * (z i : ℝ) ≤ x i ∧
      x i < 0 + s * (z i : ℝ) + s at hi
    change |s * (z i : ℝ) - x i| ≤ s
    exact abs_le.mpr ⟨by linarith [hi.2], by linarith [hi.1]⟩
  have h' : ‖offset s z - x‖ ≤ 2 * s := by
    nlinarith [norm_nonneg (offset s z - x)]
  calc
    _ = ‖offset s z‖ := by rw [norm_offset, abs_of_pos hs]
    _ = ‖offset s z - x + x‖ := by rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- Weighted absolute cell masses are summable and bounded by the weighted integral. -/
theorem weighted_cells {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    {f : E2 → ℝ} (hf : Integrable f)
    (hw : Integrable (fun x => (1 + ‖x‖) * |f x|)) :
    Summable (fun z => (1 + s * Bg.latticeRadius z) * |fieldWeight s f z|) ∧
    (∑' z, (1 + s * Bg.latticeRadius z) * |fieldWeight s f z|) ≤
      3 * ∫ x, (1 + ‖x‖) * |f x| := by
  let G : E2 → ℝ := fun x => 3 * ((1 + ‖x‖) * |f x|)
  have hG : Integrable G := hw.const_mul 3
  have hsum := Bg.Cell.hasSum_gridIntegral 0 hs hG
  have hb (z : Lattice) : (1 + s * Bg.latticeRadius z) * |fieldWeight s f z| ≤
      ∫ x in Bg.gridCell 0 s z, G x := by
    have hnon : 0 ≤ 1 + s * Bg.latticeRadius z := by
      unfold Bg.latticeRadius
      positivity
    calc
      _ ≤ (1 + s * Bg.latticeRadius z) * ∫ x in Bg.gridCell 0 s z, |f x| := by
        apply mul_le_mul_of_nonneg_left _ hnon
        exact abs_integral_le_integral_abs
      _ = ∫ x in Bg.gridCell 0 s z, (1 + s * Bg.latticeRadius z) * |f x| := by
        rw [integral_const_mul]
      _ ≤ _ := by
        apply setIntegral_mono_on (hf.abs.const_mul _).integrableOn hG.integrableOn
          (Bg.Cell.measurableSet_gridCell _ _ _)
        intro x hx
        dsimp [G]
        have hr := cell_radius hs z hx
        calc
          _ ≤ (3 * (1 + ‖x‖)) * |f x| := by gcongr; linarith [norm_nonneg x]
          _ = _ := by ring
  have hS : Summable (fun z => (1 + s * Bg.latticeRadius z) * |fieldWeight s f z|) :=
    Summable.of_nonneg_of_le (fun z => by unfold Bg.latticeRadius; positivity) hb hsum.summable
  refine ⟨hS, (hS.tsum_le_tsum hb hsum.summable).trans_eq ?_⟩
  rw [hsum.tsum_eq]
  exact integral_const_mul _ _

/-- A decay envelope sufficient for all weighted integrals below. -/
@[expose] noncomputable def decay (x : E2) : ℝ := ((1 + ‖x‖) ^ 8)⁻¹

theorem decay_nonneg (x : E2) : 0 ≤ decay x := by unfold decay; positivity

theorem integrable_weighted_decay : Integrable (fun x : E2 => (1 + ‖x‖) * decay x) := by
  have hi : Integrable (fun x : E2 => (1 + ‖x‖) ^ (-(7 : ℝ))) :=
    integrable_one_add_norm (by norm_num [E2])
  convert hi using 1
  ext x
  rw [decay, Real.rpow_neg (by positivity), ← Real.rpow_natCast]
  norm_num
  field_simp

end SigmaModel.FieldKineticWeight
