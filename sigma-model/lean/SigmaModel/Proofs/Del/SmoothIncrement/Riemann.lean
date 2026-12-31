module

public import SigmaModel.Proofs.Geom.CutEnergy.Grid

/-!
# Local Riemann estimate for DelSmoothIncrement
P2:L4482–4488 and P2:L4507. The disjoint lattice cells give a quadrature estimate from
oscillation at distances up to twice the spacing. This generalizes the unit-grid estimate
in this repository's `SigmaModel/Proofs/Geom/CutEnergy/Grid.lean`.
-/

public section

namespace SigmaModel.DelSmoothIncrement

open MeasureTheory

/-- Quadrature of a compactly supported function with a bound on the oscillation on each cell. -/
theorem grid_riemann_oscillation (f : Amb 2 → ℝ) (hf : Continuous f)
    {h R ω : ℝ} (hh : 0 < h) (hR : 0 ≤ R) (hω : 0 ≤ ω)
    (hz : ∀ x, R < ‖x‖ → f x = 0)
    (hmod : ∀ x y, ‖x - y‖ ≤ 2 * h → |f x - f y| ≤ ω) :
    |h ^ 2 * (∑' z : Bg.Lattice, f (h • WithLp.toLp 2 (fun i => (z i : ℝ)))) -
      ∫ x, f x| ≤ (2 * R + 7 * h) ^ 2 * ω := by
  classical
  let c (z : Bg.Lattice) : Amb 2 := h • WithLp.toLp 2 (fun i => (z i : ℝ))
  let g (z : Bg.Lattice) := f (c z)
  let m (z : Bg.Lattice) := ∫ x in Bg.gridCell 0 h z, f x
  have hcell (z : Bg.Lattice) : Bg.gridCell 0 h z = Bg.planeCell (c z) h := by
    simp [Bg.gridCell, c]
  have hcorner (z : Bg.Lattice) : c z ∈ Bg.gridCell 0 h z := by
    rw [hcell]
    intro i
    exact ⟨le_rfl, by linarith⟩
  have hdist (z : Bg.Lattice) (x : Amb 2) (hx : x ∈ Bg.gridCell 0 h z) :
      ‖x - c z‖ ≤ 2 * h := by
    have hc := hcorner z
    rw [hcell] at hc hx
    have hb := Bg.Cell.norm_sq_sub_le hx hc
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by nlinarith)
  have hi : Integrable f := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) (by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_not_gt fun h => hx (hz x h)))
  obtain ⟨S, hS, hcover⟩ := CutEnergy.grid_cover 0
    (show 0 ≤ R / h + 2 by positivity)
  have hzero (z : Bg.Lattice) (hS' : z ∉ S) : g z = 0 ∧ m z = 0 := by
    have hc : R + 2 * h < ‖c z‖ := by
      have H : R / h + 2 < ‖WithLp.toLp 2 (fun i => (z i : ℝ))‖ :=
        lt_of_not_ge fun hz => hS' (hcover z (by simpa using hz))
      rw [show R + 2 * h = (R / h + 2) * h by field_simp]
      simpa [c, norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_comm] using
        mul_lt_mul_of_pos_right H hh
    refine ⟨hz _ (by linarith), ?_⟩
    have hx (x : Amb 2) (hx : x ∈ Bg.gridCell 0 h z) : f x = 0 := by
      apply hz
      have hb := hdist z x hx
      have ht : ‖c z‖ ≤ ‖c z - x‖ + ‖x‖ := by
        simpa using norm_add_le (c z - x) x
      rw [norm_sub_rev] at ht
      linarith
    unfold m
    rw [setIntegral_congr_fun (Bg.Cell.measurableSet_gridCell _ _ _) hx]
    simp
  have hm := Bg.Cell.hasSum_gridIntegral 0 hh hi
  have hlocal (z : Bg.Lattice) : |h ^ 2 * g z - m z| ≤ ω * h ^ 2 := by
    have harea : volume.real (Bg.gridCell 0 h z) = h ^ 2 := by
      rw [hcell, Bg.Cell.volumeReal_planeCell _ hh.le]
    have hvol : volume (Bg.gridCell 0 h z) < ⊤ := by
      rw [hcell, Bg.Cell.volume_planeCell _ hh.le]
      exact ENNReal.ofReal_lt_top
    have hconst : (∫ _ in Bg.gridCell 0 h z, g z) = h ^ 2 * g z := by
      rw [setIntegral_const, harea, smul_eq_mul]
    have hci : IntegrableOn (fun _ : Amb 2 => g z) (Bg.gridCell 0 h z) :=
      integrableOn_const hvol.ne
    rw [← hconst, ← integral_sub hci hi.integrableOn]
    have hb := norm_setIntegral_le_of_norm_le_const hvol
      (f := fun x => g z - f x) (C := ω) (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hmod _ _ (by rw [norm_sub_rev]; exact hdist z x hx))
    simpa [Real.norm_eq_abs, harea] using hb
  change |h ^ 2 * (∑' z, g z) - ∫ x, f x| ≤ _
  rw [← hm.tsum_eq, tsum_eq_sum (fun z hz => (hzero z hz).1),
    tsum_eq_sum (fun z hz => (hzero z hz).2), Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ z ∈ S, (h ^ 2 * g z - m z)| ≤ ∑ z ∈ S, |h ^ 2 * g z - m z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ S, ω * h ^ 2 := Finset.sum_le_sum fun z _ => hlocal z
    _ = (S.card : ℝ) * (ω * h ^ 2) := by simp
    _ ≤ (2 * (R / h + 2) + 3) ^ 2 * (ω * h ^ 2) :=
      mul_le_mul_of_nonneg_right hS (by positivity)
    _ = _ := by field_simp; ring

end SigmaModel.DelSmoothIncrement
