module

public import SigmaModel.Defs.Exp.Step
public import SigmaModel.Proofs.Obs.Gaussian.Coordinates
public import SigmaModel.Proofs.Spin.Output.Graph

/-! The principal graph chart for `DensityTransferSmooth` (L1487, L1507). -/

public section

namespace SigmaModel.TransferSmooth

open GaussianCoordinates

noncomputable section

/-- A spin within chord distance one of its parent is in the principal hemisphere. -/
theorem inner_pos_of_chord_le_one {n : ℕ} (T q : Sph n)
    (h : ‖(q : Amb n) - T‖ ≤ 1) : 0 < inner ℝ (T : Amb n) (q : Amb n) := by
  have hsq := pow_le_pow_left₀ (norm_nonneg ((q : Amb n) - T)) h 2
  rw [norm_sub_sq_real, real_inner_comm, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at hsq
  linarith

/-- Reading a projected spin in the graph chart recovers it on the positive hemisphere. -/
theorem chartSpin_of_positive {n : ℕ} (T q : Sph n)
    (h : 0 < inner ℝ (T : Amb n) (q : Amb n)) : chartSpin T (q : Amb n) = q := by
  have ht : ‖tang (T : Amb n) (q : Amb n)‖ ≤ 1 := by
    change ‖SpinOutput.project T (q : Amb n)‖ ≤ 1
    exact (SpinOutput.project_norm_le T (q : Amb n)).trans_eq (norm_eq_of_mem_sphere q)
  apply Subtype.ext
  rw [chartSpin, dite_eq_left ht]
  exact SpinOutput.graph_inverse T q h

/-- The graph readout uses only the tangent projection of its argument. -/
theorem chartSpin_congr_tang {n : ℕ} (T : Sph n) {v w : Amb n}
    (h : tang (T : Amb n) v = tang (T : Amb n) w) : chartSpin T v = chartSpin T w := by
  apply Subtype.ext
  by_cases hv : ‖tang (T : Amb n) v‖ ≤ 1
  · have hw : ‖tang (T : Amb n) w‖ ≤ 1 := h ▸ hv
    rw [chartSpin, dite_eq_left hv, chartSpin, dite_eq_left hw]
    exact congrArg (fun t : Amb n => Real.sqrt (1 - ‖t‖ ^ 2) • (T : Amb n) + t) h
  · have hw : ¬ ‖tang (T : Amb n) w‖ ≤ 1 := h ▸ hv
    rw [chartSpin, dite_eq_right hv, chartSpin, dite_eq_right hw]

/-- An orthogonal change of frame commutes with the graph readout, including the antipode. -/
theorem chartSpin_linearIsometry {n : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n) (T U : Sph n)
    (hU : (U : Amb n) = R T) (v : Amb n) :
    (chartSpin U (R v) : Amb n) = R (chartSpin T v : Amb n) := by
  have ht : tang (U : Amb n) (R v) = R (tang (T : Amb n) v) := by
    rw [hU, tang, R.inner_map_map, tang, map_sub, map_smul]
  have hn : ‖tang (U : Amb n) (R v)‖ = ‖tang (T : Amb n) v‖ := by rw [ht, R.norm_map]
  by_cases h : ‖tang (T : Amb n) v‖ ≤ 1
  · rw [chartSpin, dite_eq_left (hn.symm ▸ h), chartSpin, dite_eq_left h]
    change Real.sqrt (1 - ‖tang (U : Amb n) (R v)‖ ^ 2) • (U : Amb n) +
      tang (U : Amb n) (R v) = R (_ + _)
    rw [map_add, map_smul, hn, ht, hU]
  · rw [chartSpin, dite_eq_right (hn.symm ▸ h), chartSpin, dite_eq_right h]
    change -(U : Amb n) = R (-(T : Amb n))
    rw [map_neg, hU]

end

end SigmaModel.TransferSmooth

