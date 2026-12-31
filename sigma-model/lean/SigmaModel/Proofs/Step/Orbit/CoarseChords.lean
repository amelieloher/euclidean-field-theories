module

public import SigmaModel.Proofs.Exp.CentreChords.Extension
public import SigmaModel.Proofs.Step.FormalContraction.Square
public import SigmaModel.Defs.Step.Restore

/-! Chord bounds along paths in the output ball (L1826, L1836). -/

public section

namespace SigmaModel.Orbit

open ObsTorus

/-- The coordinate rectangle from the anchor to an interior site, including one
additional lattice step, lies in the chord-test ball. -/
theorem coarse_ball_chord {n : ℕ} (V : Config Lattice n) (o y : Lattice)
    (M : ℕ) (u : ℝ) (hy : euclNorm (y - o) ≤ (M : ℝ) - 1)
    (hV : ∀ e ∈ Periods.plane.bondsIn (Periods.plane.ball M o),
      ‖Periods.plane.diff V e‖ < 4 * u) :
    ‖(V y : Amb n) - V o‖ ≤ 4 * u * stepNorm (y - o) := by
  classical
  let _ : DecidableEq Lattice := Classical.decEq _
  rw [norm_sub_rev, mul_comm]
  apply CentreChords.rectangle_walk (fun z => (V z : Amb n)) o y (4 * u)
  intro z i hz
  have hdist : euclNorm (z - o) ≤ (M : ℝ) - 1 := (euclNorm_mono hz).trans hy
  have hdist' : euclNorm (z + unitStep i - o) ≤ M := by
    have h := euclNorm_add_le (z - o) (unitStep i)
    rw [show z - o + unitStep i = z + unitStep i - o by abel,
      FormalContraction.norm_units] at h
    linarith
  have hbase : z ∈ Periods.plane.ball M o := by
    simpa [Periods.ball, Periods.plane] using
      (CentreChords.mem_plane_ball o z M).2 (hdist.trans (by linarith))
  have htip : z + unitStep i ∈ Periods.plane.ball M o := by
    simpa [Periods.ball, Periods.plane] using
      (CentreChords.mem_plane_ball o (z + unitStep i) M).2 hdist'
  have he : (z, i) ∈ Periods.plane.bondsIn (Periods.plane.ball M o) := by
    unfold Periods.bondsIn
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hbase, Finset.mem_univ i⟩, htip⟩
  have hh : ‖(V z : Amb n) - V (z + unitStep i)‖ < 4 * u := by
    rw [norm_sub_rev]
    exact hV (z, i) he
  exact hh.le

end SigmaModel.Orbit
