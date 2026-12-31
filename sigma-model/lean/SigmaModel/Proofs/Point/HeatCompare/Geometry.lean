module

public import SigmaModel.Statements.Point.Prediction
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Defs.Spin.Amplitude

/-! Grid and cell coordinates for PointHeatComparisons, L7680–L7684. -/

public section

namespace SigmaModel.PointHeatCompare

open CostTuples

theorem grid_index_le {n L j : ℕ} (hn : 3 ≤ n) (hL : 2 ≤ L)
    {H β B : ℝ} (hH : 2 ≤ H) (hB : H ≤ B)
    (hr : IsRemaining n β ((L : ℝ) ^ j) B) :
    j ≤ gridTop n L H β := by
  have hL' : 1 < (L : ℝ) := by exact_mod_cast (show 1 < L by omega)
  have hbranch : (2 * Real.pi)⁻¹ ≤ H := by
    have hi := inv_lt_one_of_one_lt₀ (show 1 < 2 * Real.pi by linarith [Real.pi_gt_three])
    linarith
  have hΦ := (logLength_strictMonoOn hn).monotoneOn hbranch (hbranch.trans hB) hB
  have he := hr.2.2.2
  rw [Real.log_pow] at he
  apply Nat.le_floor
  exact (le_div_iff₀ (Real.log_pos hL')).mpr (by linarith)

theorem cell_middle {L j J : ℕ} (hL : 4 ≤ L) (hdy : IsDyadic L) (hj : j < J) :
    ∃ z : Site 0 0,
      square ((L ^ j) • z) (L ^ j) ⊆ pointMiddle (0 : Site 0 0) (L ^ J) := by
  have hdiv : 4 ∣ L := by
    obtain ⟨k, rfl⟩ := hdy
    have hk : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> norm_num at hL
    exact Nat.pow_dvd_pow 2 hk
  have hdiv' : 4 ∣ L ^ (J - j) :=
    hdiv.trans (by simpa using Nat.pow_dvd_pow L (show 1 ≤ J - j by omega))
  let k := L ^ (J - j) / 4
  have hk : 4 * k = L ^ (J - j) := by
    rw [mul_comm]
    exact Nat.div_mul_cancel hdiv'
  have hkpos : 0 < k := by
    have hp : 0 < L ^ (J - j) := by positivity
    omega
  have he : L ^ J = L ^ j * (4 * k) := by
    rw [hk, ← pow_add, Nat.add_sub_of_le hj.le]
  have hq : L ^ J / 4 = L ^ j * k := by
    rw [he, show L ^ j * (4 * k) = (L ^ j * k) * 4 by ring]
    omega
  have hh : L ^ J / 2 = 2 * (L ^ j * k) := by
    rw [he, show L ^ j * (4 * k) = (L ^ j * k) * 4 by ring]
    omega
  let z : Site 0 0 := ((k : ZMod 0), (k : ZMod 0))
  refine ⟨z, ?_⟩
  have hz : (L ^ j) • z = squareCorner (0 : Site 0 0) (L ^ J / 4) (L ^ J / 4) := by
    rw [hq]
    simp [z, squareCorner, nsmul_eq_mul]
  rw [hz]
  intro v hv
  unfold pointMiddle
  apply (mem_square_coords).mpr
  obtain ⟨i, hi, q, hq', rfl⟩ := mem_square_coords.mp hv
  have hk' : L ^ j ≤ L ^ j * k := by
    simpa using Nat.mul_le_mul_left (L ^ j) hkpos
  exact ⟨i, by omega, q, by omega, rfl⟩

/-- Projection and translation of a lifted cell, with no repeated sites. -/
theorem lifted_cell_image {R ell : ℕ} (hR : ell ≤ R) (z : Site 0 0) (a : Site R R) :
    let o := a - toTorus R z
    let f := fun v : Site 0 0 => o + toTorus R v
    (square z ell).image f = square a ell ∧ Set.InjOn f (square z ell : Set (Site 0 0)) := by
  dsimp only
  have hcoord (i j : ℕ) :
      a - toTorus R z + toTorus R (squareCorner z i j) = squareCorner a i j := by
    have h : toTorus R (squareCorner z i j) =
        toTorus R z + ((i : ZMod R), (j : ZMod R)) := by
      apply Prod.ext
      · exact (Int.cast_add _ _).trans (by
          change Int.cast (R := ZMod R) (coordInt z.1) +
            Int.cast (R := ZMod R) (Int.ofNat i) = _
          simp [toTorus])
      · exact (Int.cast_add _ _).trans (by
          change Int.cast (R := ZMod R) (coordInt z.2) +
            Int.cast (R := ZMod R) (Int.ofNat j) = _
          simp [toTorus])
    rw [h, ← add_assoc, sub_add_cancel]
    rfl
  constructor
  · ext v
    constructor
    · rintro hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hw
      rw [hcoord]
      exact mem_square_coords.mpr ⟨i, hi, j, hj, rfl⟩
    · intro hv
      obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hv
      exact Finset.mem_image.mpr ⟨squareCorner z i j,
        mem_square_coords.mpr ⟨i, hi, j, hj, rfl⟩, hcoord i j⟩
  · intro v hv w hw he
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_square_coords.mp hv
    obtain ⟨i', hi', j', hj', rfl⟩ := mem_square_coords.mp hw
    change a - toTorus R z + toTorus R (squareCorner z i j) =
      a - toTorus R z + toTorus R (squareCorner z i' j') at he
    rw [hcoord, hcoord] at he
    have h := squareCorner_embedding a hR (a₁ := (⟨i, hi⟩, ⟨j, hj⟩))
      (a₂ := (⟨i', hi'⟩, ⟨j', hj'⟩)) he
    have h₁ := congrArg (fun p : Fin ell × Fin ell => p.1.val) h
    have h₂ := congrArg (fun p : Fin ell × Fin ell => p.2.val) h
    dsimp at h₁ h₂
    rw [h₁, h₂]

theorem amplitude_le {n l : ℕ} (hn : 3 ≤ n) {β B B' : ℝ}
    (hβ : 0 < β) (hB' : 0 < B') (hB : B' ≤ B) :
    0 < spinAmplitude n l β B' ∧ 0 < spinAmplitude n l β B ∧
      spinAmplitude n l β B' ≤ spinAmplitude n l β B := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hν : 0 ≤ spinNu n l := by
    unfold spinNu harmonicExponent
    have h : 0 ≤ (l : ℝ) := Nat.cast_nonneg _
    have h' : 0 ≤ (n : ℝ) - 2 := by linarith
    exact div_nonneg (div_nonneg (mul_nonneg h (by linarith)) h') (by norm_num)
  unfold spinAmplitude
  exact ⟨Real.rpow_pos_of_pos (div_pos hB' hβ) _,
    Real.rpow_pos_of_pos (div_pos (hB'.trans_le hB) hβ) _,
    Real.rpow_le_rpow (by positivity) (by gcongr) hν⟩

end SigmaModel.PointHeatCompare


