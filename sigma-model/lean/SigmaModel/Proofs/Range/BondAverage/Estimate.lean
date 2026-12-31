module

public import SigmaModel.Proofs.Range.BondAverage.Spin
public import SigmaModel.Proofs.Range.BondAverage.Telescoping

/-! The long-chord bound for spatial heat averages, P2:L6398–6402. -/

public section

open MeasureTheory

namespace SigmaModel.BondAverage

noncomputable section

variable {R n : ℕ} [NeZero R] {β : ℝ}

/-- Adding m successive translated heat reads telescopes the spin differences. -/
theorem sum_heatRead_chord (t : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m,
      heatRead t (chordLp (R := R) (n := n) 2 β 1) (j • step R R 1)) =
      heatRead t (chordLp 2 β m) 0 := by
  classical
  simp only [heatRead, chordLp, one_nsmul, zero_add]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.smul_sum]
  congr 1
  have he (j : ℕ) : j • step R R 1 + y + step R R 1 =
      (j + 1) • step R R 1 + y := by rw [succ_nsmul]; abel
  simp_rw [he]
  rw [Finset.sum_range_sub']
  simp [add_comm]

private theorem diff_bound (hk : RelaxBondLatticeKernel.Stmt) (hR : 3 ≤ R) (hn : 0 < n)
    {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (h : ∀ x : Site R R, ‖chordLp (n := n) 2 β 1 x‖ ≤ B) (x : Site R R) :
    ‖heatRead T (chordLp (n := n) 2 β 1) (x + step R R 1) -
      heatRead T (chordLp (n := n) 2 β 1) x‖ ≤ B / √T := by
  let u (t : ℝ) := heatRead t (chordLp (R := R) (n := n) 2 β 1)
  have he : move (R := R) (1, true) = step R R 1 := by simp [move]
  have hd := heat_difference_sq_le (move (R := R)) (1, true) u
    (fun t ht y => heatRead_deriv hk hR _ y ht)
    (fun t _ y z => norm_heatRead_chord hn 2 t 1 y z)
    (fun t _ y z => norm_diff_heatRead_chord hn t 1 y z _) hT.le x
  rw [he] at hd
  change T * ‖u T (x + step R R 1) - u T x‖ ^ 2 ≤
    ‖heatRead 0 (chordLp (n := n) 2 β 1) x‖ ^ 2 at hd
  rw [heatRead_zero hk hR] at hd
  have hsq := hd.trans (pow_le_pow_left₀ (norm_nonneg _) (h x) 2)
  apply (le_div_iff₀ (Real.sqrt_pos.2 hT)).2
  apply (sq_le_sq₀ (by positivity) hB).mp
  rw [mul_pow, Real.sq_sqrt hT.le, mul_comm]
  exact hsq

/-- Uniform L² bound with long-chord moment and heat-smoothing errors. -/
theorem heatRead_average_le (hk : RelaxBondLatticeKernel.Stmt) (hR : 3 ≤ R)
    (hn : 0 < n) {T B C : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (m : ℕ) (hm : 0 < m)
    (hshort : ∀ x : Site R R, ‖chordLp (n := n) 2 β 1 x‖ ≤ B)
    (hlong : ∀ x : Site R R, ‖chordLp (n := n) 2 β m x‖ ≤ C) :
    ‖heatRead T (chordLp (R := R) (n := n) 2 β 1) 0‖ ≤ C / m + m * (B / √T) := by
  let u (j : ℕ) := heatRead T (chordLp (n := n) 2 β 1) (j • step R R 1)
  have hd (j : ℕ) : ‖u (j+1) - u j‖ ≤ B / √T := by
    simpa only [u, succ_nsmul, add_comm (step R R 1)] using
      diff_bound hk hR hn hT hB hshort (j • step R R 1)
  have h := initial_norm_le u (by positivity : 0 ≤ B / √T) hd m hm
  dsimp only [u] at h
  rw [zero_nsmul, sum_heatRead_chord] at h
  exact h.trans (add_le_add_left
    (div_le_div_of_nonneg_right (norm_heatRead_le hk hR hT.le _ 0 hlong)
      (Nat.cast_nonneg m)) _)

end

end SigmaModel.BondAverage
