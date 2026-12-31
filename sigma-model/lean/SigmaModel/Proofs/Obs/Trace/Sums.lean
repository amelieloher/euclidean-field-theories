module

public import SigmaModel.Proofs.Obs.Trace.CenterError
public import SigmaModel.Proofs.Obs.Trace.Image

/-! Uniform sums of image and centering errors over the chain (L913-L924). -/

public section

open scoped Matrix

namespace SigmaModel.ObsTrace

private theorem geometric_tail_sum {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (m : ℕ) :
    ∑ h ∈ Finset.range m, q ^ (m - h) ≤ (1 - q)⁻¹ := by
  calc
    _ ≤ ∑ h ∈ Finset.range m, q ^ (m - 1 - h) :=
      Finset.sum_le_sum fun h _ => pow_le_pow_of_le_one h0 h1.le (by omega)
    _ = ∑ h ∈ Finset.range m, q ^ h := Finset.sum_range_reflect (fun h => q ^ h) m
    _ ≤ ∑' h : ℕ, q ^ h :=
      (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun h _ => pow_nonneg h0 h)
    _ = _ := tsum_geometric_of_lt_one h0 h1

private theorem nat_le_pow {L : ℕ} (hL : 2 ≤ L) (m : ℕ) : m ≤ L ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : 0 < L ^ m := pow_pos (by omega) _
    rw [pow_succ]
    calc
      m + 1 ≤ L ^ m * 2 := by omega
      _ ≤ L ^ m * L := Nat.mul_le_mul_left _ hL

namespace TraceTower
variable (D : TraceTower)

abbrev squareChain (w j : ℕ) [NeZero D.L] [NeZero w] : TorusChain :=
  rectChain (towerSide D.L w j) (towerSide D.L w j)

theorem square_compatible (w j : ℕ) [NeZero D.L] [NeZero w] :
    (D.squareChain w j).IsCompatible D.grid j :=
  rectChain_isCompatible D.φ D.L _ _ j (fun _ hi => towerSide_eq_mul D.L w hi)
    (fun _ hi => towerSide_eq_mul D.L w hi)

@[expose] noncomputable def imageBudget : ℝ :=
  D.B * D.M * D.B * DriftHighPrediction.latticeExpSum (D.a / 2) /
    (1 - Real.exp (-(D.a / 2)))

@[expose] noncomputable def centerBudget : ℝ :=
  3 * D.B * D.M * D.B / (1 - ((D.L : ℝ) ^ 2)⁻¹)

theorem imageBudget_nonneg : 0 ≤ D.imageBudget := by
  have := D.row_pos
  have := D.cov_pos
  have ha := D.rate_pos
  have hS := DriftHighPrediction.latticeExpSum_pos (half_pos ha)
  have he : Real.exp (-(D.a / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  unfold imageBudget
  positivity

theorem centerBudget_nonneg : 0 ≤ D.centerBudget := by
  have := D.row_pos
  have := D.cov_pos
  have hL : (4 : ℝ) ≤ D.L := by exact_mod_cast D.large
  have hq : ((D.L : ℝ) ^ 2)⁻¹ < 1 := by
    apply inv_lt_one_of_one_lt₀
    nlinarith
  unfold centerBudget
  positivity

theorem image_total (k m w : ℕ) [NeZero D.L] [NeZero w] (x : Lattice) :
    |∑ h ∈ Finset.range m, torusPredVar D.grid D.C k h
        (Periods.square (D.L ^ m * w) (D.L ^ m * w))
        ((Periods.square (D.L ^ m * w) (D.L ^ m * w)).proj x) -
      ∑ h ∈ Finset.range m, predVar D.grid D.C k h x| ≤ D.imageBudget := by
  let X := D.squareChain w (k + m)
  let q := Real.exp (-(D.a / 2))
  let B := D.B * D.M * D.B * DriftHighPrediction.latticeExpSum (D.a / 2)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by have := D.rate_pos; linarith)
  have hB : 0 ≤ B := by
    have := D.row_pos
    have := D.cov_pos
    have := DriftHighPrediction.latticeExpSum_pos (half_pos D.rate_pos)
    dsimp [B]
    positivity
  have hX := D.square_compatible w (k + m)
  let y := (X.per k).proj x
  have hterm (h : ℕ) (hh : h < m) :
      |D.foldedVariance X k h y y - D.varianceKernel k h x x| ≤ B * q ^ (m - h) := by
    let n := towerSide D.L w (k + m) (k + h)
    have hn : (m - h : ℕ) ≤ n := by
      dsimp [n, towerSide]
      rw [Nat.add_sub_add_left]
      exact (nat_le_pow (by have := D.large; omega) _).trans (Nat.le_mul_of_pos_right _
        (NeZero.pos w))
    have hLong : (X.per (k + h)).Long n :=
      Periods.long_square n n n le_rfl le_rfl
    have he := D.image_error X hX (show k + h < k + m by omega) hLong x
    refine he.trans ?_
    dsimp [q]
    rw [← Real.exp_nat_mul]
    have hExp : Real.exp (-(D.a / 2) * (n : ℝ)) ≤
        Real.exp ((m - h : ℕ) * (-(D.a / 2))) := by
      apply Real.exp_le_exp.mpr
      have hh' : ((m - h : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      have ha := D.rate_pos
      have hm := mul_le_mul_of_nonpos_right hh' (by linarith : -(D.a / 2) ≤ 0)
      rw [mul_comm (n : ℝ)] at hm
      exact hm
    dsimp [B]
    calc
      _ = D.B * D.M * D.B * DriftHighPrediction.latticeExpSum (D.a / 2) *
          Real.exp (-(D.a / 2) * (n : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hExp hB
  have hsum : |∑ h ∈ Finset.range m, D.foldedVariance X k h y y -
        ∑ h ∈ Finset.range m, D.varianceKernel k h x x| ≤ D.imageBudget := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ h ∈ Finset.range m, |D.foldedVariance X k h y y - D.varianceKernel k h x x| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ Finset.range m, B * q ^ (m - h) :=
        Finset.sum_le_sum fun h hh => hterm h (Finset.mem_range.mp hh)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (geometric_tail_sum hq0 hq1 m) hB).trans_eq
          (by change B * (1 - q)⁻¹ = B / (1 - q); exact (div_eq_mul_inv _ _).symm)
  suffices H : ∀ n : ℕ, towerSide D.L w (k + m) k = n →
      |∑ h ∈ Finset.range m, torusPredVar D.grid D.C k h (Periods.square n n)
          ((Periods.square n n).proj x) - ∑ h ∈ Finset.range m, predVar D.grid D.C k h x| ≤
        D.imageBudget by
    exact H _ (by simp [towerSide])
  intro n hn
  subst n
  exact hsum

noncomputable def squareGreen (w j : ℕ) [NeZero D.L] [NeZero w] :
    GreenFamily D (D.squareChain w j) where
  G i := greenMatrix (towerSide D.L w j i) (D.κ i)
  left i := green_left (D.form i)
  right i := green_right (D.form i)
  project i := green_project (D.κ i)
  symmetric i := green_symmetric (D.κ i)

private theorem green_eq_zero {s : ℕ} [NeZero s] (hs : s = 1) (κ : Lattice → ℝ) :
    greenMatrix s κ = 0 := by subst s; exact green_side_one κ

private theorem center_total (k m : ℕ) [NeZero D.L]
    (x : (D.squareChain 1 (k + m)).Grp k) :
    |∑ h ∈ Finset.range m, D.foldedVariance (D.squareChain 1 (k + m)) k h x x -
      ∑ h ∈ Finset.range m, GreenFamily.contribution D (D.squareChain 1 (k + m)) k h x x| ≤
        D.centerBudget := by
  let X := D.squareChain 1 (k + m)
  let q := ((D.L : ℝ) ^ 2)⁻¹
  let B := 3 * D.B * D.M * D.B
  have hL : (4 : ℝ) ≤ D.L := by exact_mod_cast D.large
  have hL0 : (0 : ℝ) < D.L := by linarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have hB : 0 ≤ B := by have := D.row_pos; have := D.cov_pos; dsimp [B]; positivity
  have hcard : (Fintype.card (X.Grp k) : ℝ) = (D.L : ℝ) ^ (2 * m) := by
    change (Fintype.card (Site (towerSide D.L 1 (k + m) k)
      (towerSide D.L 1 (k + m) k)) : ℝ) = _
    rw [Bg.TorusGreenLemmas.site_card]
    simp only [towerSide, Nat.add_sub_cancel_left, mul_one, Nat.cast_pow]
    rw [← pow_add, show m + m = 2 * m by omega]
  have hX := D.square_compatible 1 (k + m)
  have hterm (h : ℕ) (hh : h < m) :
      |D.foldedVariance X k h x x - GreenFamily.contribution D X k h x x| ≤
        B * q ^ (m - h) := by
    have he := D.contribution_error X hX (show k + h < k + m by omega) x
    rw [abs_sub_comm, hcard] at he
    refine he.trans_eq ?_
    have hexp : ((D.L : ℝ) ^ (2 * m))⁻¹ * (D.L : ℝ) ^ (2 * h) =
        q ^ (m - h) := by
      rw [show 2 * m = 2 * (m - h) + 2 * h by omega, pow_add, mul_inv, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hL0.ne'), mul_one, pow_mul, inv_pow]
    dsimp [B]
    rw [← hexp]
    ring
  change |∑ h ∈ Finset.range m, D.foldedVariance X k h x x -
      ∑ h ∈ Finset.range m, GreenFamily.contribution D X k h x x| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ h ∈ Finset.range m,
        |D.foldedVariance X k h x x - GreenFamily.contribution D X k h x x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ Finset.range m, B * q ^ (m - h) :=
      Finset.sum_le_sum fun h hh => hterm h (Finset.mem_range.mp hh)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (geometric_tail_sum hq0 hq1 m) hB).trans_eq
        (by change B * (1 - q)⁻¹ = B / (1 - q); exact (div_eq_mul_inv _ _).symm)

theorem terminal_variance (B : ℝ)
    (hB : 0 ≤ B) (hdiag : ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      ∀ κ : Lattice → ℝ, IsForm D.F κ → ∀ x : Site s s,
        |greenMatrix s κ x x - Real.log s / (2 * Real.pi)| ≤ B)
    (k m : ℕ) [NeZero D.L] :
    ∀ x : Site (D.L ^ m * 1) (D.L ^ m * 1),
      |∑ h ∈ Finset.range m, torusPredVar D.grid D.C k h
          (Periods.square (D.L ^ m * 1) (D.L ^ m * 1)) x -
        m * Real.log D.L / (2 * Real.pi)| ≤ D.centerBudget + B := by
  by_cases hm : m = 0
  · subst m
    intro x
    simpa only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_div,
      sub_zero, abs_zero] using add_nonneg D.centerBudget_nonneg hB
  let X := D.squareChain 1 (k + m)
  let E := D.squareGreen 1 (k + m)
  let s := towerSide D.L 1 (k + m) k
  have hs : 3 ≤ s := by
    dsimp [s, towerSide]
    rw [Nat.add_sub_cancel_left, mul_one]
    exact (show 3 ≤ D.L by have := D.large; omega).trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right D.side_pos (by omega : 1 ≤ m))
  have hTel := E.telescope (D.square_compatible 1 (k + m)) (le_rfl : k + m ≤ k + m)
  have hG0 : E.G (k + m) = 0 := by
    change greenMatrix (towerSide D.L 1 (k + m) (k + m)) (D.κ (k + m)) = 0
    exact green_eq_zero (by simp [towerSide]) _
  have hres : E.residual k m = 0 := by
    change centerMatrix (X.Grp k) * D.foldedRow X k m * E.G (k + m) *
      (D.foldedRow X k m)ᵀ * centerMatrix (X.Grp k) = 0
    rw [hG0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  rw [hres, add_zero] at hTel
  have hg (x : X.Grp k) :
      |∑ h ∈ Finset.range m, D.foldedVariance X k h x x -
        m * Real.log D.L / (2 * Real.pi)| ≤ D.centerBudget + B := by
    have hd := congrArg (fun M : Matrix (X.Grp k) (X.Grp k) ℝ => M x x) hTel
    simp only [Matrix.sum_apply] at hd
    have hslog : Real.log s = m * Real.log D.L := by
      simp only [s, towerSide, Nat.add_sub_cancel_left, mul_one, Nat.cast_pow, Real.log_pow]
    have hG : |E.G k x x - m * Real.log D.L / (2 * Real.pi)| ≤ B := by
      rw [← hslog]
      exact hdiag s hs (D.κ k) (D.form k) x
    calc
      _ ≤ |∑ h ∈ Finset.range m, D.foldedVariance X k h x x - E.G k x x| +
          |E.G k x x - m * Real.log D.L / (2 * Real.pi)| := abs_sub_le _ _ _
      _ ≤ _ := by
        rw [hd] at hG ⊢
        exact add_le_add (D.center_total k m x) hG
  suffices H : ∀ n : ℕ, towerSide D.L 1 (k + m) k = n → ∀ x : Site n n,
      |∑ h ∈ Finset.range m, torusPredVar D.grid D.C k h (Periods.square n n) x -
        m * Real.log D.L / (2 * Real.pi)| ≤ D.centerBudget + B by
    exact H _ (by simp [towerSide])
  intro n hn
  subst n
  exact hg

end TraceTower
end SigmaModel.ObsTrace
