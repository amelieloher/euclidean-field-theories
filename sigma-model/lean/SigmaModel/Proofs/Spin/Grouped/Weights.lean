module

public import SigmaModel.Statements.Spin.Errors
public import SigmaModel.Proofs.Tools.TorusDist.Sums
public import SigmaModel.Proofs.Tools.TorusDist.Distance

/-! Summable spatial weights and the ancestor-square bound, L3570 and L3595–L3600. -/

public section

namespace SigmaModel.SpinGrouped

noncomputable section

def weight (d : ℝ) : ℝ := (1 + d) ^ (-5 : ℝ)

theorem weight_nonneg {d : ℝ} (hd : 0 ≤ d) : 0 ≤ weight d :=
  Real.rpow_nonneg (by positivity) _

theorem weight_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : weight b ≤ weight a :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)

theorem decay_eq {d : ℝ} (hd : 0 ≤ d) : spinDecay d = weight d * weight d := by
  unfold spinDecay weight
  rw [← Real.rpow_add (by positivity), show (-5 : ℝ) + -5 = -(10 : ℝ) by norm_num,
    Real.rpow_neg (by positivity)]
  norm_num

theorem decay_le_weight {d : ℝ} (hd : 0 ≤ d) : spinDecay d ≤ weight d := by
  rw [decay_eq hd]
  apply mul_le_of_le_one_right (weight_nonneg hd)
  simpa [weight] using weight_anti (a := 0) (by norm_num) hd

theorem weight_sum : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {G : Type} [AddCommGroup G] (T : Periods G) (o : G),
      Summable (fun y => weight (T.dist o y)) ∧ (∑' y, weight (T.dist o y)) ≤ C := by
  let C := max 1 (2^5 * (4 * ∑' r : ℕ, (1 + (r : ℝ)) ^ (-4 : ℝ)))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro G _ T o
  obtain ⟨hs, hsum⟩ := Tools.sum_poly_graphDist (p := -5) (by norm_num) T o
  have hw (y : G) : weight (T.dist o y) ≤
      2^5 * (1 + (T.graphDist o y : ℝ)) ^ (-5 : ℝ) := by
    have h := Tools.graphDist_le_two_dist T o y
    have hd := Tools.dist_nonneg T o y
    calc
      _ ≤ ((1 + (T.graphDist o y : ℝ)) / 2) ^ (-5 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      _ = _ := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
          show (2 : ℝ) ^ (5 : ℝ) = 2^5 by norm_num, div_inv_eq_mul, mul_comm]
  have hs' := (hs.mul_left (2^5 : ℝ)).of_nonneg_of_le
    (fun y => weight_nonneg (Tools.dist_nonneg T o y)) hw
  refine ⟨hs', (hs'.tsum_le_tsum hw (hs.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (by simpa only [show (-5 : ℝ)+1 = -4 by norm_num]
    using hsum) (by positivity)).trans (le_max_right _ _)

theorem ancestor_convolution {G I : Type} [Fintype G] [DecidableEq G]
    (s : Finset I) (o : I → G) (c : I → ℝ) (h : G → G → ℝ)
    (hh : ∀ y z, 0 ≤ h y z) (C : ℝ) (hC : 0 ≤ C)
    (hr : ∀ y, ∑ z, h y z ≤ C) (hc : ∀ z, ∑ y, h y z ≤ C) :
    let Γ := fun z => ∑ x ∈ s, if o x = z then |c x| else 0
    let W := fun y => ∑ x ∈ s, |c x| * h y (o x)
    ∑ y, W y ^ 2 ≤ C^2 * ∑ z, Γ z ^ 2 := by
  classical
  intro Γ W
  have he (y : G) : W y = ∑ z, h y z * Γ z := by
    dsimp [W, Γ]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_eq_single (o x)]
    · simp [mul_comm]
    · intro z hz hne
      simp [Ne.symm hne]
    · simp
  have hy (y : G) : W y ^ 2 ≤ C * ∑ z, h y z * Γ z ^ 2 := by
    rw [he]
    refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (s := Finset.univ) (r := fun z => h y z * Γ z)
      (f := fun z => h y z) (g := fun z => h y z * Γ z ^ 2) ?_ ?_ ?_).trans ?_
    · intro z _
      exact hh y z
    · intro z _
      exact mul_nonneg (hh y z) (sq_nonneg _)
    · intro z _
      ring_nf
      exact le_rfl
    · exact mul_le_mul_of_nonneg_right (hr y) (Finset.sum_nonneg fun z _ =>
        mul_nonneg (hh y z) (sq_nonneg _))
  calc
    _ ≤ ∑ y, C * ∑ z, h y z * Γ z ^ 2 := Finset.sum_le_sum fun y _ => hy y
    _ = C * ∑ z, (∑ y, h y z) * Γ z ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ C * ∑ z, C * Γ z^2 := by
      gcongr with z
      exact hc z
    _ = _ := by rw [← Finset.mul_sum]; ring

end

end SigmaModel.SpinGrouped

