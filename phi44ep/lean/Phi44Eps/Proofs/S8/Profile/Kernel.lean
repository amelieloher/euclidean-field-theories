module

public import Phi44Eps.Proofs.S8.Profile.Weights
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S7.Bounds.ProfileSums

/-!
# Decay of the smoothing kernel and of its second differences

Paper `paper/phi44eps.tex`, line 2564: the kernel `K_R` and its second differences decay faster than any power (e.ferro.heat, line 970). The second difference with a step `z` of any length is a sum of
`|z|₁²` lattice second differences along two paths.
-/

public section

namespace Phi44Eps.Proofs.Comparison

variable {F : Site → ℝ}

/-- The decay of `∇^m K_R`, for all powers. -/
private theorem exists_diff_decay (m k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ (x : Site) (dirs : List (Fin 3)), dirs.length = m →
    R ^ (3 + m) * |iteratedLatticeDiff dirs (smoothingKernel R) x| * wt R k x ≤ C := by
  obtain ⟨C, hC⟩ := heatKernelBounds.1 m 1 one_pos
  refine ⟨|C| * (k.factorial * Real.exp 1), by positivity, fun R hR x dirs hd => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have h1 := hC (R ^ 2) (one_le_pow₀ hR) x dirs hd
  have h2 : (R ^ 2) ^ (-((3 + m : ℝ) / 2)) = (R ^ (3 + m))⁻¹ := by
    rw [KernelBounds.sq_rpow hR0, ← Real.rpow_natCast, ← Real.rpow_neg hR0.le]
    push_cast
    ring_nf
  rw [h2, Real.sqrt_sq hR0.le, one_mul] at h1
  set r : ℝ := siteNorm x / R with hr
  have hr0 : 0 ≤ r := ratio_nonneg hR0 x
  have h3 : wt R k x ≤ k.factorial * Real.exp (1 + r) := by
    have := Real.pow_div_factorial_le_exp (1 + r) (by linarith) k
    rwa [div_le_iff₀' (by positivity)] at this
  have hP : 0 < R ^ (3 + m) := by positivity
  have h4 : R ^ (3 + m) * |iteratedLatticeDiff dirs (smoothingKernel R) x| ≤ |C| * Real.exp (-r) := by
    refine (mul_le_mul_of_nonneg_left (h1.trans (?_ : _ ≤ |C| * (R ^ (3 + m))⁻¹ * Real.exp (-r))) hP.le).trans_eq (by field_simp)
    gcongr
    exact le_abs_self C
  refine (mul_le_mul h4 h3 (wt_pos hR0 k x).le (by positivity)).trans_eq ?_
  have h5 : Real.exp (-r) * Real.exp (1 + r) = Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  rw [← h5]
  ring

theorem exists_kernel_decay (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Site, R ^ 3 * |smoothingKernel R x| * wt R k x ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_diff_decay 0 k
  exact ⟨C, hC, fun R hR x => h R hR x [] rfl⟩

/-! ### Paths -/

private theorem oneNorm_add (x y : Site) : siteOneNorm (x + y) ≤ siteOneNorm x + siteOneNorm y := by
  rw [siteOneNorm, siteOneNorm, siteOneNorm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _

private theorem oneNorm_neg (x : Site) : siteOneNorm (-x) = siteOneNorm x := by simp [siteOneNorm]

private theorem oneNorm_le (x : Site) : (siteOneNorm x : ℝ) ≤ 3 * siteNorm x := by
  have h : (siteOneNorm x : ℝ) = ∑ k, |(x k : ℝ)| := by simp [siteOneNorm, Nat.cast_natAbs]
  rw [h]
  exact (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => KernelBounds.abs_coord_le_siteNorm x i).trans_eq (by simp)

/-- A step towards the origin. -/
private theorem exists_step {p : Site} {n : ℕ} (hp : siteOneNorm p = n + 1) :
    ∃ (i : Fin 3) (q : Site), siteOneNorm q = n ∧ (p = q + Pi.single i 1 ∨ q = p + Pi.single i 1) := by
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! h
    simp [siteOneNorm, h] at hp
  rw [siteOneNorm, Fin.sum_univ_three] at hp
  rcases lt_or_gt_of_ne hi with h | h
  · refine ⟨i, p + Pi.single i 1, ?_, Or.inr rfl⟩
    rw [siteOneNorm, Fin.sum_univ_three]
    fin_cases i <;> simp at h ⊢ <;> omega
  · refine ⟨i, p - Pi.single i 1, ?_, Or.inl (sub_add_cancel _ _).symm⟩
    rw [siteOneNorm, Fin.sum_univ_three]
    fin_cases i <;> simp at h ⊢ <;> omega

/-- A difference along a path of length `|p|₁`. -/
private theorem path_le {x : Site} {A : ℝ} (n : ℕ) : ∀ p : Site, siteOneNorm p = n → (∀ (i : Fin 3) (q : Site), siteOneNorm q ≤ n → |latticeDiff i F (x + q)| ≤ A) →
    |F (x + p) - F x| ≤ n * A := by
  induction n with
  | zero =>
    intro p hp _
    have h : p = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff.1 hp) i (Finset.mem_univ i)
      simpa using this
    simp [h]
  | succ n ih =>
    intro p hp hA
    obtain ⟨i, q, hq, h⟩ := exists_step hp
    have h1 := ih q hq fun i r hr => hA i r (hr.trans n.le_succ)
    have h2 : |F (x + p) - F (x + q)| ≤ A := by
      rcases h with h | h
      · have h3 := hA i q (hq.le.trans n.le_succ)
        rwa [latticeDiff, add_assoc, ← h] at h3
      · have h3 := hA i p hp.le
        rwa [latticeDiff, add_assoc, ← h, abs_sub_comm] at h3
    have h4 := abs_sub_le (F (x + p)) (F (x + q)) (F x)
    push_cast
    linarith

private theorem second_path_le {x z : Site} {A : ℝ} (h : ∀ (i j : Fin 3) (q : Site), siteOneNorm q ≤ 2 * siteOneNorm z → |iteratedLatticeDiff [i, j] F (x + q)| ≤ A) :
    |F (x + z) + F (x - z) - 2 * F x| ≤ siteOneNorm z * (siteOneNorm z * A) := by
  have key := path_le (F := fun y => F (y + z) - F y) (x := x) (A := siteOneNorm z * A) (siteOneNorm z) (-z) (oneNorm_neg z) fun j q hq => ?_
  · have h1 : F (x + -z + z) - F (x + -z) - (F (x + z) - F x) = -(F (x + z) + F (x - z) - 2 * F x) := by
      rw [neg_add_cancel_right, ← sub_eq_add_neg]
      ring
    rwa [h1, abs_neg] at key
  · have h2 : latticeDiff j (fun y => F (y + z) - F y) (x + q) = latticeDiff j F (x + q + z) - latticeDiff j F (x + q) := by
      simp only [latticeDiff, add_right_comm]
      ring
    rw [h2]
    refine path_le (F := latticeDiff j F) (siteOneNorm z) z rfl fun i r hr => ?_
    have h3 := h i j (q + r) ((oneNorm_add q r).trans (by omega))
    rwa [← add_assoc] at h3

/-- The second differences of `K_R`. -/
theorem exists_kernel_second (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x z : Site,
    R ^ 3 * |smoothingKernel R (x + z) + smoothingKernel R (x - z) - 2 * smoothingKernel R x| * wt R k x ≤ C * (siteNorm z ^ 2 / R ^ 2 * wt R k z) := by
  obtain ⟨C, hC, h⟩ := exists_diff_decay 2 k
  refine ⟨9 * (C * 6 ^ k), by positivity, fun R hR x z => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have hx := wt_pos hR0 k x
  have hz := wt_pos hR0 k z
  set A : ℝ := C * 6 ^ k * wt R k z / (R ^ 5 * wt R k x) with hA
  have hA0 : 0 ≤ A := by positivity
  have h1 := second_path_le (F := smoothingKernel R) (x := x) (z := z) (A := A) fun i j q hq => ?_
  · have h2 := oneNorm_le z
    have h0 := Present.siteNorm_nonneg z
    have h3 : (siteOneNorm z : ℝ) * (siteOneNorm z * A) ≤ 3 * siteNorm z * (3 * siteNorm z * A) := by gcongr
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)) hx.le).trans_eq ?_
    rw [hA]
    field_simp
    ring
  · have h2 := h R hR (x + q) [i, j] rfl
    have h3 : wt R k q ≤ 6 ^ k * wt R k z := by
      rw [wt, wt, ← mul_pow]
      refine pow_le_pow_left₀ (by linarith [ratio_nonneg hR0 q]) ?_ k
      have h4 : siteNorm q ≤ 6 * siteNorm z := by
        have h5 : (siteOneNorm q : ℝ) ≤ 2 * siteOneNorm z := by exact_mod_cast hq
        linarith [KernelBounds.siteNorm_le_siteOneNorm q, oneNorm_le z]
      have h6 := div_le_div_of_nonneg_right h4 hR0.le
      rw [mul_div_assoc] at h6
      linarith
    have h4 : wt R k x ≤ wt R k (x + q) * (6 ^ k * wt R k z) := by
      have h5 := wt_add hR0 k (x + q) (-q)
      rw [add_neg_cancel_right, wt_neg] at h5
      exact h5.trans (mul_le_mul_of_nonneg_left h3 (wt_pos hR0 k _).le)
    rw [hA, le_div_iff₀ (by positivity)]
    calc |iteratedLatticeDiff [i, j] (smoothingKernel R) (x + q)| * (R ^ 5 * wt R k x)
        ≤ |iteratedLatticeDiff [i, j] (smoothingKernel R) (x + q)| * (R ^ 5 * (wt R k (x + q) * (6 ^ k * wt R k z))) := by gcongr
      _ = R ^ (3 + 2) * |iteratedLatticeDiff [i, j] (smoothingKernel R) (x + q)| * wt R k (x + q) * (6 ^ k * wt R k z) := by ring
      _ ≤ C * (6 ^ k * wt R k z) := by gcongr
      _ = C * 6 ^ k * wt R k z := by ring

end Phi44Eps.Proofs.Comparison
