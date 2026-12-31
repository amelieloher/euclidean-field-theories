module

public import SigmaModel.Proofs.Bg.Lattice.Paths.ShellSum
public import SigmaModel.Defs.Compact.Grid

/-!
# Radial sums on bonds (P2:L901–904)
The two endpoint maps give a bound from the site shell estimate.
-/

public section

namespace SigmaModel.Compact

theorem bond_radial_sum {R : ℕ} [NeZero R] (x : Site R R)
    (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j)
    (hs : Summable fun j : ℕ => ((j : ℝ) + 1) * f j) :
    ∑ e : Bond R, f (bondDistance x e) ≤
      16 * ∑' j : ℕ, ((j : ℝ) + 1) * f j := by
  classical
  have h := (Bg.TorusShellSum.proof R R x f hf hs).2
  rw [tsum_fintype] at h
  calc
    _ ≤ ∑ e : Bond R, (f (siteDist x e.1) + f (siteDist x e.tip)) := by
      apply Finset.sum_le_sum
      intro e _
      unfold bondDistance
      rcases le_total (siteDist x e.1) (siteDist x e.tip) with he | he
      · rw [min_eq_left he]; linarith [hf (siteDist x e.tip)]
      · rw [min_eq_right he]; linarith [hf (siteDist x e.1)]
    _ = ∑ i : Fin 2, ∑ y : Site R R,
        (f (siteDist x y) + f (siteDist x (y + step R R i))) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    _ = 4 * ∑ y : Site R R, f (siteDist x y) := by
      simp only [Finset.sum_add_distrib]
      have he (i : Fin 2) :
          (∑ y : Site R R, f (siteDist x (y + step R R i))) =
            ∑ y : Site R R, f (siteDist x y) :=
        Equiv.sum_comp (Equiv.addRight (step R R i)) (fun y => f (siteDist x y))
      simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := by linarith

/-- The exponentially weighted shell series has mass at most six times the inverse rate squared. -/
theorem exp_shell_mass {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) * Real.exp (-a * j)) ∧
    (∑' j : ℕ, ((j : ℝ) + 1) * Real.exp (-a * j)) ≤ 6 * a⁻¹ ^ 2 := by
  let r := Real.exp (-a / 2)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he (j : ℕ) : r ^ j = Real.exp (-a * j / 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hle (j : ℕ) :
      ((j : ℝ) + 1) * Real.exp (-a * j) ≤ (2 / a) * r ^ j := by
    have h₁ : a / 2 * (↑j + 1) ≤ Real.exp (a * j / 2) := by
      linarith [Real.add_one_le_exp (a * j / 2)]
    have h₂ : (↑j + 1 : ℝ) ≤ (2 / a) * Real.exp (a * j / 2) := by
      rw [show 2 / a * Real.exp (a * ↑j / 2) =
        (2 * Real.exp (a * ↑j / 2)) / a by ring]
      apply (le_div_iff₀ ha).mpr
      nlinarith
    rw [he]
    calc
      _ ≤ ((2 / a) * Real.exp (a * j / 2)) * Real.exp (-a * j) :=
        mul_le_mul_of_nonneg_right h₂ (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hg := (summable_geometric_of_lt_one hr.le hr').mul_left (2 / a)
  have hs := hg.of_nonneg_of_le (fun j => by positivity) hle
  refine ⟨hs, (hs.tsum_le_tsum hle hg).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr.le hr']
  have hrb : r * (1 + a / 2) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a / 2)) hr.le
    have heq : r * Real.exp (a / 2) = 1 := by
      dsimp [r]
      rw [← Real.exp_add, show -a / 2 + a / 2 = 0 by ring, Real.exp_zero]
    rw [heq] at h
    linarith
  have hinv : (1 - r)⁻¹ ≤ 3 / a := by
    rw [inv_eq_one_div, div_le_div_iff₀ (sub_pos.mpr hr') ha]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr'.le) (sub_nonneg.mpr ha'.le)]
  calc
    _ ≤ (2 / a) * (3 / a) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by ring

end SigmaModel.Compact
