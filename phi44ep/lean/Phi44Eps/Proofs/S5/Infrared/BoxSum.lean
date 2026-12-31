module

public import Phi44Eps.Defs.Core.Kernels
import Phi44Eps.Proofs.Foundations.Pressure.Cubes
import Phi44Eps.Proofs.S5.KernelBounds.Kinetic

/-!
# The sum of `A⁻¹` over a box

Paper `paper/phi44eps.tex`, line 1101. The shell `[-(n+1),n+1]³ ∖ [-n,n]³` has at most `26(n+1)²` sites, all of norm at least `n+1`, and `α ≥ 1`; so `∑_{x ∈ [-n,n]³} A⁻¹(x) ≤ C n^α` with an absolute constant.
-/

public section

open Finset

namespace Phi44Eps.Proofs.Infrared

theorem mem_box_iff {n : ℕ} {x : Site} : x ∈ box n ↔ ∀ k, |x k| ≤ (n : ℤ) := by
  simp only [box, Fintype.mem_piFinset, mem_Icc, abs_le]

theorem abs_coord_le_siteNorm (x : Site) (k : Fin 3) : |(x k : ℝ)| ≤ siteNorm x := by
  have h := PiLp.norm_apply_le (siteToSpace x) k
  simpa [siteToSpace, siteNorm] using h

private theorem le_siteNorm_of_notMem_box {n : ℕ} {x : Site} (hx : x ∉ box n) : (n : ℝ) + 1 ≤ siteNorm x := by
  rw [mem_box_iff] at hx
  push Not at hx
  obtain ⟨k, hk⟩ := hx
  have h : ((n : ℤ) + 1 : ℤ) ≤ |x k| := hk
  have h' : ((n : ℝ) + 1) ≤ |(x k : ℝ)| := by exact_mod_cast h
  exact h'.trans (abs_coord_le_siteNorm x k)

private theorem box_subset_succ (n : ℕ) : box n ⊆ box (n + 1) := fun x hx => by
  rw [mem_box_iff] at hx ⊢
  exact fun k => (hx k).trans (by push_cast; linarith)

private theorem card_shell (n : ℕ) : (#(box (n + 1) \ box n) : ℝ) ≤ 26 * ((n : ℝ) + 1) ^ 2 := by
  rw [card_sdiff_of_subset (box_subset_succ n), Nat.cast_sub (card_le_card (box_subset_succ n)), Pressure.card_box, Pressure.card_box]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- A function that is at most `C|x|^{α-3}` away from the origin, and at most `C` there, has at most the sum `27 C n^α` over `[-n,n]³`, if `1 ≤ α ≤ 3`. -/
private theorem sum_box_le {G : Site → ℝ} {C α : ℝ} (hC : 0 ≤ C) (h1 : 1 ≤ α) (h3 : α ≤ 3) (h0 : G 0 ≤ C) (hG : ∀ x, x ≠ 0 → G x ≤ C * siteNorm x ^ (α - 3)) (n : ℕ) :
    ∑ x ∈ box n, G x ≤ C + 26 * C * (n * (n : ℝ) ^ (α - 1)) := by
  induction n with
  | zero =>
    have hb : box 0 = {0} := by
      ext x
      simp [mem_box_iff, funext_iff]
    simpa [hb] using h0
  | succ n ih =>
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hshell : ∑ x ∈ box (n + 1) \ box n, G x ≤ 26 * C * ((n : ℝ) + 1) ^ (α - 1) := by
      have hpt : ∀ x ∈ box (n + 1) \ box n, G x ≤ C * ((n : ℝ) + 1) ^ (α - 3) := fun x hx => by
        have hx' := (mem_sdiff.1 hx).2
        have h0' : x ≠ 0 := fun h => hx' (by rw [h, mem_box_iff]; simp)
        exact (hG x h0').trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn (le_siteNorm_of_notMem_box hx') (by linarith)) hC)
      refine (sum_le_card_nsmul _ _ _ hpt).trans ?_
      rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (card_shell n) (by positivity)).trans (le_of_eq ?_)
      have hp : ((n : ℝ) + 1) ^ (α - 1) = ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ (α - 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hn]
        norm_num
        ring_nf
      rw [hp]
      ring
    have hmono : (n : ℝ) ^ (α - 1) ≤ ((n : ℝ) + 1) ^ (α - 1) := Real.rpow_le_rpow n.cast_nonneg (by linarith) (by linarith)
    have hmono' : 26 * C * (n * (n : ℝ) ^ (α - 1)) ≤ 26 * C * (n * ((n : ℝ) + 1) ^ (α - 1)) := by gcongr
    rw [← sum_sdiff (box_subset_succ n)]
    push_cast
    linarith only [hshell, hmono', ih]

/-- `∑_{x ∈ [-n,n]³} A⁻¹(x) ≤ C n^α` for `n ≥ 1`, with an absolute constant. -/
theorem exists_sum_box_greenKernel_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ n : ℕ, 1 ≤ n → ∑ x ∈ box n, greenKernel ε x ≤ C * (n : ℝ) ^ alphaExp ε := by
  obtain ⟨c, hc, C, H⟩ := kineticKernelBounds
  have hC : 0 ≤ C := by
    obtain ⟨-, -, -, h1, h2⟩ := H 0 ⟨le_rfl, by norm_num⟩
    linarith
  refine ⟨27 * C, by positivity, fun ε hε n hn => ?_⟩
  obtain ⟨H1, -, -, -, H2⟩ := H ε hε
  have hα : 1 ≤ alphaExp ε ∧ alphaExp ε ≤ 3 := by
    unfold alphaExp
    constructor <;> linarith [hε.1, hε.2]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n : ℝ) * (n : ℝ) ^ (alphaExp ε - 1) = (n : ℝ) ^ alphaExp ε := by
    rw [Real.rpow_sub_one (by positivity)]
    field_simp
  have h := sum_box_le hC hα.1 hα.2 H2 (fun x hx => (H1 x hx).2.2.2) n
  rw [hp] at h
  have h1 : 1 ≤ (n : ℝ) ^ alphaExp ε := Real.one_le_rpow hn1 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hC]

end Phi44Eps.Proofs.Infrared
