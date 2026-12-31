module

public import SigmaModel.Statements.Geom.Mobius
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
Joint smoothness of the half-space action (C3, P2:L4094–4108).

-/

public section

open scoped InnerProductSpace

namespace SigmaModel

private theorem sq_norm_three (v : Amb 3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three]

private theorem sq_norm_two (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

theorem HalfSpaceMobiusSmooth.proof : HalfSpaceMobiusSmooth.Stmt := by
  have hw : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : (E2 × ℝ) × Amb 3 => p.2 i) :=
    fun i => (contDiff_euclidean.1 contDiff_snd) i
  have hy : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : (E2 × ℝ) × Amb 3 => p.1.1 i) :=
    fun i => (contDiff_euclidean.1 (contDiff_fst.comp contDiff_fst)) i
  have hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : (E2 × ℝ) × Amb 3 => p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hσ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : (E2 × ℝ) × Amb 3 => 1 - p.2 2) :=
    contDiff_const.sub (hw 2)
  have hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : (E2 × ℝ) × Amb 3 =>
      (WithLp.toLp 2 ![p.2 0, p.2 1] : E2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact hw 0
    · exact hw 1
  have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : (E2 × ℝ) × Amb 3 =>
      halfSpaceMobiusDenom p.1.1 p.1.2 p.2) :=
    ((contDiff_const.sub hσ).sub ((contDiff_const.mul (hu.inner ℝ
      (contDiff_fst.comp contDiff_fst))))).add
      ((((contDiff_fst.comp contDiff_fst).norm_sq ℝ).add (hη.pow 2)).mul hσ)
  refine ⟨isOpen_ne_fun hd.continuous continuous_const, ?_, ?_, ?_⟩
  · intro y η w hη0
    change halfSpaceMobiusDenom y η w ≠ 0
    apply ne_of_gt
    have hw1 : (w : Amb 3) 0 ^ 2 + (w : Amb 3) 1 ^ 2 + (w : Amb 3) 2 ^ 2 = 1 := by
      rw [← sq_norm_three]; simp
    have hi : inner ℝ (WithLp.toLp 2 ![(w : Amb 3) 0, (w : Amb 3) 1] : E2) y =
        (w : Amb 3) 0 * y 0 + (w : Amb 3) 1 * y 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    unfold halfSpaceMobiusDenom
    simp only [hi, sq_norm_two]
    generalize (w : Amb 3) 0 = a at *
    generalize (w : Amb 3) 1 = b at *
    generalize (w : Amb 3) 2 = c at *
    rcases eq_or_lt_of_le (show c ≤ 1 by nlinarith [sq_nonneg a, sq_nonneg b]) with rfl | hc
    · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      subst ha hb
      norm_num
    · have hs : 0 < 1 - c := by linarith
      have key : (2 - (1 - c) - 2 * (a * y 0 + b * y 1) +
          (y 0 ^ 2 + y 1 ^ 2 + η ^ 2) * (1 - c)) * (1 - c) =
          (a - y 0 * (1 - c)) ^ 2 + (b - y 1 * (1 - c)) ^ 2 + η ^ 2 * (1 - c) ^ 2 := by
        linear_combination -hw1
      have : 0 < (2 - (1 - c) - 2 * (a * y 0 + b * y 1) +
          (y 0 ^ 2 + y 1 ^ 2 + η ^ 2) * (1 - c)) * (1 - c) := by rw [key]; positivity
      exact (pos_iff_pos_of_mul_pos this).2 hs
  · intro p hp
    apply ContDiffAt.contDiffWithinAt
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact (((contDiff_const.mul hη).mul ((hw 0).sub ((hy 0).mul hσ))).contDiffAt).div
        hd.contDiffAt hp
    · exact (((contDiff_const.mul hη).mul ((hw 1).sub ((hy 1).mul hσ))).contDiffAt).div
        hd.contDiffAt hp
    · exact ((hd.sub ((contDiff_const.mul (hη.pow 2)).mul hσ)).contDiffAt).div
        hd.contDiffAt hp
  · intro p hp
    exact (((contDiff_const.mul (hη.pow 2)).contDiffAt).div (hd.contDiffAt.pow 2)
      (pow_ne_zero 2 hp)).contDiffWithinAt

end SigmaModel
