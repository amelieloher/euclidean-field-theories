module

public import Phi44.Statements.S7.ConsecutiveLevels
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.S7.ReferenceCompose
import Phi44.Proofs.S8b.Coef.CubicContractionBound
import Phi44.Proofs.S8b.Coef.StepNConsecutive
import Phi44.Proofs.S7.Levels.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive cubic contractions

Changing the short and long lines and both profiles gives a pointwise
difference with exponential decay in the coarse displacement (paper
lines 2138–2144).
-/

open Matrix Real

namespace Phi44.Proofs

/-- At fixed mass and stiffness the two consecutive cubic contractions
differ by a power of the fine scale, with exponential localization. -/
public theorem coef_stepS_consecutive
    (href : GaussianReference.Stmt) (hlevels : ConsecutiveLevels.Stmt)
    (hr : ReferenceChain.Stmt) (hc : ReferenceChain.compose.Stmt) :
    ∃ r > (0 : ℝ), ∀ ϱ ∈ Set.Ioc (0 : ℝ) r, ∀ (b : ℕ) [NeZero b], 64 ≤ b → Odd b →
      ∃ c > (0 : ℝ), ∃ a > (0 : ℝ), ∃ K > (0 : ℝ), ∀ (N : ℕ) [NeZero N], Even N →
        ∀ (m : ℕ), 1 ≤ m → ∀ (t : ℝ), t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹ →
        1 ≤ t * ((b * N : ℕ) : ℝ) ^ 2 → ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2,
        ∀ u v : TorusSite N,
        |stepS b m N ν t u v - stepS b (m - 1) N ν t u v| ≤
          K * ((b : ℝ) ^ m) ^ (-c) * exp (-a * torusDist1 u v) := by
  obtain ⟨r, hr₀, h⟩ := coef_consecutive_step_factors href hlevels hc
  refine ⟨r, hr₀, ?_⟩
  intro ϱ hϱ b _ hb ho
  obtain ⟨c, hc₀, α, hα, U₀, hU₀, B, hB, _, h⟩ := h ϱ hϱ b hb ho
  let U := 1 + 2 * U₀
  let S := (2 * (1 - exp (-(α / 2)))⁻¹) ^ 4
  have hS : 0 < S := by
    have hh := exp_lt_one_iff.mpr (show -(α / 2) < 0 by linarith)
    dsimp [S]
    positivity
  have hU₁ : 1 ≤ U := by dsimp [U]; linarith
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  refine ⟨c, hc₀, α / 2 * b, mul_pos (half_pos hα) hb₀,
    42 * U ^ 7 * B * S ^ 8, by positivity, ?_⟩
  intro N _ hN m hm t ht hsize ν hν u v
  let δ₀ := B * ((b : ℝ) ^ m) ^ (-c)
  let δ := 2 * δ₀
  have hδ₀ : 0 ≤ δ₀ := by dsimp [δ₀]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hνpos : 0 < ν := by linarith [hν.1]
  obtain ⟨hP, hPd, hJ, hJd, hG, hGd, hC, hCd⟩ := h N hN m hm t ht hsize ν hν
  let P k := quarticProfile b k (b * N) ν t
  let J k := refJ b k N ν t
  let G k := refGamma b k N ν t
  let C k := refCov b k (b * N) ν t
  let L k := C k - G k
  let d (x y : TorusSite (b * N)) := (torusDist1 x y : ℝ)
  have hE (x y : TorusSite (b * N)) : exp (-α * d x y) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Nat.cast_nonneg _))
  have hΓbound (k : ℕ) (x y : TorusSite (b * N)) : |G k x y| ≤ U₀ :=
    (hG k x y).trans (mul_le_of_le_one_right hU₀.le (hE x y))
  have hΓdiff (x y : TorusSite (b * N)) : |(G m - G (m - 1)) x y| ≤ δ₀ :=
    (hGd x y).trans (mul_le_of_le_one_right hδ₀ (hE x y))
  have hL (k : ℕ) (x y : TorusSite (b * N)) : |L k x y| ≤ U := by
    dsimp only [L, U]
    rw [Matrix.sub_apply]
    linarith only [abs_sub (C k x y) (G k x y), hC k x y, hΓbound k x y]
  have hLd (x y : TorusSite (b * N)) : |(L m - L (m - 1)) x y| ≤ δ := by
    change |(C m x y - G m x y) - (C (m - 1) x y - G (m - 1) x y)| ≤ _
    rw [show (C m x y - G m x y) - (C (m - 1) x y - G (m - 1) x y) =
      (C m - C (m - 1)) x y - (G m - G (m - 1)) x y by simp only [Matrix.sub_apply]; ring]
    exact (abs_sub _ _).trans ((add_le_add (hCd x y) (hΓdiff x y)).trans_eq (by dsimp only [δ]; ring))
  have hUp : U₀ ≤ U := by dsimp [U]; linarith
  have hδp : δ₀ ≤ δ := by dsimp [δ]; linarith
  have hC₀ k x y : |C k x y| ≤ U := (hC k x y).trans hUp
  have hC₁ x y : |(C m - C (m - 1)) x y| ≤ δ := (hCd x y).trans hδp
  let V := 7 * U ^ 7 * δ * S ^ 8 * exp (-(α / 2) * d (scaleSite b u) (scaleSite b v))
  let F k (A B : TorusSite (b * N) → TorusSite (b * N) → ℝ) :=
    coef_cubic_contraction (P k) (P k) (J k) (J k) (G k) A B u v
  have hlocal (A A' B B' : TorusSite (b * N) → TorusSite (b * N) → ℝ)
      (hA : ∀ x y, |A x y| ≤ U) (hA' : ∀ x y, |A' x y| ≤ U)
      (hAd : ∀ x y, |(A - A') x y| ≤ δ)
      (hB : ∀ x y, |B x y| ≤ U) (hB' : ∀ x y, |B' x y| ≤ U)
      (hBd : ∀ x y, |(B - B') x y| ≤ δ) : |F m A B - F (m - 1) A' B'| ≤ V :=
    coef_cubic_contraction_difference d (scaleSite b) (fun _ _ => Nat.cast_nonneg _)
      (fun x y => by dsimp [d]; rw [levels_dist1_symm x y])
      (fun x y z => by dsimp only [d]; exact_mod_cast levels_dist1_triangle x y z)
      (P m) (P (m - 1)) (J m) (J (m - 1)) (G m) (G (m - 1)) A A' B B'
      hα.le hS.le hU₁ hδ (levels_sum_exp_dist1 _ (half_pos hα))
      (fun x y z w => (hP m x y z w).trans (mul_le_mul_of_nonneg_right hUp (exp_nonneg _)))
      (fun x y z w => (hP (m - 1) x y z w).trans (mul_le_mul_of_nonneg_right hUp (exp_nonneg _)))
      (fun x y z w => (hPd x y z w).trans (mul_le_mul_of_nonneg_right hδp (exp_nonneg _)))
      (fun x y => (hJ m x y).trans (mul_le_mul_of_nonneg_right hUp (exp_nonneg _)))
      (fun x y => (hJ (m - 1) x y).trans (mul_le_mul_of_nonneg_right hUp (exp_nonneg _)))
      (fun x y => (hJd x y).trans (mul_le_mul_of_nonneg_right hδp (exp_nonneg _)))
      (fun x y => (hG m x y).trans (mul_le_mul_of_nonneg_right hUp (exp_nonneg _)))
      (fun x y => (hG (m - 1) x y).trans (mul_le_mul_of_nonneg_right hUp (exp_nonneg _)))
      (fun x y => (hGd x y).trans (mul_le_mul_of_nonneg_right hδp (exp_nonneg _)))
      hA hA' hAd hB hB' hBd u v
  have he k : stepS b k N ν t u v = F k (C k) (C k) + F k (C k) (L k) + F k (L k) (L k) :=
    coef_stepS_profiles hr hc b ho N k ν t hνpos ht.1 u v
  rw [he, he]
  rw [show F m (C m) (C m) + F m (C m) (L m) + F m (L m) (L m) -
      (F (m - 1) (C (m - 1)) (C (m - 1)) + F (m - 1) (C (m - 1)) (L (m - 1)) +
        F (m - 1) (L (m - 1)) (L (m - 1))) =
      (F m (C m) (C m) - F (m - 1) (C (m - 1)) (C (m - 1))) +
      (F m (C m) (L m) - F (m - 1) (C (m - 1)) (L (m - 1))) +
      (F m (L m) (L m) - F (m - 1) (L (m - 1)) (L (m - 1))) by ring]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  refine (add_le_add (add_le_add (hlocal _ _ _ _ (hC₀ m) (hC₀ (m - 1)) hC₁ (hC₀ m) (hC₀ (m - 1)) hC₁)
    (hlocal _ _ _ _ (hC₀ m) (hC₀ (m - 1)) hC₁ (hL m) (hL (m - 1)) hLd))
    (hlocal _ _ _ _ (hL m) (hL (m - 1)) hLd (hL m) (hL (m - 1)) hLd)).trans_eq ?_
  dsimp only [V, d, δ, δ₀]
  rw [levels_dist1_scale, Nat.cast_mul]
  have he' : -(α / 2) * ((b : ℝ) * (torusDist1 u v : ℝ)) = -(α / 2 * b) * (torusDist1 u v : ℝ) := by ring
  rw [he']
  ring

end Phi44.Proofs
