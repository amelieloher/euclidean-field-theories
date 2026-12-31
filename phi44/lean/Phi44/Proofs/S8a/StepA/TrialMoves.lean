module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.Growth
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S8a.StepA.Bounds
import Phi44.Proofs.S8a.StepA.Move
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Changes from the old to the fitted stiffness

Use the scalar mean value estimate for the Hessian entries and the
covariance derivative formula for the fourth and sixth jets
(paper lines 2070–2074).
-/

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {ν ν' t r A : ℝ} {H : TorusField N → ℝ}

/-- The Hessian move uses the local bound for its stiffness derivative. -/
public theorem stepA_hessian_move
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (hν' : ν' ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hD : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x y, ∃ d,
      HasDerivAt (fun v => refAvgHessian b m N v t H x y) d u ∧ |d| ≤ A * env r 1 ![x, y])
    (x y : TorusSite N) :
    |refAvgHessian b m N ν' t H x y - refAvgHessian b m N ν t H x y| ≤
      A * |ν' - ν| * env r 1 ![x, y] := by
  let f (u : ℝ) := refAvgHessian b m N u t H x y
  let I := Set.Icc (1 / 2 : ℝ) 2
  choose du hdu using fun u : I => hD u u.property x y
  let d' (u : ℝ) := if hu : u ∈ I then du ⟨u, hu⟩ else 0
  have hh (u : ℝ) (hu : u ∈ I) : HasDerivWithinAt f (d' u) I u := by
    simpa only [d', dite_eq_left hu] using (hdu ⟨u, hu⟩).1.hasDerivWithinAt
  have hb (u : ℝ) (hu : u ∈ I) : ‖d' u‖ ≤ A * env r 1 ![x, y] := by
    simpa only [d', dite_eq_left hu, Real.norm_eq_abs] using (hdu ⟨u, hu⟩).2
  have hmove := (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le hh hb hν hν'
  simp only [f, Real.norm_eq_abs] at hmove
  exact hmove.trans_eq (by ring)

/-- Move the fourth and sixth reference averages using the higher
derivative bounds. -/
public theorem stepA_higher_move {B C CH K' gm : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hC : 0 ≤ C) (hCH : 0 ≤ CH) (hK' : 0 ≤ K')
    (hg : 0 ≤ gm) (hKg : K' * gm^2 ≤ gm)
    (hcov : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x, refCov b m N u t x x ≤ B)
    (hRef : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x y,
      DifferentiableAt ℝ (fun v => refCov b m N v t x y) u ∧
        |deriv (fun v => refCov b m N v t x y) u| ≤ C ∧
        DifferentiableAt ℝ (fun v => (refCov b m N v t)⁻¹ x y) u)
    (hH : ContDiff ℝ 8 H) (hH₄ : DerivBound r 4 H (CH * gm))
    (hH₅₈ : ∀ k, 5 ≤ k → k ≤ 8 → DerivBound r k H (CH * K' * gm^2))
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (hν' : ν' ∈ Set.Icc (1 / 2 : ℝ) 2)
    (k : ℕ) (hk : k ∈ ({4, 6} : Finset ℕ)) (xs : Fin k → TorusSite N) :
    |refAvgDeriv b m N ν' t k H xs - refAvgDeriv b m N ν t k H xs| ≤
      (C / 2 * (2 * Real.exp (B / 2)) * (convexExpMass r)^3) * CH * K' * gm^2 * |ν' - ν| * env r 1 xs := by
  have hcovD (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (x y : TorusSite N) :
      DifferentiableAt ℝ (fun v => refCov b m N v t x y) u ∧
        |deriv (fun v => refCov b m N v t x y) u| ≤ C :=
    ⟨(hRef u hu x y).1, (hRef u hu x y).2.1⟩
  have hprecD (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (x y : TorusSite N) := (hRef u hu x y).2.2
  have h5' := stepA_derivBound_mono (hH₅₈ 5 (by decide) (by decide))
    (show CH * K' * gm^2 ≤ CH * gm by nlinarith only [mul_le_mul_of_nonneg_left hKg hCH]) (by positivity) le_rfl
  have hA₂ : 0 ≤ CH * K' * gm^2 := by positivity
  have hfinal (k : ℕ) (hkn : k + 2 ≤ 8) {X : ℝ} (hX : 0 ≤ X) (h₀ : DerivBound r k H X)
      (h₁ : DerivBound r (k + 1) H X) (h₂ : DerivBound r (k + 2) H (CH * K' * gm^2))
      (xs : Fin k → TorusSite N) :
      |refAvgDeriv b m N ν' t k H xs - refAvgDeriv b m N ν t k H xs| ≤
        (C / 2 * (2 * Real.exp (B / 2)) * (convexExpMass r)^3) * CH * K' * gm^2 * |ν' - ν| * env r 1 xs :=
    (stepA_refAvg_move hr ht hC hX hA₂ hcov hcovD hprecD (hH.of_le (by exact_mod_cast hkn))
      h₀ h₁ h₂ hν hν' xs).trans_eq (by ring)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact hfinal 4 (by decide) (mul_nonneg hCH hg) hH₄ h5' (hH₅₈ 6 (by decide) (by decide)) xs
  · exact hfinal 6 (by decide) hA₂ (hH₅₈ 6 (by decide) (by decide)) (hH₅₈ 7 (by decide) (by decide))
      (hH₅₈ 8 (by decide) (by decide)) xs

end Phi44.Proofs
