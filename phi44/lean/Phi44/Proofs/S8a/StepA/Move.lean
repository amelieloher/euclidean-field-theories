module

public import Phi44.Defs.S8a.Coords
public import Phi44.Defs.S8a.Growth
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S8a.StepA.GaussianGrowth
import Phi44.Proofs.S8a.StepA.GaussianStiffness
import Phi44.Proofs.S8a.StepA.JetGrowth
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Changes in the Gaussian averages at fixed mass

Paper lines 2070–2074. The covariance derivative inserts two extra
derivatives of the observable. Summing the two inserted sites preserves
the spatial envelope on the original indices.
-/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

variable {b m N : ℕ} [NeZero b] [NeZero N] {k : ℕ}

private theorem stepA_env_sum_insert {r : ℝ} (hr : 0 < r) (xs : Fin k → TorusSite N) :
    ∑ y, env r 1 (Fin.cons y xs) ≤ convexExpMass r * env r 1 xs := by
  simp only [env, Pi.one_apply, one_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_add, Real.exp_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (convex_sum_exp r hr z) (Real.exp_nonneg _)

private theorem stepA_env_sum_insert_two {r : ℝ} (hr : 0 < r) (xs : Fin k → TorusSite N) :
    ∑ x, ∑ y, env r 1 (Fin.cons y (Fin.cons x xs)) ≤ (convexExpMass r)^2 * env r 1 xs := by
  calc
    _ ≤ ∑ x, convexExpMass r * env r 1 (Fin.cons x xs) :=
      Finset.sum_le_sum fun x _ => stepA_env_sum_insert hr (Fin.cons x xs)
    _ ≤ _ := by
      rw [← Finset.mul_sum, pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left (stepA_env_sum_insert hr xs) (convexExpMass_pos hr).le

/-- Stiffness move for the (k)-th jet. Only the envelope bound at order
(k+2) determines the coefficient in the move. -/
public theorem stepA_refAvg_move {r t B C A A₂ : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hA₂ : 0 ≤ A₂)
    (hcov : ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ u, refCov b m N ν t u u ≤ B)
    (hcovD : ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x y,
      DifferentiableAt ℝ (fun u => refCov b m N u t x y) ν ∧
        |deriv (fun u => refCov b m N u t x y) ν| ≤ C)
    (hprecD : ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x y,
      DifferentiableAt ℝ (fun u => (refCov b m N u t)⁻¹ x y) ν)
    {H : TorusField N → ℝ} (hH : ContDiff ℝ (k + 2 : ℕ) H)
    (hk : DerivBound r k H A) (hk₁ : DerivBound r (k + 1) H A)
    (hk₂ : DerivBound r (k + 2) H A₂)
    {ν ν' : ℝ} (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (hν' : ν' ∈ Set.Icc (1 / 2 : ℝ) 2)
    (xs : Fin k → TorusSite N) :
    |refAvgDeriv b m N ν' t k H xs - refAvgDeriv b m N ν t k H xs| ≤
      (C / 2 * (2 * Real.exp (B / 2)) * (convexExpMass r)^3) *
        A₂ * |ν' - ν| * env r 1 xs := by
  let I := Set.Icc (1 / 2 : ℝ) 2
  let F (φ : TorusField N) := derivEntry k H φ xs
  have henvG {n : ℕ} (ys : Fin n → TorusSite N) (φ : TorusField N) : 0 ≤ envGrowth r 1 ys φ := by
    unfold envGrowth
    simp only [Pi.one_apply, one_mul]
    positivity
  obtain ⟨hF, B₀, hB₀, h₀, h₁, h₂⟩ := stepA_jet_through_two hr.le (add_nonneg hA hA₂) hH
    (fun φ ys => (hk φ ys).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₂) (henvG ys φ)))
    (fun φ ys => (hk₁ φ ys).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₂) (henvG ys φ)))
    (fun φ ys => (hk₂ φ ys).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (henvG ys φ))) xs
  let D (u : ℝ) (x y : TorusSite N) := deriv (fun v => refCov b m N v t x y) u
  let P (u : ℝ) (x y : TorusSite N) := deriv (fun v => (refCov b m N v t)⁻¹ x y) u
  let Q (u : ℝ) := 1 / 2 * ∑ x, ∑ y, D u x y * refAvgDeriv b m N u t (k + 2) H (Fin.cons y (Fin.cons x xs))
  have hpos (u : ℝ) (hu : 0 < u) : (refCov b m N u t).PosDef :=
    ((referenceMatricesPosDef N).2 b m u t hu ht).2
  have hder (u : ℝ) (hu : u ∈ I) :
      HasDerivWithinAt (fun v => refAvgDeriv b m N v t k H xs) (Q u) I u := by
    have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    have hpos' : ∀ᶠ v in 𝓝 u, (refCov b m N v t).PosDef := (show ∀ᶠ v : ℝ in 𝓝 u, 0 < v from Ioi_mem_nhds hu0).mono hpos
    have hCd : HasDerivAt (fun v => (refCov b m N v t : TorusSite N → TorusSite N → ℝ)) (D u) u :=
      hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mpr fun y => (hcovD u hu x y).1.hasDerivAt
    have hPd : HasDerivAt (fun v => ((refCov b m N v t)⁻¹ : Matrix (TorusSite N) (TorusSite N) ℝ) :
        ℝ → TorusSite N → TorusSite N → ℝ) (P u) u :=
      hasDerivAt_pi.mpr fun x => hasDerivAt_pi.mpr fun y => (hprecD u hu x y).hasDerivAt
    have hd := stepA_gaussian_covariance_deriv hpos' hCd hPd hF hB₀
      (a := 1) (by simpa only [one_mul] using h₀) (by simpa only [one_mul] using h₁)
      (by simpa only [one_mul] using h₂)
    exact (hd.hasDerivWithinAt.congr_deriv (by simp only [Q, refAvgDeriv, refLaw, stepA_jet_hessian hH]))
  let K := 2 * Real.exp (B / 2) * convexExpMass r
  let E := C / 2 * (2 * Real.exp (B / 2)) * (convexExpMass r)^3
  have hK : 0 ≤ K := mul_nonneg (by positivity) (convexExpMass_pos hr).le
  have havg (u : ℝ) (hu : u ∈ I) (ys : Fin (k + 2) → TorusSite N) :
      |refAvgDeriv b m N u t (k + 2) H ys| ≤ A₂ * K * env r 1 ys :=
    (stepA_refAvgDeriv_le hr (hpos u (lt_of_lt_of_le (by norm_num) hu.1)) (hcov u hu) hA₂ hH hk₂ ys).2
  have hb (u : ℝ) (hu : u ∈ I) : ‖Q u‖ ≤ E * A₂ * env r 1 xs := by
    dsimp only [Q]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hs : |∑ x, ∑ y, D u x y * refAvgDeriv b m N u t (k + 2) H (Fin.cons y (Fin.cons x xs))| ≤
        (C * (A₂ * K)) * ∑ x, ∑ y, env r 1 (Fin.cons y (Fin.cons x xs)) := by
      simp only [Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun y _ => ?_
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hcovD u hu x y).2 (havg u hu _) (abs_nonneg _) hC
    calc
      _ ≤ 1 / 2 * ((C * (A₂ * K)) * ∑ x, ∑ y, env r 1 (Fin.cons y (Fin.cons x xs))) :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
      _ ≤ 1 / 2 * ((C * (A₂ * K)) * ((convexExpMass r)^2 * env r 1 xs)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (stepA_env_sum_insert_two hr xs)
          (mul_nonneg hC (mul_nonneg hA₂ hK))) (by norm_num)
      _ = _ := by dsimp only [E, K]; ring
  have he := (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb hν hν'
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at he
  exact he.trans_eq (by dsimp only [E]; ring)

end Phi44.Proofs
