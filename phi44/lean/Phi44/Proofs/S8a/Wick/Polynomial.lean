module

public import Phi44.Proofs.S8a.Wick.Hermite
public import Phi44.Defs.S7.Energy
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Finite polynomial integration and differentiation for the averages in Lemma 8.7. -/

open Finset MeasureTheory ProbabilityTheory MvPolynomial
open scoped ENNReal ContDiff

namespace Phi44.Proofs.StepWick

variable {I : Type*} [Fintype I]

public theorem polynomial_smooth (p : MvPolynomial I ℝ) :
    ContDiff ℝ ∞ (fun x => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using (contDiff_const (c := a))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, eval_X, ContinuousLinearMap.proj_apply] using hp.mul (ContinuousLinearMap.proj i).contDiff

public theorem polynomial_memLp (μ : Measure (I → ℝ)) [IsGaussian μ] (p : MvPolynomial I ℝ) :
    ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp (fun x => eval x p) q μ := by
  induction p using MvPolynomial.induction_on with
  | C a => exact fun _ _ => by simpa only [eval_C] using (memLp_const (μ := μ) a)
  | add p q hp hq =>
    intro r hr
    simp only [map_add]
    exact (hp r hr).add (hq r hr)
  | mul_X p i hp =>
    exact fun r hr => by
      simpa only [map_mul, eval_X, ContinuousLinearMap.proj_apply] using
        memLp_mul_all hp (fun q hq => IsGaussian.memLp_dual μ (ContinuousLinearMap.proj i) q hq) r hr

public theorem polynomial_integrable (μ : Measure (I → ℝ)) [IsGaussian μ] (p : MvPolynomial I ℝ) :
    Integrable (fun x => eval x p) μ :=
  memLp_one_iff_integrable.mp (polynomial_memLp μ p 1 (by simp))

/-- The linear form with coefficient vector `u` as a multivariate polynomial. -/
@[expose] public noncomputable def linearPoly (u : I → ℝ) : MvPolynomial I ℝ :=
  ∑ i, C (u i) * X i

public theorem eval_linearPoly (u x : I → ℝ) : eval x (linearPoly u) = row u x := by
  simp only [linearPoly, map_sum, map_mul, eval_C, eval_X, row_apply, dotProduct]

public theorem degree_linearPoly (u : I → ℝ) : (linearPoly u).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro i _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])

omit [Fintype I] in
public theorem degree_hermite (a p : MvPolynomial I ℝ) (ha : a.totalDegree ≤ 0)
    (hp : p.totalDegree ≤ 1) (n : ℕ) :
    (hermite a n p).totalDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [show hermite a 0 p = 1 from rfl, totalDegree_one]
  | one => exact hp
  | more n h₀ h₁ =>
    change (p * hermite a (n + 1) p - (n + 1 : ℕ) * a * hermite a n p).totalDegree ≤ n + 2
    have hc : ((n + 1 : ℕ) : MvPolynomial I ℝ).totalDegree = 0 := by
      rw [← map_natCast C, totalDegree_C]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by omega)
    · apply (totalDegree_mul _ _).trans
      have h := totalDegree_mul ((n + 1 : ℕ) : MvPolynomial I ℝ) a
      omega

private noncomputable def shiftPoly (p : MvPolynomial I ℝ) : MvPolynomial I (MvPolynomial I ℝ) :=
  eval₂Hom (C.comp C) (fun i => X i + C (X i)) p

omit [Fintype I] in
private theorem eval_shiftPoly (p : MvPolynomial I ℝ) (z x : I → ℝ) :
    eval₂ (eval z) x (shiftPoly p) = eval (x + z) p := by
  have he :
      (eval₂Hom (eval z) x).comp (eval₂Hom (C.comp C) (fun i => X i + C (X i))) = eval (x + z) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, eval₂Hom_C, eval_C]
    · intro i
      simp only [RingHom.comp_apply, eval₂Hom_X', map_add, eval₂Hom_C, eval_X, Pi.add_apply]
  exact DFunLike.congr_fun he p

variable {N : ℕ} [NeZero N]

private noncomputable def powerProduct (d : TorusSite N →₀ ℕ) : TorusField N → ℝ :=
  fun x => ∏ i ∈ d.support, x i ^ d i

private theorem smooth_powerProduct (d : TorusSite N →₀ ℕ) :
    ContDiff ℝ ∞ (powerProduct d) :=
  contDiff_prod fun i _ => by
    simpa only [ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite N => ℝ) i).contDiff.pow (d i)

/-- Gaussian averaging commutes with the derivatives of a translated polynomial. -/
public theorem polynomial_average_deriv (μ : Measure (TorusField N)) [IsGaussian μ]
    (p : MvPolynomial (TorusSite N) ℝ) (k : ℕ) (x : TorusField N) (xs : Fin k → TorusSite N) :
    let F := fun z => eval z p
    Integrable (fun z => derivEntry k F (x + z) xs) μ ∧
    derivEntry k (fun y => ∫ z, F (y + z) ∂μ) x xs =
      ∫ z, derivEntry k F (x + z) xs ∂μ := by
  let F := fun z => eval z p
  let P := shiftPoly p
  let c := fun d (z : TorusField N) => eval z (P.coeff d)
  let e := fun d => derivEntry k (powerProduct d) x xs
  have hc (d : TorusSite N →₀ ℕ) : Integrable (c d) μ := polynomial_integrable μ _
  have hs (z y : TorusField N) :
      F (y + z) = ∑ d ∈ P.support, c d z * powerProduct d y := by
    change eval (y + z) p = _
    rw [← eval_shiftPoly, eval₂_eq]
    rfl
  have deriv_sum (a : (TorusSite N →₀ ℕ) → ℝ) :
      derivEntry k (fun y => ∑ d ∈ P.support, a d * powerProduct d y) x xs =
        ∑ d ∈ P.support, a d * e d := by
    rw [derivEntry, iteratedFDeriv_fun_sum_apply (fun d _ =>
      (by
        have h := (smooth_powerProduct d).const_smul (a d)
        simpa only [smul_eq_mul] using (h.of_le (show (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contDiffAt))]
    simp only [_root_.sum_apply]
    apply sum_congr rfl
    intro d _
    change (iteratedFDeriv ℝ k (fun z => a d • powerProduct d z) x)
        (fun i => Pi.single (xs i) 1) = _
    rw [iteratedFDeriv_const_smul_apply' ((smooth_powerProduct d).of_le (show (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contDiffAt]
    rfl
  have hd (z : TorusField N) : derivEntry k F (x + z) xs = ∑ d ∈ P.support, c d z * e d := by
    rw [← deriv_sum (fun d => c d z), ← funext (hs z)]
    simp only [derivEntry, iteratedFDeriv_comp_add_right]
  have hi (d : TorusSite N →₀ ℕ) : Integrable (fun z => c d z * e d) μ :=
    (hc d).mul_const _
  have havg (y : TorusField N) :
      (∫ z, F (y + z) ∂μ) = ∑ d ∈ P.support, (∫ z, c d z ∂μ) * powerProduct d y := by
    simp only [hs]
    rw [integral_finsetSum _ (fun d _ => (hc d).mul_const _)]
    simp only [integral_mul_const]
  change Integrable (fun z => derivEntry k F (x + z) xs) μ ∧ _
  refine ⟨by simpa only [hd] using integrable_finsetSum _ (fun d _ => hi d), ?_⟩
  rw [funext havg, deriv_sum]
  change _ = ∫ z, derivEntry k F (x + z) xs ∂μ
  simp only [hd, integral_finsetSum _ (fun d _ => hi d), integral_mul_const, e]

end Phi44.Proofs.StepWick
