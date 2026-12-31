module

public import SigmaModel.Proofs.Stiff.GaussianMoments.Polynomial
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Polynomial moments from coordinate moments (GaussianMoments, P2:L2717–2724). -/

public section

open MeasureTheory Finset MvPolynomial
open scoped ENNReal

namespace SigmaModel.GaussianMoments

open Stiff

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem holder_double (q : ℝ≥0∞) : ENNReal.HolderTriple (q + q) (q + q) q := ⟨by
  simp only [← two_mul q,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (by simp : (2 : ℝ≥0∞) ≠ ∞))]
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩

private theorem lp_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q s : ℝ≥0∞} [ENNReal.HolderTriple p q s] {f g : Ω → ℝ}
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    eLpNorm (fun y => f y * g y) s μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  simpa only [ENNReal.coe_one, one_mul] using
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := p) (q := q) (r := s)
      (· * ·) 1 continuous_mul
      hf.aestronglyMeasurable hg.aestronglyMeasurable
      (ae_of_all μ fun y => by simp [norm_mul])

omit [Fintype ι] in
/-- Iterated Hölder bounds a unit monomial using only the individual coordinate norms. -/
theorem monomial_memLp (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] {p K : ℝ≥0∞}
    (hK : 1 ≤ K) (hy : ∀ i, MemLp (fun y => y i) p μ ∧ eLpNorm (fun y => y i) p μ ≤ K)
    (d : ℕ) (m : ι →₀ ℕ) (hm : m.sum (fun _ n => n) ≤ d) (q : ℝ≥0∞)
    (hq : q * 2^d ≤ p) :
    MemLp (fun y => (monomial m (1 : ℝ)).eval y) q μ ∧
      eLpNorm (fun y => (monomial m (1 : ℝ)).eval y) q μ ≤ K^d := by
  have hc (q : ℝ≥0∞) : eLpNorm (fun _ : ι → ℝ => (1 : ℝ)) q μ ≤ 1 := by
    by_cases hq : q = 0
    · rw [hq, eLpNorm_exponent_zero aestronglyMeasurable_const]
      exact zero_le
    · rw [eLpNorm_const _ hq (IsProbabilityMeasure.ne_zero μ)]
      simp
  induction d generalizing m q with
  | zero =>
    have he : m = 0 := by
      by_contra hn
      obtain ⟨_, _, _, h⟩ := split_monomial hn
      omega
    subst m
    simp only [← one_def, map_one, pow_zero]
    exact ⟨memLp_const _, hc q⟩
  | succ d ih =>
    by_cases he : m = 0
    · subst m
      simp only [← one_def, map_one]
      exact ⟨memLp_const _, (hc q).trans (one_le_pow₀ hK)⟩
    obtain ⟨i, n, heq, hn⟩ := split_monomial he
    have hq' : (q + q) * 2^d ≤ p := by
      simpa only [← two_mul q, pow_succ, mul_left_comm (2 : ℝ≥0∞) q, mul_assoc,
        mul_comm (2 : ℝ≥0∞) (2^d)] using hq
    have hlow : q + q ≤ p := le_trans
      (le_mul_of_one_le_right' (one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2))) hq'
    have hcoord : MemLp (fun y => y i) (q + q) μ := (hy i).1.mono_exponent hlow
    have hnorm : eLpNorm (fun y => y i) (q + q) μ ≤ K :=
      (eLpNorm_le_eLpNorm_of_exponent_le hlow).trans (hy i).2
    have hmon := ih n (by omega) (q + q) hq'
    have hprod (y : ι → ℝ) : (monomial m (1 : ℝ)).eval y =
        (monomial n (1 : ℝ)).eval y * y i := by
      rw [heq, ← show monomial n (1 : ℝ) * X i = monomial (n + Finsupp.single i 1) 1 by
        simp [X, monomial_mul_monomial], eval_mul, eval_X]
    let := holder_double q
    simp_rw [hprod]
    refine ⟨hmon.1.fun_mul hcoord, ?_⟩
    rw [pow_succ]
    exact (lp_mul_le hmon.1 hcoord).trans (mul_le_mul' hmon.2 hnorm)

/-- Linear extension of weighted integrals of unit monomials. Finite moment assumptions
are needed only on the degrees at which this functional is identified with an integral. -/
def monomialMean (μ : Measure (ι → ℝ)) (w : (ι → ℝ) → ℝ) :
    MvPolynomial ι ℝ →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ fun m => ∫ y, (monomial m (1 : ℝ)).eval y * w y ∂μ) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

omit [Fintype ι] [DecidableEq ι] in
private theorem eval_mul_eq_sum (P : MvPolynomial ι ℝ) (y : ι → ℝ) (w : ℝ) :
    P.eval y * w = ∑ m ∈ P.support, P.coeff m * ((monomial m (1 : ℝ)).eval y * w) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, sum_mul]
  apply sum_congr rfl
  intro m _
  have hs : monomial m (P.coeff m) = P.coeff m • monomial m (1 : ℝ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hs, smul_eval, mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem monomialMean_eq_integral (μ : Measure (ι → ℝ)) (w : (ι → ℝ) → ℝ)
    (P : MvPolynomial ι ℝ) (h : ∀ m ∈ P.support,
      Integrable (fun y => (monomial m (1 : ℝ)).eval y * w y) μ) :
    monomialMean μ w P = ∫ y, P.eval y * w y ∂μ := by
  simp_rw [eval_mul_eq_sum P]
  rw [integral_finsetSum _ (fun m hm => (h m hm).const_mul _)]
  simp only [integral_const_mul]
  rfl


omit [Fintype ι] [DecidableEq ι] in
/-- Weighted polynomial means inherit the product of the two L² bounds. -/
theorem weightedMean_bound (μ : Measure (ι → ℝ)) {w : (ι → ℝ) → ℝ}
    (d : ℕ) {K H : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hw : MemLp w 2 μ) (hwn : eLpNorm w 2 μ ≤ ENNReal.ofReal H)
    (hm : ∀ m : ι →₀ ℕ, m.sum (fun _ n => n) ≤ d →
      MemLp (fun y => (monomial m (1 : ℝ)).eval y) 2 μ ∧
      eLpNorm (fun y => (monomial m (1 : ℝ)).eval y) 2 μ ≤ ENNReal.ofReal K)
    {P : MvPolynomial ι ℝ} (hP : P.totalDegree ≤ d) :
    |monomialMean μ w P| ≤ coefficientSum P * (K * H) ∧
      monomialMean μ w P = ∫ y, P.eval y * w y ∂μ ∧
      Integrable (fun y => P.eval y * w y) μ := by
  have hmul (m : ι →₀ ℕ) (hd : m.sum (fun _ n => n) ≤ d) :
      MemLp (fun y => (monomial m (1 : ℝ)).eval y * w y) 1 μ :=
    (hm m hd).1.fun_mul hw
  have hi (m : ι →₀ ℕ) (hmP : m ∈ P.support) :
      Integrable (fun y => (monomial m (1 : ℝ)).eval y * w y) μ :=
    memLp_one_iff_integrable.mp (hmul m ((le_totalDegree hmP).trans hP))
  refine ⟨linear_le_of_monomial _ d _ ?_ _ hP, monomialMean_eq_integral _ _ _ hi, ?_⟩
  · intro m hd
    have he : monomialMean μ w (monomial m (1 : ℝ)) =
        ∫ y, (monomial m (1 : ℝ)).eval y * w y ∂μ := by
      simp [monomialMean, ← single_eq_monomial, Finsupp.linearCombination_single]
    rw [he, ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hH), ← Real.enorm_eq_ofReal_abs,
      ENNReal.ofReal_mul hK]
    have h := enorm_integral_le_lintegral_enorm (μ := μ)
      (fun y => (monomial m (1 : ℝ)).eval y * w y)
    rw [← eLpNorm_one_eq_lintegral_enorm (hmul m hd).aestronglyMeasurable] at h
    exact h.trans ((lp_mul_le (s := 1) (hm m hd).1 hw).trans (mul_le_mul' (hm m hd).2 hwn))
  · simp_rw [eval_mul_eq_sum P]
    exact integrable_finsetSum _ fun m hmP => (hi m hmP).const_mul _


end

end SigmaModel.GaussianMoments
