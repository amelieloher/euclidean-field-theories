module

public import Phi44Eps.Statements.S15.ResponseStatements
public import Phi44Eps.Statements.S15.VariationalStatements
import Phi44Eps.Proofs.S15.Correlation.Convex
import Phi44Eps.Proofs.S15.Correlation.Flow
import Phi44Eps.Proofs.S15.Correlation.Kernel
import Phi44Eps.Proofs.S15.Correlation.Torus
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The time derivative of the covariance and the response kernel on tori

The targets are `correlationDerivativeBounds` and `responseKernelTorus` (Lemma 15.7 on a torus, `paper/phi44eps.tex`, lines 5719–5757).

The derivative `p(t,x,y) = -∂ₜ 𝔼[φ(0,x) φ(t,y)]` is bounded in `finite_correlation_bounds`. It is nonnegative, symmetric and a function of `x - y`. For its sum `∑ₓ p(t,0,x) ≤ 1` the paper uses the spectral measure
of the zero wave. Here the sum is at most `e^{-λt}` by the kernel bound, and it does not increase in `t`, since the covariance of `∑ₓ φ(x)` is midpoint convex (`neg_deriv_le`); so it is at most one for every sign of `λ`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Phi44Eps.Proofs

open Correlation

/-- **The time derivative of the covariance** (paper, e.vol.tangent and Step 2 of the proof of Lemma 15.7, lines 5743–5757). -/
theorem correlationDerivativeBounds : Phi44Eps.CorrelationDerivativeBounds.Stmt := by
  intro ε hε g hg hg' lam n _ Ω _ P _ W φ hφ x y t ht
  have hε' : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε.1.le, hε.2⟩
  obtain ⟨h1, h2, h3, h4⟩ := finite_correlation_bounds (isSymm_torusInteraction n ε) lam hg hg' torusMatrix_eq (isFerromagnetic_torusMatrix hε' lam).2
    (K := fun s => massiveKernel n ε lam s) ((continuous_massiveKernel ε lam).comp NNReal.continuous_coe) (fun s x y => massiveKernel_eq ε lam s x y)
    (isLangevinFrom_of_torus hg' hφ) x y ht
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [Real.coe_toNNReal t ht.le, massiveKernel_symm] at h3
    exact h3
  · rw [← torusLaw_eq_ferroLaw hg', integral_sq_eq_twoPoint hg' x] at h4
    refine le_of_eq_of_le ?_ h4
    simp only [torusMatrix, sub_self, ite_true, Pi.zero_apply, add_zero]
    congr 1
    ring

/-- `∑_y (-∂ₜ 𝔼[φ(0,x) φ(t,y)]) ≤ 1` (paper, line 5750). -/
private theorem sum_neg_deriv_le {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) {g : ℝ≥0∞} (hg : 0 < g) (hg' : g < ⊤) {lam : ℝ} {n : ℕ} [NeZero n] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : TorusSite n → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → TorusField n} (hφ : IsTorusDynamics ε g lam n W φ P) (x : TorusSite n)
    {t : ℝ} (ht : 0 < t) : ∑ y, -deriv (timeCorr φ P x y) t ≤ 1 := by
  have hB := correlationDerivativeBounds ε hε g hg hg' lam n Ω P W φ hφ
  have hrow (x : TorusSite n) (t : ℝ) : ∑ y, -deriv (timeCorr φ P x y) t = ∑ y, -deriv (timeCorr φ P 0 y) t := by
    rw [← Equiv.sum_comp (Equiv.addRight x) fun y => -deriv (timeCorr φ P x y) t]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Equiv.coe_addRight, ← timeCorr_translate hg hg' hφ 0 y x, zero_add]
  have hsum (t : ℝ) : -∑ x, ∑ y, deriv (timeCorr φ P x y) t = Fintype.card (TorusSite n) * ∑ y, -deriv (timeCorr φ P 0 y) t := by
    rw [← Finset.sum_neg_distrib]
    simp only [← Finset.sum_neg_distrib, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (0 : ℝ) < Fintype.card (TorusSite n) := by exact_mod_cast Fintype.card_pos
  have h := neg_deriv_le (c := fun t => ∑ x, ∑ y, timeCorr φ P x y t) (c' := fun t => ∑ x, ∑ y, deriv (timeCorr φ P x y) t) (N := Fintype.card (TorusSite n)) (lam := lam)
    (fun s t hs ht => sum_timeCorr_midpoint hg hg' hφ hs ht)
    (fun t ht => HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => (hB x y t ht).1.hasDerivAt) (fun t ht => ?_) ht
  · rw [hsum] at h
    rw [hrow]
    exact le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) hN
  · rw [hsum]
    refine mul_le_mul_of_nonneg_left ?_ hN.le
    rw [← sum_massiveKernel hε.1.le lam t (0 : TorusSite n)]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [massiveKernel_symm]
    exact (hB 0 y t ht).2.2.1

/-- **The response kernel on a torus** (paper, Lemma 15.7, line 5719). -/
theorem responseKernelTorus : Phi44Eps.ResponseKernel.partTorus.Stmt := by
  intro ε hε g hg hg' lam n _ Ω _ P _ W φ hφ κ hκ
  have hB := correlationDerivativeBounds ε hε g hg hg' lam n Ω P W φ hφ
  have hle (x y : TorusSite n) {t : ℝ} (ht : 0 < t) : -deriv (timeCorr φ P x y) t ≤ 1 :=
    (Finset.single_le_sum (f := fun y => -deriv (timeCorr φ P x y) t) (fun y _ => (hB x y t ht).2.1) (Finset.mem_univ y)).trans (sum_neg_deriv_le hε hg hg' hφ x ht)
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-κ * t)) (Set.Ioi 0) := exp_neg_integrableOn_Ioi 0 hκ
  have hint (x y : TorusSite n) : IntegrableOn (fun t => Real.exp (-κ * t) * -deriv (timeCorr φ P x y) t) (Set.Ioi 0) := by
    refine hexp.mono' ((by fun_prop : Measurable fun t : ℝ => Real.exp (-κ * t)).mul (measurable_deriv _).neg).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hB x y t ht).2.1)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (hle x y ht)
  have hnonneg (x y : TorusSite n) : 0 ≤ responseKernel φ P κ x y :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => mul_nonneg (Real.exp_pos _).le (hB x y t ht).2.1
  refine ⟨⟨fun t x y => integrable_spin_mul hg hg' hφ t x y, fun x y t ht => (hB x y t ht).1, hint⟩, ⟨hnonneg, fun x y z => ?_, fun x y => ?_, Summable.of_finite, ?_, ?_⟩⟩
  · rw [responseKernel, timeCorr_translate hg hg' hφ, responseKernel]
  · rw [responseKernel, timeCorr_symm hg hg' hφ, responseKernel]
  · rw [tsum_fintype]
    refine Finset.sum_pos' (fun x _ => hnonneg 0 x) ⟨0, Finset.mem_univ _, ?_⟩
    have hpos {t : ℝ} (ht : 0 < t) : 0 < Real.exp (-κ * t) * -deriv (timeCorr φ P (0 : TorusSite n) 0) t :=
      mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_le (hB 0 0 t ht).2.2.2)
    refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => (hpos ht).le)) (hint 0 0)).2 ?_
    have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support fun t => Real.exp (-κ * t) * -deriv (timeCorr φ P (0 : TorusSite n) 0) t := fun t ht => (hpos ht).ne'
    rw [Set.inter_eq_right.2 hsub, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · rw [tsum_fintype]
    simp only [responseKernel]
    rw [← integral_finsetSum _ fun y _ => hint 0 y]
    have h1 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-κ * t) = 1 / κ := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.2 hκ)]
      simp [neg_div_neg_eq]
    rw [← h1]
    refine setIntegral_mono_on (integrable_finsetSum _ fun y _ => hint 0 y) hexp measurableSet_Ioi fun t ht => ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (sum_neg_deriv_le hε hg hg' hφ 0 ht)

end Phi44Eps.Proofs
