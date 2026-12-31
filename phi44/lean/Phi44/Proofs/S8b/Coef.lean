module

public import Phi44.Statements.S8b.Coefficients
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S8a.ReferenceZ4
public import Phi44.Statements.S8a.StepKernels
public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S7.ConsecutiveLevels
public import Phi44.Statements.Foundations.Fnd.Inequalities
public import Phi44.Statements.Foundations.P1.LatticeGreen
public import Phi44.Statements.Foundations.S8a.CoefficientAnnulus
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.S7.ReferenceChainZ4
public import Phi44.Statements.Foundations.S7.ReferenceCompose
import Phi44.Proofs.S8b.Coef.BetaLimit
import Phi44.Proofs.S8b.Coef.BetaPrimeLimit
import Phi44.Proofs.S8b.Coef.Schedule
import Phi44.Proofs.S8b.Coef.ScheduledTensor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two flow coefficients

Proposition 8.12 (paper lines 2114–2179). The two coefficient bounds and
the two tensor estimates hold with a common constant and scale exponent.
-/

open Filter Real
open scoped Topology

namespace Phi44.Proofs

/-- Proposition 8.12 from the Gaussian step, reference and annulus estimates. -/
public theorem flowCoefficients_of
    (h1 : Phi44.GaussianStepTerms.Stmt) (h2 : Phi44.ReferenceTotals.partRef.Stmt)
    (h3 : Phi44.ReferenceTotals.onZ4.Stmt) (h4 : Phi44.ReferenceSymbols.Stmt)
    (h5 : Phi44.StepKernels.Stmt) (h6 : Phi44.StepKernels.onZ4.Stmt)
    (h7 : Phi44.ReferenceKernels.fourierSeries.Stmt) (h8 : Phi44.ReferenceKernels.massDerivative.Stmt)
    (_h9 : Phi44.ReferenceKernels.massDerivativePeriodized.Stmt) (h10 : Phi44.CoefficientAnnulus.Stmt)
    (h11 : Phi44.LatticeGreen.asymptotics.Stmt) (h12 : Phi44.LatticeGreenFunction.Stmt)
    (h13 : Phi44.ConsecutiveLevels.Stmt) (_h14 : Phi44.ConsecutiveLevels.onZ4.Stmt)
    (h15 : Phi44.GaussianReference.Stmt) (h16 : Phi44.GaussianReference.onZ4.Stmt)
    (h17 : Phi44.ReferenceZ4.limit.Stmt) (h18 : Phi44.ReferenceChain.Stmt)
    (h19 : Phi44.ReferenceChain.onZ4.Stmt) (h20 : Phi44.ReferenceChain.compose.Stmt) :
    Phi44.FlowCoefficients.Stmt := by
  unfold FlowCoefficients.Stmt
  filter_upwards [
    coef_beta_limit h2 h15 h13 h18 h20 h1 h4 h17 h16 h8 h19 h5 h6 h12 h11 h10,
    coef_betaPrime_limit h4 h17 h16 h15 h2 h3 h7 h8 h13 h18 h19 h20 h5 h6 h12 h11 h10,
    coef_scheduled_tensor_comparisons h15 h13 h2 h18 h20] with ρ hβ hβ' hN
  filter_upwards [hN, eventually_ge_atTop (64 : ℕ)] with b hN hb
  intro _ ho
  have hb' : 3 ≤ b := by omega
  obtain ⟨c₁, hc₁, C₁, hC₁, hβ⟩ := hβ b hb ho
  filter_upwards [hN ho, hβ' b hb ho, coef_denominators_at_step h2 b hb' ho,
    Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with θ hN hβ' hD hθ
  intro Q _ hQ
  obtain ⟨c₂, hc₂, C₂, hC₂, hβ'⟩ := hβ'
  obtain ⟨c₃, hc₃, C₃, hC₃, hN⟩ := hN Q hQ
  let c := min c₁ (min c₂ c₃)
  let C := (C₁ + C₂) + C₃
  have hc : 0 < c := lt_min hc₁ (lt_min hc₂ hc₃)
  have hC : 0 < C := add_pos (add_pos hC₁ hC₂) hC₃
  refine ⟨c, hc, C, hC, ?_⟩
  intro M s m hm
  let L := (b : ℝ) ^ m
  let r := L / (b : ℝ) ^ s.n
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hL : 1 ≤ L := one_le_pow₀ hb₁
  have hr₀ : 0 < r := by dsimp [r, L]; positivity
  have hr₁ : r ≤ 1 := (div_le_one (by positivity)).mpr (pow_le_pow_right₀ hb₁ hm.le)
  have hpow (d : ℝ) (hd : c ≤ d) : L ^ (-d) ≤ L ^ (-c) :=
    rpow_le_rpow_of_exponent_le hL (neg_le_neg hd)
  have hsum (d : ℝ) (hd : c ≤ d) : L ^ (-d) + r ^ d ≤ L ^ (-c) + r ^ c :=
    add_le_add (hpow d hd) (rpow_le_rpow_of_exponent_ge hr₀ hr₁ hd)
  have hbnd (ν : ℝ) (hν : ν ∈ Set.Icc (3 / 4 : ℝ) (5 / 4)) : ν ∈ Set.Icc (1 / 2 : ℝ) 2 :=
    ⟨by linarith [hν.1], by linarith [hν.2]⟩
  have hc₁' : c ≤ c₁ := min_le_left _ _
  have hc₂' : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hc₃' : c ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hC₃' : C₃ ≤ C := le_add_of_nonneg_left (add_nonneg hC₁.le hC₂.le)
  have hC₁₂ : C₁ + C₂ ≤ C := le_add_of_nonneg_right hC₃.le
  obtain ⟨hN₀, hN₁⟩ := hN M s m hm
  refine ⟨?_, ?_, ?_⟩
  · intro ν hν
    obtain ⟨hP, hT, hS⟩ := hD Q hQ M s m hm ν hν
    refine ⟨hP, hT, hS, ?_⟩
    have H₁ := (hβ Q M hQ hθ.2 s m hm ν (hbnd ν hν)).trans
      (mul_le_mul_of_nonneg_left (hsum c₁ hc₁') hC₁.le)
    have H₂ := (hβ' Q M hQ s m hm ν (hbnd ν hν)).trans
      (mul_le_mul_of_nonneg_left (hsum c₂ hc₂') hC₂.le)
    refine (add_le_add H₁ H₂).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hC₁₂ (by positivity)
  · intro hm₁ ν hν
    exact (hN₀ hm₁ ν hν).trans
      (mul_le_mul hC₃' (hpow c₃ hc₃') (by positivity) hC.le)
  · intro ν₁ hν₁ ν₂ hν₂
    obtain ⟨h₁, h₂⟩ := hN₁ ν₁ hν₁ ν₂ hν₂
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hC₃' (abs_nonneg _)),
      fun hm₁ => (h₂ hm₁).trans (mul_le_mul_of_nonneg_right hC₃' (abs_nonneg _))⟩

end Phi44.Proofs
