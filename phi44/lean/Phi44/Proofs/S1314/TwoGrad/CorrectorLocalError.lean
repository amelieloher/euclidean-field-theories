module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S12.Integration
import Phi44.Proofs.S1314.TwoGrad.FieldPairing
import Phi44.Proofs.S1314.TwoGrad.OneFormEnergy
import Phi44.Proofs.S1314.TwoGrad.WeakLinear

/-!
# Comparing one localized corrector and resolvent

For a single profile, Lemma 14.2(ii) controls the energy error and
Lemma 14.3(ii) controls the centered corrector pairing. Together
they give the two terms in (5203).
-/

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Phi44.Proofs.TwoGrad

variable {L : ℕ} [NeZero L]

private theorem bounded_profile_memLp {μ : Measure (TorusField L)} [IsProbabilityMeasure μ]
    {θ : TorusField L → ℝ} (hd : Differentiable ℝ θ) {a : ℝ} (ha : ∀ φ, |θ φ| ≤ a)
    (h : TorusSite L → ℝ) (x : TorusSite L) :
    MemLp (fun φ => ((θ φ * h x : ℝ) : ℂ)) 2 μ := by
  have he : MemLp θ 2 μ := memLp_of_bounded (a := -a) (b := a)
    (ae_of_all _ fun φ => abs_le.mp (ha φ)) hd.continuous.aestronglyMeasurable 2
  exact (he.mul_const (h x)).ofReal

private theorem profile_mul_memLp {μ : Measure (TorusField L)} [IsProbabilityMeasure μ]
    {N : TorusField L → TorusSite L → ℂ} (hN : ∀ x, MemLp (fun φ => N φ x) 2 μ)
    {θ : TorusField L → ℝ} (hd : Differentiable ℝ θ) {a : ℝ} (ha : ∀ φ, |θ φ| ≤ a)
    (h : TorusSite L → ℝ) (x : TorusSite L) :
    MemLp (fun φ => N φ x * ((θ φ * h x : ℝ) : ℂ)) 2 μ := by
  have hθ : MemLp (fun φ => ((θ φ * h x : ℝ) : ℂ)) ∞ μ := by
    refine memLp_top_of_bound ((bounded_profile_memLp (μ := μ) hd ha h x).aestronglyMeasurable)
      (a * |h x|) (ae_of_all _ fun φ => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (ha φ) (abs_nonneg _)
  change MemLp ((fun φ => N φ x) * fun φ => ((θ φ * h x : ℝ) : ℂ)) 2 μ
  exact (hN x).mul hθ

/-- Per-profile form error and pairing bound used in Step 4. The
centering term is supplied by the corrector fluctuation theorem. -/
public theorem corrector_profile_error (hCol : Corrector.Stmt) (hRes : HResolventExistsUnique.Stmt)
    (hOne : OneFormIdentity.Stmt) (hL : 3 ≤ L) (mass g r : ℝ) (hg : 0 < g) (hr : 1 ≤ r)
    [IsProbabilityMeasure (torusGibbs L mass g)]
    (N : TorusField L → TorusSite L → ℂ) (GN : TorusSite L → TorusField L → TorusSite L → ℂ)
    (hN : IsCorrector (torusGibbs L mass g) mass g r N GN)
    (θ : TorusField L → ℝ) (a a' : ℝ) (hd : Differentiable ℝ θ) (ha : ∀ φ, |θ φ| ≤ a)
    (ha' : 0 ≤ a') (hGrad : ∀ φ, ∑ x, partialAt θ x φ ^ 2 ≤ a' ^ 2)
    (p : TorusSite L → ℝ) (m : ℂ) (D : ℝ) :
    let μ := torusGibbs L mass g
    let V : TorusField L → TorusSite L → ℂ := fun φ x => (θ φ * p x : ℝ)
    let NV : TorusField L → TorusSite L → ℂ := fun φ x => N φ x * V φ x
    let E := (a + r * a') * r * Real.sqrt (gradSqSites p) + 2 * r * a' * Real.sqrt (normSqSites p)
    ‖l2InnerField μ V (fun φ x => (N φ x - m) * V φ x)‖ ≤ D →
    ∃ (P : TorusField L → TorusSite L → ℂ)
      (GP GD : TorusSite L → TorusField L → TorusSite L → ℂ),
      IsHResolvent μ mass g r V P GP ∧ HVecDomain μ (fun φ x => NV φ x - P φ x) GD ∧
      rNormSq μ mass g r (fun φ x => NV φ x - P φ x) GD ≤ E ^ 2 ∧
      Real.sqrt (sqNormField μ (fun φ x => NV φ x - P φ x)).toReal ≤ E ∧
      ‖l2InnerField μ V P - m * l2InnerField μ V V‖ ≤
        Real.sqrt (sqNormField μ V).toReal * E + D := by
  intro μ V NV E hD
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hV : ∀ x, MemLp (fun φ => V φ x) 2 μ := bounded_profile_memLp hd ha p
  have hNV : ∀ x, MemLp (fun φ => NV φ x) 2 μ := profile_mul_memLp (fun i => (hN.2.2.1 i).1.1) hd ha p
  obtain ⟨P, GP, hP⟩ := (hRes L mass g hg r hr₀ V hV).1
  obtain ⟨GD, hGD, hErr⟩ := (hCol L hL mass g hg r hr).2 N GN hN θ a a' hd ha hGrad ha' p P GP hP
  have hE : 0 ≤ E := by
    have ha₀ : 0 ≤ a := (abs_nonneg (θ 0)).trans (ha 0)
    dsimp only [E]
    positivity
  have hnorm : (sqNormField μ (fun φ x => NV φ x - P φ x)).toReal ≤ E ^ 2 := by
    refine le_trans ?_ hErr
    have hn := corrector_form_nonneg hOne mass g hg _ GD hGD
    unfold rNormSq
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hn)
  have hl := (Real.sqrt_le_sqrt hnorm).trans_eq (Real.sqrt_sq hE)
  refine ⟨P, GP, GD, hP, hGD, hErr, hl, ?_⟩
  let dP (φ : TorusField L) (x : TorusSite L) := P φ x - NV φ x
  let dN (φ : TorusField L) (x : TorusSite L) := (N φ x - m) * V φ x
  have hP' (i) := (hP.2.2.1 i).1.1
  have hdp (i) : MemLp (fun φ => dP φ i) 2 μ := (hP' i).sub (hNV i)
  have hdn (i) : MemLp (fun φ => dN φ i) 2 μ := by
    have heq : (fun φ => dN φ i) = (fun φ => NV φ i) - (fun φ => m * V φ i) := by
      funext φ
      change ((N φ i - m) * V φ i) = NV φ i - m * V φ i
      unfold NV
      ring
    rw [heq]
    exact (hNV i).sub ((hV i).const_mul m)
  have he (φ : TorusField L) (x : TorusSite L) :
      1 * dP φ x + 1 * dN φ x = 1 * P φ x + (-m) * V φ x := by dsimp [dP, dN, NV]; ring
  have hEq : l2InnerField μ V P - m * l2InnerField μ V V =
      l2InnerField μ V dP + l2InnerField μ V dN := by
    have hh := l2InnerField_lincomb hV hdp hdn 1 1
    simp_rw [he] at hh
    rw [l2InnerField_lincomb hV hP' hV 1 (-m)] at hh
    simpa only [one_mul, neg_mul, sub_eq_add_neg] using hh
  have hdpN : (sqNormField μ dP).toReal = (sqNormField μ (fun φ x => NV φ x - P φ x)).toReal := by
    unfold sqNormField
    congr 1
    apply lintegral_congr
    intro φ
    exact Finset.sum_congr rfl fun x _ => by simp only [dP, enorm_sub_rev]
  rw [hEq]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_l2InnerField_le hV hdp).trans (by rw [hdpN]; gcongr))
    hD)

end Phi44.Proofs.TwoGrad
