module

public import Phi44.Statements.S1314.Columns
public import Phi44.Statements.S1314.Kernel
public import Phi44.Statements.S1314.DynLimit
public import Phi44.Statements.S12.Integration
public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S1314.Columns.OffDiagonal
import Phi44.Proofs.S1314.Columns.Deterministic
import Phi44.Proofs.S1314.Columns.Commutator
import Phi44.Proofs.S1314.Analytic.TorusSolutions

/-!
# Lemma 14.2: the corrector

The weighted resolvent estimate and the two-scale expansion of
paper lines 5141–5182.
-/

noncomputable section

open MeasureTheory

namespace Phi44.Proofs

open Columns

private theorem corrector_with_multiplier (h1 : OneFormIdentity.Stmt)
    (h2 : HResolventExistsUnique.Stmt) (h3 : CorrectorResponseBridge.Stmt)
    (h4 : TorusSectorResponseBridge.Stmt) (h5 : KernelTorus.Stmt) (h6 : TorusLangevinExists.Stmt)
    {L : ℕ} [NeZero L] (mass g R : ℝ) (hg : 0 < g) (hR : 0 < R)
    {N u : SiteField L} {GN Gu : SiteGrad L}
    (hN : IsCorrector (torusGibbs L mass g) mass g R N GN)
    (θ : TorusField L → ℝ) (a a' : ℝ) (hθ : Differentiable ℝ θ) (ha : ∀ φ, |θ φ| ≤ a)
    (ha' : ∀ φ, ∑ x, partialAt θ x φ ^ 2 ≤ a' ^ 2) (ha'₀ : 0 ≤ a')
    (h : TorusSite L → ℝ)
    (hu : IsHResolvent (torusGibbs L mass g) mass g R
      (fun φ x => Complex.ofReal (θ φ * h x)) u Gu) :
    ∃ Gd, HVecDomain (torusGibbs L mass g) (fun φ x => N φ x * Complex.ofReal (θ φ * h x) - u φ x) Gd ∧
      rNormSq (torusGibbs L mass g) mass g R (fun φ x => N φ x * Complex.ofReal (θ φ * h x) - u φ x) Gd ≤
        ((a + R * a') * R * Real.sqrt (gradSqSites h) + 2 * R * a' * Real.sqrt (normSqSites h)) ^ 2 := by
  let μ := torusGibbs L mass g
  let _ : IsProbabilityMeasure μ := analytic_torusGibbs_probability L mass g hg
  obtain ⟨v, Gv, hv⟩ := (h2 L mass g hg R hR (fun _ x => (h x : ℂ)) fun _ => memLp_const _).1
  let p := siteMul h N
  let Gp := siteMulGrad h GN
  have hp := domain_siteMul hN.2.2.1 h
  obtain ⟨h0, hb0⟩ := corrector_deterministic h2 h3 h4 h5 h6 mass g R hg hR h hN hv
  have hθp := domain_fieldMul mass g hg hθ ha ha' ha'₀ hp
  have hθv := domain_fieldMul mass g hg hθ ha ha' ha'₀ hv.2.2.1
  have hθ0 := domain_fieldMul mass g hg hθ ha ha' ha'₀ h0
  let d := fieldMul θ p - u
  let Gd := fieldMulGrad θ p Gp - Gu
  have hd : HVecDomain μ d Gd := domain_sub hθp hu.2.2.1
  have hD (φ : TorusField L) (x : TorusSite L) :
      d φ x = N φ x * Complex.ofReal (θ φ * h x) - u φ x := by
    simp only [d, Pi.sub_apply, fieldMul, p, siteMul, Complex.ofReal_mul]
    ring
  have heq : d = fun φ x => N φ x * Complex.ofReal (θ φ * h x) - u φ x :=
    funext fun φ => funext (hD φ)
  refine ⟨Gd, heq ▸ hd, ?_⟩
  rw [← heq, ← witten_norm_sq h1 mass g R hg hd]
  let e := fieldMul θ v - u
  let Ge := fieldMulGrad θ v Gv - Gu
  have he : HVecDomain μ e Ge := domain_sub hθv hu.2.2.1
  have hde : d - e = fieldMul θ (p - v) := by
    funext φ x
    simp only [d, e, Pi.sub_apply, fieldMul]
    ring
  have hGde : Gd - Ge = fieldMulGrad θ (p - v) (Gp - Gv) := by
    funext x φ y
    simp only [Gd, Ge, Pi.sub_apply, fieldMulGrad]
    ring
  have hW := witten_sub h1 mass g R hg hd he
  simp only [hde, hGde] at hW
  have hW' : witten h1 mass g R hg d Gd hd =
      witten h1 mass g R hg (fieldMul θ (p - v)) (fieldMulGrad θ (p - v) (Gp - Gv)) hθ0 +
      witten h1 mass g R hg e Ge he := by
    rw [hW, sub_add_cancel]
  have hgrad : 0 ≤ gradSqSites h := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn0 : ‖witten h1 mass g R hg (p - v) (Gp - Gv) h0‖ ≤ R * Real.sqrt (gradSqSites h) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hgrad, witten_norm_sq]
    exact hb0
  have ha₀ : 0 ≤ a := (abs_nonneg _).trans (ha 0)
  have hnθ := witten_mul_norm h1 mass g R hg hθ ha ha' ha'₀ hR.le h0 hθ0
  have hne := corrector_commutator h1 mass g R hg hθ ha ha' ha'₀ hR.le h hv hu
  have hmul := mul_le_mul_of_nonneg_left hn0 (show 0 ≤ a + R * a' by positivity)
  have hnorm : ‖witten h1 mass g R hg d Gd hd‖ ≤
      ((a + R * a') * R * Real.sqrt (gradSqSites h) + 2 * R * a' * Real.sqrt (normSqSites h)) := by
    rw [hW']
    exact (norm_add_le _ _).trans (add_le_add (hnθ.trans (by simpa only [mul_assoc] using hmul)) hne)
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

public theorem corrector_of (h1 : OneFormIdentity.Stmt) (h2 : HResolventExistsUnique.Stmt)
    (h3 : CorrectorResponseBridge.Stmt) (h4 : TorusSectorResponseBridge.Stmt) (h5 : KernelTorus.Stmt)
    (h6 : TorusLangevinExists.Stmt) (_h7 : ResponseFamily.ExistsUnique.Stmt) : Corrector.Stmt := by
  intro L _ _ mass g hg R hR
  constructor
  · exact corrector_offDiagonal h1 mass g R hg hR
  · intro N GN hN θ a a' hθ ha ha' ha'₀ h u Gu hu
    exact corrector_with_multiplier h1 h2 h3 h4 h5 h6 mass g R hg (by linarith)
      hN θ a a' hθ ha ha' ha'₀ h hu

end Phi44.Proofs
