module

public import Phi44Eps.Statements.S15.VariationalStatements
public import Phi44Eps.Statements.S16.Noise
public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Phi44Eps.Proofs.S1314.SpecificHeat.Literal
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.MeanSource.Derivative
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Laws.Translation
import Phi44Eps.Proofs.S20.Kernels.Calculus

/-!
# The mean of the conditional variance along the lengths

Paper `paper/phi44eps.tex`, Proposition 14.5, Steps 1 and 2 (lines 5331–5360), on a torus.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology Matrix

namespace Phi44Eps.Proofs.SpecificHeat

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- The covariance of `F` and `⟨w_t, φ⟩` under `E_{t,k}`, where `w_t` is the kernel of `K_t^{1/2}`: the derivative of the mean of `F` in the direction `w_t`. -/
@[expose] noncomputable def rowCov (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (F : TorusField N → ℝ) (t : ℝ) (k : TorusField N) : ℝ :=
  cov[fun φ => ∑ y, halfSmoothKernel N t y * φ y, F; torusCutLaw N ε g lam t k]

private theorem isSymm_cut (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) {R : ℝ≥0∞} (hR : 0 < R) : (torusMatrix N ε lam (torusCutKernelTop N ε R)).IsSymm :=
  (((interactionIncreases ε hε lam).2.2 N).1 R hR).1

/-- A continuous function of polynomial growth is square integrable for the laws of the torus. -/
theorem memLp_of_growth (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) {R : ℝ≥0∞} (hR : 0 < R) (h : TorusField N) {F : TorusField N → ℝ} (hF : Continuous F)
    (hp : HasPolyGrowth F) : MemLp F 2 (torusCutLawTop N ε g lam R h) := by
  refine (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 ?_
  refine ((meanSourceDerivative (TorusSite N) g (-lam) _ hg (isSymm_cut hε hR) (fun φ => F φ ^ 2) (hF.pow 2) ?_).2 h).1
  obtain ⟨C, p, hC⟩ := hp
  refine ⟨C ^ 2, p * 2, fun φ => ?_⟩
  rw [norm_pow, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC φ) 2

section Fix

variable (hε : ε ∈ Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) {F : TorusField N → ℝ} (hF : Continuous F) (hp : HasPolyGrowth F)
include hε hg hF hp

private theorem gradient_eq {t : ℝ} (ht : 0 < t) (k : TorusField N) (x : TorusSite N) :
    spinGradient (fun k => ∫ φ, F φ ∂torusCutLaw N ε g lam t k) k x = cov[fun φ => φ x, F; torusCutLaw N ε g lam t k] ∧
      Continuous fun k => cov[fun φ => φ x, F; torusCutLaw N ε g lam t k] := by
  have hS := isSymm_cut (N := N) (lam := lam) hε (ENNReal.ofReal_pos.2 ht)
  rw [torusCutKernelTop, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht.le] at hS
  obtain ⟨h1, h2⟩ := meanSourceDerivative (TorusSite N) g (-lam) _ hg hS F hF hp
  refine ⟨(h2 k).2 x, ?_⟩
  have h3 : Continuous fun k => fderiv ℝ (fun h => ∫ φ, F φ ∂torusCutLaw N ε g lam t h) k (Pi.single x 1) := (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact h3.congr fun k => (h2 k).2 x

private theorem rowCov_eq {t : ℝ} (ht : 0 < t) (w : TorusField N) (k : TorusField N) :
    cov[fun φ => ∑ y, w y * φ y, F; torusCutLaw N ε g lam t k] = ∑ y, w y * cov[fun φ => φ y, F; torusCutLaw N ε g lam t k] := by
  have hP : IsProbabilityMeasure (torusCutLaw N ε g lam t k) := isProbabilityMeasure_ferroLaw hg.1 _ _ _
  have hL : MemLp F 2 (torusCutLaw N ε g lam t k) := by
    have h := memLp_of_growth hε hg (ENNReal.ofReal_pos.2 ht) k hF hp
    rwa [ObsLaws.cutLawTop_ofReal ht] at h
  have hy (y : TorusSite N) : MemLp (fun φ : TorusField N => w y * φ y) 2 (torusCutLaw N ε g lam t k) := (FieldCovariance.memLp_apply hg.1 _ _ _ y).const_mul _
  rw [covariance_fun_sum_left hy hL]
  exact Finset.sum_congr rfl fun y _ => covariance_const_mul_left _

theorem continuous_rowCov {t : ℝ} (ht : 0 < t) : Continuous (rowCov N ε g lam F t) := by
  have h : rowCov N ε g lam F t = fun k => ∑ y, halfSmoothKernel N t y * cov[fun φ => φ y, F; torusCutLaw N ε g lam t k] := funext fun k => rowCov_eq hε hg hF hp ht _ k
  rw [h]
  exact continuous_finsetSum _ fun y _ => (gradient_eq hε hg hF hp ht 0 y).2.const_mul _

/-- The gradient of the mean in the direction `K_t^{1/2}`, at the site `x`, is the value of `rowCov` at the translated source. -/
private theorem grad_eq (hT : ∀ (a : TorusSite N) (φ : TorusField N), F (fun x => φ (x + a)) = F φ) {t : ℝ} (ht : 0 < t) (k : TorusField N) (x : TorusSite N) :
    (halfSmoothMatrix N t *ᵥ spinGradient (fun k => ∫ φ, F φ ∂torusCutLaw N ε g lam t k) k) x = rowCov N ε g lam F t fun y => k (y + x) := by
  have e2 : (torusCutLaw N ε g lam t k).map (fun φ y => φ (y + x)) = torusCutLaw N ε g lam t fun y => k (y + x) := by
    refine (FreeInequalities.ferroLaw_map_equiv (Equiv.addRight x) g (-lam) (torusMatrix N ε lam (torusCutKernel N ε t)) k).trans ?_
    have e : (torusMatrix N ε lam (torusCutKernel N ε t)).submatrix (Equiv.addRight x) (Equiv.addRight x) = torusMatrix N ε lam (torusCutKernel N ε t) := by
      ext x y
      simp only [Matrix.submatrix_apply, Equiv.coe_addRight, torusMatrix, add_sub_add_right_eq_sub, add_left_inj]
    rw [e]
    rfl
  have hm : Measurable fun (φ : TorusField N) y => φ (y + x) := by fun_prop
  have hs (y : TorusSite N) : halfSmoothMatrix N t x (y + x) = halfSmoothKernel N t y := by
    rw [halfSmoothMatrix, Matrix.circulant_apply, sub_add_cancel_right]
    exact LowerKernel.torusLaplaceKernel_neg (fun s => Real.exp (-(t ^ 2 / 2) * s)) y
  have e1 : (halfSmoothMatrix N t *ᵥ spinGradient (fun k => ∫ φ, F φ ∂torusCutLaw N ε g lam t k) k) x =
      ∑ y, halfSmoothKernel N t y * cov[fun φ => φ (y + x), F; torusCutLaw N ε g lam t k] := by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (Equiv.addRight x)]
    exact Finset.sum_congr rfl fun y _ => congrArg₂ (· * ·) (hs y) (gradient_eq hε hg hF hp ht k (y + x)).1
  have hP : IsProbabilityMeasure (torusCutLaw N ε g lam t k) := isProbabilityMeasure_ferroLaw hg.1 _ _ _
  have hL : MemLp F 2 (torusCutLaw N ε g lam t k) := by
    have h := memLp_of_growth hε hg (ENNReal.ofReal_pos.2 ht) k hF hp
    rwa [ObsLaws.cutLawTop_ofReal ht] at h
  have e3 : F ∘ (fun (φ : TorusField N) y => φ (y + x)) = F := funext fun φ => hT x φ
  rw [e1, rowCov, ← e2, covariance_map (by fun_prop : Continuous fun φ : TorusField N => ∑ y, halfSmoothKernel N t y * φ y).aestronglyMeasurable hF.aestronglyMeasurable hm.aemeasurable, e3]
  change _ = cov[fun φ : TorusField N => ∑ y, halfSmoothKernel N t y * φ (y + x), F; torusCutLaw N ε g lam t k]
  have hy (y : TorusSite N) : MemLp (fun φ : TorusField N => halfSmoothKernel N t y * φ (y + x)) 2 (torusCutLaw N ε g lam t k) :=
    (FieldCovariance.memLp_apply hg.1 _ _ _ (y + x)).const_mul _
  rw [covariance_fun_sum_left hy hL]
  exact Finset.sum_congr rfl fun y _ => (covariance_const_mul_left _).symm

/-- The mean square of the gradient is `N³` times the mean square of one entry. -/
private theorem integral_grad (hT : ∀ (a : TorusSite N) (φ : TorusField N), F (fun x => φ (x + a)) = F φ) {t : ℝ} (ht : 0 < t)
    (hi : Integrable (gradSqAt N ε g lam F t) (torusObsLaw N ε g lam t ⊤ 0)) :
    Integrable (fun k => rowCov N ε g lam F t k ^ 2) (torusObsLaw N ε g lam t ⊤ 0) ∧
      ∫ k, gradSqAt N ε g lam F t k ∂torusObsLaw N ε g lam t ⊤ 0 = (N : ℝ) ^ 3 * ∫ k, rowCov N ε g lam F t k ^ 2 ∂torusObsLaw N ε g lam t ⊤ 0 := by
  have hc : Continuous fun k => rowCov N ε g lam F t k ^ 2 := (continuous_rowCov hε hg hF hp ht).pow 2
  have e (k : TorusField N) : gradSqAt N ε g lam F t k = ∑ x, rowCov N ε g lam F t (fun y => k (y + x)) ^ 2 := by
    rw [gradSqAt, sqNorm]
    exact Finset.sum_congr rfl fun x _ => by rw [grad_eq hε hg hF hp hT ht]
  have hi0 : Integrable (fun k => rowCov N ε g lam F t k ^ 2) (torusObsLaw N ε g lam t ⊤ 0) := by
    refine hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun k => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), e k]
    have h := Finset.single_le_sum (f := fun x => rowCov N ε g lam F t (fun y => k (y + x)) ^ 2) (fun x _ => sq_nonneg _) (Finset.mem_univ 0)
    simpa only [add_zero] using h
  refine ⟨hi0, ?_⟩
  have hx (x : TorusSite N) : Integrable (fun k => rowCov N ε g lam F t (fun y => k (y + x)) ^ 2) (torusObsLaw N ε g lam t ⊤ 0) ∧
      ∫ k, rowCov N ε g lam F t (fun y => k (y + x)) ^ 2 ∂torusObsLaw N ε g lam t ⊤ 0 = ∫ k, rowCov N ε g lam F t k ^ 2 ∂torusObsLaw N ε g lam t ⊤ 0 := by
    have h1 := ObsLaws.obsLaw_translate (N := N) (ε := ε) (lam := lam) hg.1 (ObsLaws.posSemidef_window hε.1 hε.2 ht le_top) 0 x
    have hm : Measurable fun (φ : TorusField N) y => φ (y + x) := by fun_prop
    have h2 : (torusObsLaw N ε g lam t ⊤ 0).map (fun (k : TorusField N) y => k (y + x)) = torusObsLaw N ε g lam t ⊤ 0 := h1
    refine ⟨?_, ?_⟩
    · rw [← h2] at hi0
      exact hi0.comp_measurable hm
    · conv_rhs => rw [← h2]
      exact (integral_map hm.aemeasurable hc.aestronglyMeasurable).symm
  simp only [e]
  rw [integral_finsetSum _ fun x _ => (hx x).1]
  simp only [(hx _).2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [ZMod.card]

/-- **The variance without cutoff** (e.therm.variance, line 5338), with the integral over all lengths from `r` on. -/
theorem variance_top (hT : ∀ (a : TorusSite N) (φ : TorusField N), F (fun x => φ (x + a)) = F φ) {r : ℝ} (hr : 0 < r) :
    (∀ t ∈ Ici r, Integrable (fun k => rowCov N ε g lam F t k ^ 2) (torusObsLaw N ε g lam t ⊤ 0)) ∧
    IntegrableOn (fun t => alphaExp ε * cutMass ε t / t * ((N : ℝ) ^ 3 * ∫ k, rowCov N ε g lam F t k ^ 2 ∂torusObsLaw N ε g lam t ⊤ 0)) (Ici r) ∧
      Var[F; torusCutLawTop N ε g lam ⊤ 0] = meanCondCov N ε g lam r ⊤ 0 F F +
        ∫ t in Ici r, alphaExp ε * cutMass ε t / t * ((N : ℝ) ^ 3 * ∫ k, rowCov N ε g lam F t k ^ 2 ∂torusObsLaw N ε g lam t ⊤ 0) := by
  obtain ⟨h0, h1, h2⟩ := variance_literal hε hg hF.measurable (memLp_of_growth hε hg ENNReal.zero_lt_top 0 hF hp) hr
  have h (t : ℝ) (ht : t ∈ Ici r) := integral_grad hε hg hF hp hT (hr.trans_le ht) (h0 t ht)
  have e (t : ℝ) (ht : t ∈ Ici r) : alphaExp ε * cutMass ε t / t * ∫ k, gradSqAt N ε g lam F t k ∂torusObsLaw N ε g lam t ⊤ 0 =
      alphaExp ε * cutMass ε t / t * ((N : ℝ) ^ 3 * ∫ k, rowCov N ε g lam F t k ^ 2 ∂torusObsLaw N ε g lam t ⊤ 0) := by rw [(h t ht).2]
  exact ⟨fun t ht => (h t ht).1, (integrableOn_congr_fun e measurableSet_Ici).1 h1, h2.trans (congrArg _ (setIntegral_congr_fun measurableSet_Ici e))⟩

end Fix

end Phi44Eps.Proofs.SpecificHeat
