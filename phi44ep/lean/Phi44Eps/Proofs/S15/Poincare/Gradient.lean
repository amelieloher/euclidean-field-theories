module

public import Phi44Eps.Statements.S15.VariationalStatements
public import Phi44Eps.Statements.Foundations.FndB.ScaleCalculus
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.MeanSource.Derivative
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Gaussian
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.Foundations.ScaleCalculus.Root
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S9.Tangent.Response
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Variance.Mixture

/-!
# The gradient of a conditional mean

Paper `paper/phi44eps.tex`, lines 5882–5886. For `0 < t ≤ r` the function `f_t(k) = 𝔼_{t,k}[F]` satisfies `|K_t^{1/2} ∂f_t(k)|² ≤ χ_r var_{t,k}(F)` (`scaleGradientSq_le`): the derivative of `f_t` is the covariance of the field and `F`,
the norm of the covariance matrix is at most its largest row sum, and by Lemma 5.5(ii) and the monotonicity in the length this is at most `χ_r`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Poincare

/-- A matrix with nonnegative entries is bounded by its row and column sums. -/
private theorem form_le {X : Type*} [Fintype X] {M : X → X → ℝ} {c : ℝ} (h0 : ∀ x y, 0 ≤ M x y) (h1 : ∀ x, ∑ y, M x y ≤ c) (h2 : ∀ y, ∑ x, M x y ≤ c) (v : X → ℝ) :
    ∑ x, ∑ y, M x y * (v x * v y) ≤ c * ∑ x, v x ^ 2 := by
  have a1 : ∑ x, ∑ y, M x y * v x ^ 2 ≤ c * ∑ x, v x ^ 2 := by
    simp only [← Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h1 x) (sq_nonneg _)
  have a2 : ∑ x, ∑ y, M x y * v y ^ 2 ≤ c * ∑ x, v x ^ 2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h2 x) (sq_nonneg _)
  have a3 : 2 * ∑ x, ∑ y, M x y * (v x * v y) ≤ ∑ x, ∑ y, M x y * v x ^ 2 + ∑ x, ∑ y, M x y * v y ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by nlinarith [mul_nonneg (h0 x y) (sq_nonneg (v x - v y))]
  linarith

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ}

/-- `|K_t^{1/2} v|² ≤ |v|²`. -/
private theorem sqNorm_halfSmooth_le (t : ℝ) (v : TorusField N) : sqNorm (halfSmoothMatrix N t *ᵥ v) ≤ sqNorm v := by
  have hs : ∑ x, torusSmoothingKernel N t x = 1 := Kernels.sum_torusHeatKernel N _
  rw [Scale.sqNorm_halfSmooth]
  refine (form_le (c := 1) (fun x y => Kernels.torusHeatKernel_nonneg N (sq_nonneg t) _) (fun x => ?_) (fun y => ?_) v).trans_eq (one_mul _)
  · exact ((Equiv.sum_comp (Equiv.subLeft x) (torusSmoothingKernel N t)).trans hs).le
  · exact ((Equiv.sum_comp (Equiv.subRight y) (torusSmoothingKernel N t)).trans hs).le

/-- The second moments at zero source are invariant under translations. -/
private theorem pairMoment_translate (r : ℝ) (a x y : TorusSite N) :
    pairMoment (torusCutLaw N ε g lam r 0) (x + a) (y + a) = pairMoment (torusCutLaw N ε g lam r 0) x y := by
  have h1 : (torusCutLaw N ε g lam r 0).map (fun φ x => φ (x + a)) = torusCutLaw N ε g lam r 0 := by
    refine (FreeInequalities.ferroLaw_map_equiv (Equiv.addRight a) g (-lam) (torusMatrix N ε lam (torusCutKernel N ε r)) 0).trans ?_
    have e : (torusMatrix N ε lam (torusCutKernel N ε r)).submatrix (Equiv.addRight a) (Equiv.addRight a) = torusMatrix N ε lam (torusCutKernel N ε r) := by
      ext x y
      simp only [Matrix.submatrix_apply, Equiv.coe_addRight, torusMatrix, add_sub_add_right_eq_sub, add_left_inj]
    rw [e]
    rfl
  have hT : Measurable fun (φ : TorusField N) x => φ (x + a) := by fun_prop
  conv_rhs => rw [← h1]
  rw [pairMoment, pairMoment, integral_map hT.aemeasurable (by fun_prop : Continuous fun φ : TorusField N => φ x * φ y).aestronglyMeasurable]

private theorem sum_pairMoment (r : ℝ) (x : TorusSite N) : ∑ y, pairMoment (torusCutLaw N ε g lam r 0) x y = ∑ y, twoPoint (torusCutLaw N ε g lam r 0) y := by
  rw [← Equiv.sum_comp (Equiv.addRight x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h := pairMoment_translate (ε := ε) (g := g) (lam := lam) r x 0 y
  rw [zero_add] at h
  exact h.trans (twoPoint_eq_pairMoment _ y).symm

/-- The correlations increase with the length. -/
private theorem pairMoment_mono (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) {t r : ℝ} (ht : 0 < t) (htr : t ≤ r) (x y : TorusSite N) :
    pairMoment (torusCutLaw N ε g lam t 0) x y ≤ pairMoment (torusCutLaw N ε g lam r 0) x y := by
  have hJ (u : ℝ) (hu : 0 < u) : torusCutInteraction N ε lam (.ofReal u) = torusMatrix N ε lam (torusCutKernel N ε u) := by
    rw [torusCutInteraction, torusCutKernelTop, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hu.le]
  have hm := ((interactionIncreases ε hε lam).2.2 N).2 (.ofReal t) (.ofReal r) (ENNReal.ofReal_pos.2 ht) (ENNReal.ofReal_le_ofReal htr)
  rw [hJ t ht, hJ r (ht.trans_le htr)] at hm
  have h := (nonnegativeField (TorusSite N) g (-lam) _ 0 hg (ObsEnergy.isFerromagnetic_torusMatrix_cut hε lam ht) fun _ => le_rfl).2.2 (-lam) _ 0
    (ObsEnergy.isFerromagnetic_torusMatrix_cut hε lam (ht.trans_le htr)) le_rfl hm (fun _ => le_rfl) 2 ![x, y]
  rwa [spinMoment_pair, spinMoment_pair] at h

/-- The variance of a linear function: `var_{t,k}(X_v) ≤ χ_r |v|²`. -/
private theorem variance_linear_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) {t r : ℝ} (ht : 0 < t) (htr : t ≤ r) (k v : TorusField N) :
    Var[fun φ : TorusField N => ∑ x, v x * φ x; torusCutLaw N ε g lam t k] ≤ (∑ x, twoPoint (torusCutLaw N ε g lam r 0) x) * ∑ x, v x ^ 2 := by
  have hP : IsProbabilityMeasure (torusCutLaw N ε g lam t k) := isProbabilityMeasure_ferroLaw hg.1 _ _ _
  have hL (x : TorusSite N) : MemLp (fun φ : TorusField N => v x * φ x) 2 (torusCutLaw N ε g lam t k) := (FieldCovariance.memLp_apply hg.1 _ _ _ x).const_mul _
  have h1 : Var[fun φ : TorusField N => ∑ x, v x * φ x; torusCutLaw N ε g lam t k] = ∑ x, ∑ y, fieldCov (torusCutLaw N ε g lam t k) x y * (v x * v y) := by
    rw [variance_fun_sum hL]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, fieldCov]
    ring
  have h2 (x y : TorusSite N) : fieldCov (torusCutLaw N ε g lam t k) x y ≤ pairMoment (torusCutLaw N ε g lam r 0) x y := by
    refine ((SourceTangent.fieldCov_bounds hε.1 hε.2 hg ht k x y).2).trans ?_
    rw [SourceTangent.fieldCov_zero_eq_pairMoment hg]
    exact pairMoment_mono hε hg ht htr x y
  rw [h1]
  refine form_le (fun x y => (SourceTangent.fieldCov_bounds hε.1 hε.2 hg ht k x y).1) (fun x => ?_) (fun y => ?_) v
  · exact (Finset.sum_le_sum fun y _ => h2 x y).trans_eq (sum_pairMoment r x)
  · refine (Finset.sum_le_sum fun x _ => h2 x y).trans_eq ?_
    simp only [pairMoment_comm _ _ y]
    exact sum_pairMoment r y

/-- The field of the pair `(φ, h_s)` that belongs to `(t,k)` has the law `E_{t,k}`. -/
theorem map_fst_pairLaw (s : ℝ) {t : ℝ} (ht : 0 < t) (k : TorusField N) : (torusObsPairLaw N ε g lam s (.ofReal t) k).map Prod.fst = torusCutLaw N ε g lam t k := by
  have hG := ObsEnergy.isGaussian_centredGaussian (torusWindowMatrix N ε s (.ofReal t))
  rw [torusObsPairLaw, Measure.map_map measurable_fst (by fun_prop : Continuous fun p : TorusField N × TorusField N => (p.1, k + torusWindowMatrix N ε s (.ofReal t) *ᵥ p.1 + p.2)).measurable]
  refine Measure.map_fst_prod.trans ?_
  rw [measure_univ, one_smul, ObsLaws.cutLawTop_ofReal ht]

/-- For a function of the field alone the mean `f_t(k)` is that of `E_{t,k}`. -/
theorem scaleMean_fst (s : ℝ) {t : ℝ} (ht : 0 < t) {F : TorusField N → ℝ} (hF : Measurable F) (k : TorusField N) :
    scaleMean N ε g lam s (fun p => F p.1) t k = ∫ φ, F φ ∂torusCutLaw N ε g lam t k := by
  rw [scaleMean, ← map_fst_pairLaw s ht, integral_map measurable_fst.aemeasurable hF.aestronglyMeasurable]

/-- **The gradient of a conditional mean**: `|K_t^{1/2} ∂f_t(k)|² ≤ χ_r var_{t,k}(F)` for `t ≤ r` and bounded continuous `F`. -/
theorem scaleGradientSq_le (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : IsFerroParam g (-lam)) (s : ℝ) {t r : ℝ} (ht : 0 < t) (htr : t ≤ r) {F : TorusField N → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : ∀ φ, |F φ| ≤ C) (k : TorusField N) :
    scaleGradientSq N ε g lam s (fun p => F p.1) t k ≤ (∑ x, twoPoint (torusCutLaw N ε g lam r 0) x) * Var[F; torusCutLaw N ε g lam t k] := by
  have hP : IsProbabilityMeasure (torusCutLaw N ε g lam t k) := isProbabilityMeasure_ferroLaw hg.1 _ _ _
  have hJ := ObsEnergy.isFerromagnetic_torusMatrix_cut (N := N) hε lam ht
  have hFL : MemLp F 2 (torusCutLaw N ε g lam t k) := MemLp.of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)
  set v := spinGradient (scaleMean N ε g lam s (fun p => F p.1) t) k with hv
  have hcov (x : TorusSite N) : v x = cov[fun φ => φ x, F; torusCutLaw N ε g lam t k] := by
    have e : scaleMean N ε g lam s (fun p => F p.1) t = fun k => ∫ φ, F φ ∂torusCutLaw N ε g lam t k := funext fun k => scaleMean_fst s ht hF.measurable k
    rw [hv, e]
    exact ((meanSourceDerivative (TorusSite N) g (-lam) _ hg hJ.1 F hF ⟨C, 0, fun φ => by simpa using hC φ⟩).2 k).2 x
  have hL (x : TorusSite N) : MemLp (fun φ : TorusField N => v x * φ x) 2 (torusCutLaw N ε g lam t k) := (FieldCovariance.memLp_apply hg.1 _ _ _ x).const_mul _
  have h1 : ∑ x, v x ^ 2 = cov[fun φ : TorusField N => ∑ x, v x * φ x, F; torusCutLaw N ε g lam t k] := by
    rw [covariance_fun_sum_left hL hFL]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [covariance_const_mul_left, ← hcov, pow_two]
  have hS : MemLp (fun φ : TorusField N => ∑ x, v x * φ x) 2 (torusCutLaw N ε g lam t k) := memLp_finsetSum Finset.univ fun x _ => hL x
  have h2 := ObsVariance.sq_covariance_le hS hFL
  rw [← h1] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_right (variance_linear_le hε hg ht htr k v) (variance_nonneg F _))
  have h0 : 0 ≤ ∑ x, v x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hchi : 0 ≤ ∑ x, twoPoint (torusCutLaw N ε g lam r 0) x := Finset.sum_nonneg fun x _ => SourceTangent.twoPoint_nonneg hε.1 hε.2 hg (ht.trans_le htr) x
  refine (sqNorm_halfSmooth_le t v).trans ?_
  change ∑ x, v x ^ 2 ≤ _
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hchi (variance_nonneg F _)
  · refine le_of_mul_le_mul_right ?_ h
    linarith

end Phi44Eps.Proofs.Poincare
