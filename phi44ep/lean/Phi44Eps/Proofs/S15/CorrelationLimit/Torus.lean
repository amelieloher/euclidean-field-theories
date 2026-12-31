module

public import Phi44Eps.Defs.S15.Response
import Phi44Eps.Proofs.S15.Correlation.Convex
import Phi44Eps.Proofs.S15.Correlation.Kernel
import Phi44Eps.Proofs.S15.Correlation.Main
import Phi44Eps.Proofs.S15.Correlation.Semigroup
import Phi44Eps.Proofs.S15.Correlation.Torus
import Phi44Eps.Proofs.S15.CorrelationLimit.Semigroup
import Phi44Eps.Proofs.S15.CorrelationLimit.Taylor

/-!
# The covariances on tori: what passes to the critical limit

`IsTorusCorr ε g lam c` collects the properties of `c(x,y)(t) = 𝔼[φ(0,x) φ(t,y)]` for the stationary dynamics on a torus that are used in Step 3 of the proof of Lemma 15.7 (`paper/phi44eps.tex`, lines 5770–5777). The field
`taylor` is new: the error of the Taylor formula of first order at `t` is at most `(4/t) d²`, with the same constant for every torus. In the paper it is hidden in the limit of the spectral measures.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Phi44Eps.Proofs.CorrelationLimit

open Correlation

variable {n : ℕ} [NeZero n] {ε lam : ℝ} {g : ℝ≥0∞}

/-- The properties of the covariance `c(x,y)(t) = 𝔼[φ(0,x) φ(t,y)]` on a torus. -/
structure IsTorusCorr (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (c : TorusSite n → TorusSite n → ℝ → ℝ) : Prop where
  differentiableAt : ∀ x y t, 0 < t → DifferentiableAt ℝ (c x y) t
  nonneg : ∀ x y t, 0 < t → 0 ≤ -deriv (c x y) t
  le_kernel : ∀ x y t, 0 < t → -deriv (c x y) t ≤ Real.exp (-lam * t) * torusLaplaceKernel n (fun s => Real.exp (-t * s ^ (alphaExp ε / 2))) (x - y)
  lower : ∀ t, 0 < t → Real.exp (-t * (torusKineticKernel n ε 0 + lam + 3 * g.toReal * c 0 0 0)) ≤ -deriv (c 0 0) t
  sum_le : ∀ x t, 0 < t → ∑ y, -deriv (c x y) t ≤ 1
  symm : ∀ x y, c x y = c y x
  translation : ∀ x y z, c (x + z) (y + z) = c x y
  taylor : ∀ x y t d, 0 < t → |d| ≤ t / 2 → |c x y (t + d) - c x y t - d * deriv (c x y) t| ≤ 4 / t * d ^ 2

theorem IsTorusCorr.le_one {c : TorusSite n → TorusSite n → ℝ → ℝ} (h : IsTorusCorr ε g lam c) (x y : TorusSite n) {t : ℝ} (ht : 0 < t) : |deriv (c x y) t| ≤ 1 := by
  have h1 := h.nonneg x y t ht
  rw [abs_of_nonpos (neg_nonneg.1 h1)]
  exact (Finset.single_le_sum (f := fun y => -deriv (c x y) t) (fun y _ => h.nonneg x y t ht) (Finset.mem_univ y)).trans (h.sum_le x t ht)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : TorusSite n → ℝ≥0 → Ω → ℝ} {φ : ℝ≥0 → Ω → TorusField n}

/-- `∑_y (-∂ₜ 𝔼[φ(0,x) φ(t,y)]) ≤ 1` (paper, line 5750). -/
private theorem sum_neg_deriv_le (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (hφ : IsTorusDynamics ε g lam n W φ P) (x : TorusSite n)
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

/-- The correlation of `φ(x) + a φ(y)` with itself. -/
private theorem observableCorr_pair (hg : 0 < g) (hg' : g < ⊤) (h : IsTorusDynamics ε g lam n W φ P) (x y : TorusSite n) (a r : ℝ) :
    observableCorr φ P (fun u => u x + a * u y) (fun u => u x + a * u y) r = timeCorr φ P x x r + 2 * a * timeCorr φ P x y r + a ^ 2 * timeCorr φ P y y r := by
  have hi (x y) := integrable_spin_mul hg hg' h r.toNNReal x y
  have e : ∀ ω, (φ 0 ω x + a * φ 0 ω y) * (φ r.toNNReal ω x + a * φ r.toNNReal ω y) = φ 0 ω x * φ r.toNNReal ω x + a * (φ 0 ω x * φ r.toNNReal ω y) +
      a * (φ 0 ω y * φ r.toNNReal ω x) + a ^ 2 * (φ 0 ω y * φ r.toNNReal ω y) := fun ω => by ring
  have hs := congrFun (timeCorr_symm hg hg' h y x) r
  simp only [observableCorr, e]
  have h1 : Integrable (fun ω => a * (φ 0 ω x * φ r.toNNReal ω y)) P := (hi x y).const_mul a
  have h2 : Integrable (fun ω => a * (φ 0 ω y * φ r.toNNReal ω x)) P := (hi y x).const_mul a
  have h3 : Integrable (fun ω => a ^ 2 * (φ 0 ω y * φ r.toNNReal ω y)) P := (hi y y).const_mul _
  have h4 : Integrable (fun ω => φ 0 ω x * φ r.toNNReal ω x + a * (φ 0 ω x * φ r.toNNReal ω y)) P := (hi x x).add h1
  have h5 : Integrable (fun ω => φ 0 ω x * φ r.toNNReal ω x + a * (φ 0 ω x * φ r.toNNReal ω y) + a * (φ 0 ω y * φ r.toNNReal ω x)) P := h4.add h2
  rw [integral_add h5 h3, integral_add h4 h2, integral_add (hi x x) h1, integral_const_mul, integral_const_mul, integral_const_mul]
  change timeCorr φ P x x r + a * timeCorr φ P x y r + a * timeCorr φ P y x r + a ^ 2 * timeCorr φ P y y r = _
  rw [hs]
  ring

/-- The derivatives are Lipschitz continuous away from `t = 0`, uniformly in the torus. By polarisation the covariance of two sites is a difference of two correlations of a function with itself. -/
private theorem deriv_timeCorr_lipschitz (hg : 0 < g) (hg' : g < ⊤) (h : IsTorusDynamics ε g lam n W φ P) (hd : ∀ x y t, 0 < t → DifferentiableAt ℝ (timeCorr φ P x y) t)
    (h1 : ∀ x y t, 0 < t → |deriv (timeCorr φ P x y) t| ≤ 1) (x y : TorusSite n) {b s t : ℝ} (hb : 0 < b) (hs : b ≤ s) (hst : s ≤ t) :
    |deriv (timeCorr φ P x y) t - deriv (timeCorr φ P x y) s| ≤ 2 / b * (t - s) := by
  have key (a : ℝ) (ha : |a| = 1) := by
    have ha2 : a ^ 2 = 1 := by rw [← sq_abs, ha, one_pow]
    have hF : MemLp (fun u : TorusField n => u x + a * u y) 2 (ferroLaw g 0 (torusMatrix n ε lam 0) 0) := (memLp_spin hg hg' x).add ((memLp_spin hg hg' y).const_mul a)
    have hO {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) := observableCorr_differences (isSymm_torusInteraction n ε) hg hg' torusMatrix_eq (isLangevinFrom_of_torus hg' h) hF hs hst
    have hder (r : ℝ) (hr : 0 < r) : HasDerivAt (observableCorr φ P (fun u => u x + a * u y) (fun u => u x + a * u y))
        (deriv (timeCorr φ P x x) r + 2 * a * deriv (timeCorr φ P x y) r + a ^ 2 * deriv (timeCorr φ P y y) r) r := by
      rw [funext fun r => observableCorr_pair hg hg' h x y a r]
      exact ((hd x x r hr).hasDerivAt.add ((hd x y r hr).hasDerivAt.const_mul _)).add ((hd y y r hr).hasDerivAt.const_mul _)
    refine deriv_lipschitz (B := 4) hb (fun s t hs hst => (hO hs hst).1) (fun t d ht hd => ((hO ht le_rfl).2 d hd).1) (fun s t d hs hst hd => ((hO hs hst).2 d hd).2) (fun r d hr hd => ?_)
      hder hs hst
    have h2 := (convex_Icc r (r + d)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 4) (x := r) (y := r + d) (fun q hq => (hder q (hr.trans_le hq.1)).hasDerivWithinAt)
      (fun q hq => ?_) (Set.left_mem_Icc.2 (le_add_of_nonneg_right hd)) (Set.right_mem_Icc.2 (le_add_of_nonneg_right hd))
    · rw [add_sub_cancel_left, Real.norm_of_nonneg hd, Real.norm_eq_abs] at h2
      linarith only [(abs_le.1 h2).1]
    · have hq0 : 0 < q := hr.trans_le hq.1
      rw [ha2, one_mul, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
      rw [abs_mul, abs_mul, ha, abs_two]
      linarith only [h1 x x q hq0, h1 x y q hq0, h1 y y q hq0]
  have h2 := key 1 abs_one
  have h3 := key (-1) (by rw [abs_neg, abs_one])
  have e : 2 * 4 / b * (t - s) = 4 * (2 / b * (t - s)) := by ring
  rw [e] at h2 h3
  rw [abs_le]
  constructor <;> linarith only [h2.1, h2.2, h3.1, h3.2]

/-- The covariance of the stationary dynamics on a torus. -/
theorem isTorusCorr_timeCorr (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 5)) (hg : 0 < g) (hg' : g < ⊤) (h : IsTorusDynamics ε g lam n W φ P) : IsTorusCorr ε g lam (timeCorr φ P) := by
  have hB := correlationDerivativeBounds ε hε g hg hg' lam n Ω P W φ h
  have h1 (x y : TorusSite n) (t : ℝ) (ht : 0 < t) : |deriv (timeCorr φ P x y) t| ≤ 1 := by
    rw [abs_of_nonpos (neg_nonneg.1 (hB x y t ht).2.1)]
    exact (Finset.single_le_sum (f := fun y => -deriv (timeCorr φ P x y) t) (fun y _ => (hB x y t ht).2.1) (Finset.mem_univ y)).trans (sum_neg_deriv_le hε hg hg' h x ht)
  refine ⟨fun x y t ht => (hB x y t ht).1, fun x y t ht => (hB x y t ht).2.1, fun x y t ht => (hB x y t ht).2.2.1, fun t ht => ?_, fun x t ht => sum_neg_deriv_le hε hg hg' h x ht,
    timeCorr_symm hg hg' h, timeCorr_translate hg hg' h, fun x y t d ht hd => ?_⟩
  · have h2 := (hB 0 0 t ht).2.2.2
    have h3 : timeCorr φ P 0 0 0 = twoPoint (torusLaw n ε g lam 0 0) 0 := by
      have hm : AEStronglyMeasurable (fun u : TorusField n => u 0 * u 0) (P.map (φ 0)) := ((measurable_pi_apply 0).mul (measurable_pi_apply 0)).aestronglyMeasurable
      rw [twoPoint, ← h.data.initial_law.map_eq, integral_map h.data.initial_law.aemeasurable hm, timeCorr, Real.toNNReal_zero]
    rwa [h3]
  · refine taylor_le (c' := deriv (timeCorr φ P x y)) ht (fun s hs => (hB x y s hs).1.hasDerivAt) (fun r s hr hs => ?_) hd
    have hK : 4 / t = 2 / (t / 2) := by field_simp; norm_num
    rw [hK]
    rcases le_total s r with hrs | hrs
    · rw [abs_of_nonneg (sub_nonneg.2 hrs)]
      exact deriv_timeCorr_lipschitz hg hg' h (fun x y t ht => (hB x y t ht).1) h1 x y (half_pos ht) hs hrs
    · rw [abs_sub_comm, abs_sub_comm r s, abs_of_nonneg (sub_nonneg.2 hrs)]
      exact deriv_timeCorr_lipschitz hg hg' h (fun x y t ht => (hB x y t ht).1) h1 x y (half_pos ht) hr hrs

/-- The covariance is the same for all stationary dynamics on the torus. -/
theorem timeCorr_unique (hg : 0 < g) (hg' : g < ⊤) (h : IsTorusDynamics ε g lam n W φ P) {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W' : TorusSite n → ℝ≥0 → Ω' → ℝ} {φ' : ℝ≥0 → Ω' → TorusField n} (h' : IsTorusDynamics ε g lam n W' φ' P') : timeCorr φ' P' = timeCorr φ P := by
  funext x y t
  have hA := isSymm_torusInteraction n ε
  have h1 := (observableCorr_eq hA hg hg' torusMatrix_eq (isLangevinFrom_of_torus hg' h) (memLp_spin hg hg' y) (memLp_spin hg hg' x) t.toNNReal).2
  have h2 := (observableCorr_eq hA hg hg' torusMatrix_eq (isLangevinFrom_of_torus hg' h') (memLp_spin hg hg' y) (memLp_spin hg hg' x) t.toNNReal).2
  have h3 := h2.trans h1.symm
  simp only [observableCorr, Real.toNNReal_coe] at h3
  exact h3

end Phi44Eps.Proofs.CorrelationLimit
