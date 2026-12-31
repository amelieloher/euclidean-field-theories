module

public import SigmaModel.Proofs.Stiff.GaussianFreeEnergy.Poly
public import SigmaModel.Defs.Euclid.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SigmaModel.Proofs.Euclid.Cumulants.ProductBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Moments of polynomials, for `GaussianFreeEnergy` (P2:L2714–2735)

All moments of polynomials in coordinates with all moments, and bounds which see only the
coefficient sums and the degrees.
-/

public section

open Finset MvPolynomial MeasureTheory SigmaModel.Stiff
open scoped ENNReal NNReal

namespace SigmaModel.GaussianFreeEnergy

section Lp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem euclidLp_nonneg' (s : ℝ≥0) (f : Ω → ℝ) : 0 ≤ euclidLp μ s f :=
  ENNReal.toReal_nonneg

theorem euclidLp_add_le' {s : ℝ≥0} (hs : 1 ≤ s) {f g : Ω → ℝ} (hf : MemLp f s μ)
    (hg : MemLp g s μ) :
    euclidLp μ s (fun x => f x + g x) ≤ euclidLp μ s f + euclidLp μ s g := by
  rw [euclidLp, euclidLp, euclidLp, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) ?_
  exact eLpNorm_add_le (by exact_mod_cast hs)

theorem euclidLp_const_mul' (s : ℝ≥0) (c : ℝ) (f : Ω → ℝ) :
    euclidLp μ s (fun x => c * f x) = |c| * euclidLp μ s f := by
  have h : (fun x => c * f x) = c • f := rfl
  rw [euclidLp, euclidLp, h, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm,
    Real.norm_eq_abs]

theorem euclidLp_sum_le' {β : Type*} {s : ℝ≥0} (hs : 1 ≤ s) (t : Finset β) (f : β → Ω → ℝ)
    (hf : ∀ i ∈ t, MemLp (f i) s μ) :
    euclidLp μ s (fun x => ∑ i ∈ t, f i x) ≤ ∑ i ∈ t, euclidLp μ s (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [euclidLp]
  | insert i t hi ih =>
    simp only [sum_insert hi]
    have ht : ∀ j ∈ t, MemLp (f j) s μ := fun j hj => hf j (mem_insert_of_mem hj)
    refine (euclidLp_add_le' hs (hf i (mem_insert_self _ _)) (memLp_finsetSum t ht)).trans ?_
    exact add_le_add le_rfl (ih ht)

theorem euclidLp_mono' [IsProbabilityMeasure μ] {s s' : ℝ≥0} (h : s ≤ s') {f : Ω → ℝ}
    (hf : MemLp f s' μ) : euclidLp μ s f ≤ euclidLp μ s' f :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast h))

theorem abs_integral_le_euclidLp [IsProbabilityMeasure μ] {s : ℝ≥0} (hs : 1 ≤ s) {f : Ω → ℝ}
    (hf : MemLp f s μ) : |∫ x, f x ∂μ| ≤ euclidLp μ s f := by
  have h1 : (1 : ℝ≥0∞) ≤ s := by exact_mod_cast hs
  have hf1 : MemLp f 1 μ := hf.mono_exponent h1
  refine le_trans ?_ (euclidLp_mono' hs hf)
  rw [euclidLp, ENNReal.coe_one, eLpNorm_one_eq_lintegral_enorm,
    ← integral_norm_eq_lintegral_enorm hf1.aestronglyMeasurable]
  · simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) f
  · exact hf1.aestronglyMeasurable

theorem abs_integral_mul_le [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ ∧
      |∫ x, f x * g x ∂μ| ≤ euclidLp μ 2 f * euclidLp μ 2 g := by
  have h := EuclidCumulants.integral_product_bound (μ := μ) (univ : Finset (Fin 2)) ![f, g] 2
    (by simp) (by
      intro i _
      fin_cases i
      · simpa using hf
      · simpa using hg)
  simpa [Fin.prod_univ_two] using h

end Lp

section Poly

variable {E : Type} [Fintype E] {μ : Measure (E → ℝ)}

omit [Fintype E] in
theorem memLp_eval [IsFiniteMeasure μ] (h : ∀ c (s : ℝ≥0), MemLp (fun y => y c) s μ)
    (P : MvPolynomial E ℝ) (s : ℝ≥0) : MemLp (fun y => eval y P) s μ := by
  induction P using MvPolynomial.induction_on generalizing s with
  | C a => simpa using memLp_const a
  | add p q hp hq =>
    simp only [map_add]
    exact (hp s).add (hq s)
  | mul_X p k hp =>
    simp only [map_mul, eval_X]
    have : ENNReal.HolderTriple ((2 * s : ℝ≥0) : ℝ≥0∞) ((2 * s : ℝ≥0) : ℝ≥0∞) (s : ℝ≥0∞) := by
      refine ⟨?_⟩
      rw [ENNReal.coe_mul, ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top)
        (Or.inl (by simp)), ← add_mul]
      rw [show ((2 : ℝ≥0) : ℝ≥0∞) = 2 by norm_num, ENNReal.inv_two_add_inv_two, one_mul]
    exact MemLp.fun_mul (r := (s : ℝ≥0∞)) (hp (2 * s)) (h k (2 * s))

omit [Fintype E] in
theorem integrable_eval [IsFiniteMeasure μ] (h : ∀ c (s : ℝ≥0), MemLp (fun y => y c) s μ)
    (P : MvPolynomial E ℝ) : Integrable (fun y => eval y P) μ :=
  memLp_one_iff_integrable.mp (by simpa using memLp_eval h P 1)

theorem eval_monomial_prod (a : E →₀ ℕ) (y : E → ℝ) :
    eval y (monomial a 1) = ∏ j : (c : E) × Fin (a c), y j.1 := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sigma]
  simp

theorem euclidLp_monomial_le [IsProbabilityMeasure μ] {p s : ℝ≥0} {L : ℝ} (hL : 1 ≤ L)
    (hy : ∀ c, MemLp (fun y => y c) p μ) (hb : ∀ c, euclidLp μ p (fun y => y c) ≤ L)
    (a : E →₀ ℕ) (k : ℕ) (hk : ∑ c, a c ≤ k) (hks : (k : ℝ≥0) * s ≤ p) :
    euclidLp μ s (fun y => eval y (monomial a 1)) ≤ L ^ k := by
  classical
  let f : (c : E) × Fin (a c) → (E → ℝ) → ℝ := fun j y => y j.1
  have hcard : (univ : Finset ((c : E) × Fin (a c))).card = ∑ c, a c := by
    rw [card_univ, Fintype.card_sigma]
    simp
  have h := EuclidCumulants.product_eLpNorm (μ := μ) univ f p (fun j _ => hy j.1)
  have he : (s : ℝ≥0∞) ≤
      ((univ : Finset ((c : E) × Fin (a c))).card • (p : ℝ≥0∞)⁻¹)⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le, nsmul_eq_mul, hcard, ← mul_assoc]
    have h1 : (s : ℝ≥0∞) * ((∑ c, a c : ℕ) : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by
      have h2 : s * ((∑ c, a c : ℕ) : ℝ≥0) ≤ p := by
        refine le_trans ?_ hks
        rw [mul_comm]
        gcongr
      exact_mod_cast h2
    calc (s : ℝ≥0∞) * ((∑ c, a c : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹
        ≤ (p : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by gcongr
      _ ≤ 1 := ENNReal.mul_inv_le_one _
  have hfun : (fun y => eval y (monomial a 1)) = fun y => ∏ j, f j y := by
    funext y
    exact eval_monomial_prod a y
  have h2 := (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := fun y => ∏ j, f j y) he).trans h
  have htop : ∏ j : (c : E) × Fin (a c), eLpNorm (f j) (p : ℝ≥0∞) μ ≠ ⊤ :=
    ENNReal.prod_ne_top fun j _ => (hy j.1).eLpNorm_ne_top
  rw [hfun, euclidLp]
  refine (ENNReal.toReal_mono htop h2).trans ?_
  rw [ENNReal.toReal_prod]
  have h3 : ∀ j : (c : E) × Fin (a c), (eLpNorm (f j) (p : ℝ≥0∞) μ).toReal ≤ L :=
    fun j => hb j.1
  refine (prod_le_prod₀ (g := fun _ => L) (fun _ _ => ENNReal.toReal_nonneg)
    (fun j _ => h3 j)).trans ?_
  rw [prod_const, hcard]
  exact pow_le_pow_right₀ hL hk

theorem euclidLp_eval_le [IsProbabilityMeasure μ] {p s : ℝ≥0} {L : ℝ} (hL : 1 ≤ L)
    (hall : ∀ c (s : ℝ≥0), MemLp (fun y => y c) s μ)
    (hb : ∀ c, euclidLp μ p (fun y => y c) ≤ L) (F : MvPolynomial E ℝ) (k : ℕ)
    (hk : F.totalDegree ≤ k) (hs : 1 ≤ s) (hks : (k : ℝ≥0) * s ≤ p) {K : ℝ}
    (hK : coefficientSum F ≤ K) :
    euclidLp μ s (fun y => eval y F) ≤ K * L ^ k := by
  classical
  have hfun : (fun y => eval y F) =
      fun y => ∑ a ∈ F.support, F.coeff a * eval y (monomial a 1) := by
    funext y
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [eval_monomial, eval_monomial, one_mul]
  have hL0 : 0 ≤ L ^ k := pow_nonneg (zero_le_one.trans hL) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK hL0)
  rw [hfun, coefficientSum, sum_mul]
  refine (euclidLp_sum_le' hs _ _ fun a _ =>
    (memLp_eval hall (monomial a 1) s).const_mul _).trans (sum_le_sum fun a ha => ?_)
  rw [euclidLp_const_mul']
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine euclidLp_monomial_le hL (fun c => hall c p) hb a k ?_ hks
  have h := (le_totalDegree ha).trans hk
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h

end Poly

end SigmaModel.GaussianFreeEnergy
