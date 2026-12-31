module

public import Phi44Eps.Statements.Foundations.FndA.Calculus
import Phi44Eps.Proofs.Foundations.Calculus.Cube
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.Marginal

/-!
# The maximum on a unit cube by integrals of derivatives

Paper `paper/phi44eps.tex`, lines 3064 and 4015. On an interval of length one `|g(x)| ≤ ∫ (|g| + |g'|)`. Applied to `D^j f` on a line parallel to an axis this gives
`‖D^jf(x)‖ ≤ ∫ (‖D^jf‖ + ‖D^{j+1}f‖)`. Three steps, one for every variable, give the coefficients `1, 3, 3, 1` of `‖f‖, ‖Df‖, ‖D²f‖, ‖D³f‖`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs

open FndCalculus

/-- One variable: a function of class `C¹` on an interval of length one. -/
private theorem norm_le_interval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g g' : ℝ → F} {b : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hb : Continuous b) (hgb : ∀ t, ‖g' t‖ ≤ b t) {a x : ℝ} (hx : x ∈ Icc a (a + 1)) :
    ‖g x‖ ≤ ∫ t in a..(a + 1), (‖g t‖ + b t) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have hb0 : ∀ t, 0 ≤ b t := fun t => (norm_nonneg _).trans (hgb t)
  have hle : a ≤ a + 1 := by linarith
  have key : ∀ t ∈ Icc a (a + 1), ‖g x‖ ≤ ‖g t‖ + ∫ s in a..(a + 1), b s := by
    intro t ht
    have hsub : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ a + 1 → ‖g v - g u‖ ≤ ∫ s in a..(a + 1), b s := fun u v hu huv hv =>
      (norm_sub_le_integral_of_norm_deriv_le_of_le huv hgc.continuousOn (fun s _ => (hg s).differentiableAt.differentiableWithinAt)
        (Filter.Eventually.of_forall fun s _ => (hg s).deriv ▸ hgb s) (hb.intervalIntegrable _ _)).trans
        (intervalIntegral.integral_mono_interval hu huv hv (Filter.Eventually.of_forall hb0) (hb.intervalIntegrable _ _))
    have h1 : ‖g x - g t‖ ≤ ∫ s in a..(a + 1), b s := by
      rcases le_total t x with h | h
      · exact hsub t x ht.1 h hx.2
      · rw [norm_sub_rev]
        exact hsub x t hx.1 h ht.2
    have h3 := norm_sub_norm_le (g x) (g t)
    linarith
  have h1 := intervalIntegral.integral_mono_on hle (μ := volume) (f := fun _ => ‖g x‖) (g := fun t => ‖g t‖ + ∫ s in a..(a + 1), b s)
    (by simp) ((by fun_prop : Continuous _).intervalIntegrable _ _) key
  rw [intervalIntegral.integral_add (hgc.norm.intervalIntegrable _ _) (by simp)] at h1
  rw [intervalIntegral.integral_add (hgc.norm.intervalIntegrable _ _) (hb.intervalIntegrable _ _)]
  simpa using h1

/-- The norm of the derivative of order `j`, in coordinates. -/
private noncomputable def derivNorm (f : Space → ℝ) (j : ℕ) (x : Fin 3 → ℝ) : ℝ≥0∞ := ENNReal.ofReal ‖iteratedFDeriv ℝ j f (WithLp.toLp 2 x)‖

private theorem measurable_derivNorm {f : Space → ℝ} (hf : ContDiff ℝ 3 f) {j : ℕ} (hj : j ≤ 3) : Measurable (derivNorm f j) := by
  have h := hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast hj)
  exact (ENNReal.continuous_ofReal.comp (h.norm.comp (PiLp.continuous_toLp 2 _))).measurable

/-- One step: the variable number `i`. -/
private theorem derivNorm_le_line {f : Space → ℝ} (hf : ContDiff ℝ 3 f) {j : ℕ} (hj : j < 3) (z : Space) (i : Fin 3) {x : Fin 3 → ℝ}
    (hx : x i ∈ Icc (z i - 1 / 2) (z i + 1 / 2)) :
    derivNorm f j x ≤ ∫⁻ t, (derivNorm f j (Function.update x i t) + derivNorm f (j + 1) (Function.update x i t)) ∂sideMeasure z 1 i := by
  let c : ℝ → Space := fun t => WithLp.toLp 2 (Function.update x i t)
  have hc : ∀ t, HasDerivAt c (EuclideanSpace.single i 1) t := by
    intro t
    have e : c = fun t => WithLp.toLp 2 x + (t - x i) • EuclideanSpace.single i (1 : ℝ) := by
      funext t
      ext k
      by_cases hk : k = i
      · subst hk
        simp [c]
      · simp [c, hk]
    rw [e]
    exact ((((hasDerivAt_id t).sub_const (x i)).smul_const _).const_add _).congr_deriv (one_smul _ _)
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun t => (hc t).continuousAt
  have c0 := (hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast hj.le)).norm.comp hcc
  have c1 := (hf.continuous_iteratedFDeriv (m := j + 1) (by exact_mod_cast hj)).norm.comp hcc
  have hd := hf.differentiable_iteratedFDeriv (m := j) (by exact_mod_cast hj)
  have h1 := norm_le_interval (g := fun t => iteratedFDeriv ℝ j f (c t)) (fun t => (hd (c t)).hasFDerivAt.comp_hasDerivAt t (hc t)) c1
    (fun t => by
      refine ((fderiv ℝ (iteratedFDeriv ℝ j f) (c t)).le_opNorm _).trans ?_
      rw [norm_fderiv_iteratedFDeriv, PiLp.norm_single, norm_one, mul_one]
      rfl) (a := z i - 1 / 2) (x := x i) ⟨hx.1, by linarith [hx.2]⟩
  have e1 : z i - 1 / 2 + 1 = z i + 1 / 2 := by ring
  have hcx : c (x i) = WithLp.toLp 2 x := by simp [c]
  rw [e1, hcx, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc] at h1
  refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
  have hi : IntegrableOn (fun t => ‖iteratedFDeriv ℝ j f (c t)‖ + ((fun x => ‖iteratedFDeriv ℝ (j + 1) f x‖) ∘ c) t)
      (Icc (z i - 1 / 2) (z i + 1 / 2)) := (c0.add c1).continuousOn.integrableOn_compact isCompact_Icc
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun t => add_nonneg (norm_nonneg _) (norm_nonneg _)), sideMeasure]
  exact lintegral_congr fun t => ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)

/-- One more variable. -/
private theorem derivNorm_le_insert {f : Space → ℝ} (hf : ContDiff ℝ 3 f) (z : Space) {s : Finset (Fin 3)} {i : Fin 3} (hi : i ∉ s) {j : ℕ}
    (hj : j < 3) {V W : (Fin 3 → ℝ) → ℝ≥0∞} (hV : Measurable V) (hW : Measurable W)
    (h0 : ∀ x : Fin 3 → ℝ, (∀ k, x k ∈ Icc (z k - 1 / 2) (z k + 1 / 2)) → derivNorm f j x ≤ lmarginal (sideMeasure z 1) s V x)
    (h1 : ∀ x : Fin 3 → ℝ, (∀ k, x k ∈ Icc (z k - 1 / 2) (z k + 1 / 2)) → derivNorm f (j + 1) x ≤ lmarginal (sideMeasure z 1) s W x)
    (x : Fin 3 → ℝ) (hx : ∀ k, x k ∈ Icc (z k - 1 / 2) (z k + 1 / 2)) :
    derivNorm f j x ≤ lmarginal (sideMeasure z 1) (insert i s) (V + W) x := by
  rw [lmarginal_insert _ (hV.add hW) hi]
  refine (derivNorm_le_line hf hj z i (hx i)).trans ?_
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hu : ∀ k, Function.update x i t k ∈ Icc (z k - 1 / 2) (z k + 1 / 2) := by
    intro k
    by_cases hk : k = i
    · subst hk
      simpa using ht
    · simpa [hk] using hx k
  refine (add_le_add (h0 _ hu) (h1 _ hu)).trans_eq ?_
  exact (lintegral_add_left (hV.comp measurable_updateFinset) _).symm

/-- The maximum on a unit cube by integrals of derivatives (lines 3064, 4015). -/
theorem supByDerivatives : SupByDerivatives.Stmt := by
  intro f z hf x hx
  have m := fun (j : ℕ) (hj : j ≤ 3) => measurable_derivNorm hf hj
  have hx' : ∀ k, x k ∈ Icc (z k - 1 / 2) (z k + 1 / 2) := fun k => by
    have := abs_le.1 (hx k)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have s0 : ∀ j, ∀ x : Fin 3 → ℝ, (∀ k, x k ∈ Icc (z k - 1 / 2) (z k + 1 / 2)) → derivNorm f j x ≤ lmarginal (sideMeasure z 1) ∅ (derivNorm f j) x :=
    fun j x _ => by rw [lmarginal_empty]
  have s1 := fun (j : ℕ) (hj : j < 3) => derivNorm_le_insert hf z (Finset.notMem_empty (2 : Fin 3)) hj (m j hj.le) (m (j + 1) hj) (s0 j) (s0 (j + 1))
  have m1 := fun (j : ℕ) (hj : j < 3) => (m j hj.le).add (m (j + 1) hj)
  have s2 := fun (j : ℕ) (hj : j < 2) => derivNorm_le_insert hf z (i := 1) (by decide) (hj.trans (by norm_num)) (m1 j (by omega)) (m1 (j + 1) (by omega))
    (s1 j (by omega)) (s1 (j + 1) (by omega))
  have m2 := fun (j : ℕ) (hj : j < 2) => (m1 j (by omega)).add (m1 (j + 1) (by omega))
  have s3 := derivNorm_le_insert hf z (i := 0) (by decide) (by norm_num) (m2 0 (by norm_num)) (m2 1 (by norm_num)) (s2 0 (by norm_num)) (s2 1 (by norm_num))
    (WithLp.ofLp x) hx'
  have hu : (insert 0 (insert 1 (insert 2 ∅)) : Finset (Fin 3)) = Finset.univ := by decide
  rw [hu, lmarginal_univ] at s3
  let N : ℕ → Space → ℝ := fun j y => ‖iteratedFDeriv ℝ j f y‖
  have cN : ∀ j ∈ Finset.range 4, Continuous (N j) := fun j hj =>
    (hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).norm
  have iN : ∀ j ∈ Finset.range 4, IntegrableOn (N j) (spaceCube z 1) := fun j hj =>
    (cN j hj).continuousOn.integrableOn_compact (isCompact_spaceCube z 1)
  have hN : ∀ j y, 0 ≤ N j y := fun j y => norm_nonneg _
  have key : ENNReal.ofReal |f x| ≤ ENNReal.ofReal (∫ y in spaceCube z 1, 3 * ∑ j ∈ Finset.range 4, N j y) := by
    rw [ofReal_integral_eq_lintegral_ofReal ((integrable_finsetSum _ iN).const_mul 3)
      (Filter.Eventually.of_forall fun y => mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => hN j y)),
      ← (measurePreserving_cube z 1).lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
    have e : ENNReal.ofReal |f x| = derivNorm f 0 (WithLp.ofLp x) := by
      simp [derivNorm]
    rw [e]
    refine s3.trans (lintegral_mono fun y => ?_)
    simp only [Pi.add_apply, derivNorm]
    rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add]
    · refine ENNReal.ofReal_le_ofReal ?_
      let w := WithLp.toLp 2 y
      change N 0 w + N 1 w + (N 1 w + N 2 w) + (N 1 w + N 2 w + (N 2 w + N 3 w)) ≤ 3 * ∑ j ∈ Finset.range 4, N j w
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      linarith only [hN 0 w, hN 3 w]
    all_goals positivity
  have hnn : 0 ≤ ∫ y in spaceCube z 1, 3 * ∑ j ∈ Finset.range 4, N j y :=
    integral_nonneg fun y => mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => hN j y)
  refine ((ENNReal.ofReal_le_ofReal_iff hnn).1 key).trans_eq ?_
  rw [integral_const_mul, integral_finsetSum _ iN]

end Phi44Eps.Proofs
