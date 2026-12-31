module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Differentiation up to the boundary for Laplace integrals with integrable moments. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace KPZ.Covariance

private def extendedExp (a s : ℝ) : ℝ :=
  if 0 ≤ s then Real.exp (-a * s) else 1 - a * s

private theorem extendedExp_deriv (a s : ℝ) :
    HasDerivAt (extendedExp a) (-a * Real.exp (-a * max s 0)) s := by
  have he (t : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (-a * u))
      (-a * Real.exp (-a * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-a)).exp
  have hl (t : ℝ) : HasDerivAt (fun u : ℝ => 1 - a * u) (-a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).const_sub 1
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [max_eq_right hs.le, mul_zero, Real.exp_zero, mul_one]
    apply (hl s).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hs] with t ht
    exact ite_eq_right ht.not_ge
  · simp only [max_self, mul_zero, Real.exp_zero, mul_one]
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    apply HasDerivWithinAt.union
    · refine (hl 0).hasDerivWithinAt.congr ?_ (by simp [extendedExp])
      intro t ht
      rcases lt_or_eq_of_le ht with ht | rfl
      · exact ite_eq_right ht.not_ge
      · simp [extendedExp]
    · refine (by simpa using (he 0).hasDerivWithinAt (s := Ici 0) :
        HasDerivWithinAt (fun u : ℝ => Real.exp (-a * u)) (-a) (Ici 0) 0).congr
        (fun t ht => ite_eq_left ht) (by simp [extendedExp])
  · rw [max_eq_left hs.le]
    apply (he s).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hs] with t ht
    exact ite_eq_left ht.le

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

@[expose] public def laplaceMoment (μ : Measure α) (w a : α → ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  ∫ x, w x * (-a x) ^ j * Real.exp (-a x * s) ∂μ

public theorem laplaceMoment_integrable {w a : α → ℝ} (ha : Measurable a)
    (han : ∀ x, 0 ≤ a x) {j : ℕ} (hj : Integrable (fun x => w x * (-a x) ^ j) μ)
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x => w x * (-a x) ^ j * Real.exp (-a x * s)) μ := by
  have hm : Measurable (fun x => Real.exp (-a x * s)) :=
    Real.continuous_exp.measurable.comp (ha.neg.mul_const s)
  have hmeas : AEStronglyMeasurable
      (fun x => w x * (-a x) ^ j * Real.exp (-a x * s)) μ :=
    hj.aestronglyMeasurable.mul hm.aestronglyMeasurable
  refine hj.norm.mono' hmeas ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (han x)) hs))

public theorem laplaceMoment_hasDerivWithinAt {w a : α → ℝ} (ha : Measurable a)
    (han : ∀ x, 0 ≤ a x) {j : ℕ}
    (hj : Integrable (fun x => w x * (-a x) ^ j) μ)
    (hj' : Integrable (fun x => w x * (-a x) ^ (j + 1)) μ)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (laplaceMoment μ w a j) (laplaceMoment μ w a (j + 1) s) (Ici 0) s := by
  let W (x : α) := w x * (-a x) ^ j
  let F (t : ℝ) (x : α) := W x * extendedExp (a x) t
  let F' (t : ℝ) (x : α) := W x * (-a x * Real.exp (-a x * max t 0))
  have hF (t : ℝ) (ht : 0 ≤ t) (x : α) :
      F t x = w x * (-a x) ^ j * Real.exp (-a x * t) := by simp [F, W, extendedExp, ht]
  have hF' (t : ℝ) (x : α) :
      F' t x = w x * (-a x) ^ (j + 1) * Real.exp (-a x * max t 0) := by
    simp only [F', W, pow_succ, mul_assoc]
  have hmeas (t : ℝ) : AEStronglyMeasurable (F t) μ := by
    apply hj.aestronglyMeasurable.mul
    by_cases ht : 0 ≤ t
    · have h : Measurable (fun x => Real.exp (-a x * t)) :=
        Real.continuous_exp.measurable.comp (ha.neg.mul_const t)
      simpa only [extendedExp, ite_eq_left ht] using h.aestronglyMeasurable (μ := μ)
    · have h : Measurable (fun x => 1 - a x * t) := measurable_const.sub (ha.mul_const t)
      simpa only [extendedExp, ite_eq_right ht] using h.aestronglyMeasurable (μ := μ)
  have h' (t : ℝ) (x : α) : HasDerivAt (F · x) (F' t x) t :=
    (extendedExp_deriv (a x) t).const_mul (W x)
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (bound := fun x => ‖w x * (-a x) ^ (j + 1)‖)
    (s := univ) (x₀ := s) univ_mem (Filter.Eventually.of_forall hmeas)
    (by rw [funext (hF s hs)]; exact laplaceMoment_integrable ha han hj hs)
    (by rw [funext (hF' s)]; exact (laplaceMoment_integrable ha han hj' (le_max_right s 0)).1)
    (Filter.Eventually.of_forall fun x t _ => by
      rw [hF', norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (han x)) (le_max_right t 0))))
    hj'.norm (Filter.Eventually.of_forall fun x t _ => h' t x)
  have hf' : (∫ x, F' s x ∂μ) = laplaceMoment μ w a (j + 1) s := by
    simp only [hF', max_eq_left hs, laplaceMoment]
  rw [← hf']
  exact he.2.hasDerivWithinAt.congr
    (fun t ht => integral_congr_ae (Filter.Eventually.of_forall fun x => (hF t ht x).symm))
    (integral_congr_ae (Filter.Eventually.of_forall fun x => (hF s hs x).symm))

public theorem laplaceMoment_contDiffOn {w a : α → ℝ} (ha : Measurable a)
    (han : ∀ x, 0 ≤ a x) (hm : ∀ j : ℕ, Integrable (fun x => w x * (-a x) ^ j) μ)
    (n j : ℕ) :
    ContDiffOn ℝ (n : ℕ∞ω) (laplaceMoment μ w a j) (Ici 0) := by
  have hd (i : ℕ) (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :=
    laplaceMoment_hasDerivWithinAt ha han (hm i) (hm (i + 1)) hs
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici _
  induction n generalizing j with
  | zero =>
    exact contDiffOn_zero.mpr fun s hs => (hd j s hs).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hu]
    refine ⟨fun s hs => (hd j s hs).differentiableWithinAt, by simp, ?_⟩
    exact (ih (j + 1)).congr (fun s hs => (hd j s hs).derivWithin (hu s hs))

public theorem laplaceMoment_iteratedDerivWithin {w a : α → ℝ} (ha : Measurable a)
    (han : ∀ x, 0 ≤ a x) (hm : ∀ j : ℕ, Integrable (fun x => w x * (-a x) ^ j) μ)
    (n j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    iteratedDerivWithin n (laplaceMoment μ w a j) (Ici 0) s =
      laplaceMoment μ w a (j + n) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDerivWithin_succ]
    have h := laplaceMoment_hasDerivWithinAt ha han (hm (j + n)) (hm (j + n + 1)) hs
    exact (h.congr (fun _ ht => ih ht) (ih hs)).derivWithin (uniqueDiffOn_Ici _ _ hs)

end KPZ.Covariance
