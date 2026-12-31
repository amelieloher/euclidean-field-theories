module

public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.DilationJets
public import SigmaModel.Proofs.Bg.Sphere.ZonalWeighted.DilationProduct
public import Mathlib.Analysis.Calculus.Taylor

/-!
# ZonalDilationError (L3282–L3285)

We couple the dilated laws to one sample from the base law and apply Taylor's
theorem to each resulting graph path.
-/

public section

open MeasureTheory Set

namespace SigmaModel.Bg

noncomputable section

namespace ZonalWeighted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem signedTaylor_cancel (f : ℝ → E) (S : Set ℝ) (m : ℕ) (ε : ℝ)
    (t c : Fin (m + 1) → ℝ)
    (hc : ∀ j ≤ m, (∑ a, c a * t a ^ j) = if j = 0 then 1 else 0) :
    (∑ a, c a • taylorWithinEval f m S 0 (ε * t a)) = f 0 := by
  let b := fun j => taylorCoeffWithin f j S 0
  have hpoly (s : ℝ) : taylorWithinEval f m S 0 s =
      ∑ j ∈ Finset.range (m + 1), s ^ j • b j := by
    simp [taylorWithinEval, taylorWithin, map_sum,
      PolynomialModule.eval_single, b]
  calc
    _ = ∑ j ∈ Finset.range (m + 1), (∑ a, c a * t a ^ j) • (ε ^ j • b j) := by
      simp_rw [hpoly, Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro a _
      simp only [mul_pow, smul_smul]
      congr 1
      ring
    _ = _ := by
      rw [Finset.sum_eq_single 0]
      · rw [hc 0 (Nat.zero_le _)]
        simp [b, taylorCoeffWithin]
      · intro j hj hj'
        rw [hc j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), ite_eq_right hj', zero_smul]
      · simp

private theorem signedTaylor_bound (f : ℝ → E) (m : ℕ) {ε B : ℝ}
    (hε : 0 < ε) (hB : 0 ≤ B) (t c : Fin (m + 1) → ℝ)
    (ht : ∀ a, 0 < t a ∧ t a ≤ 1)
    (hc : ∀ j ≤ m, (∑ a, c a * t a ^ j) = if j = 0 then 1 else 0)
    (hf : ∀ s ∈ Icc (0 : ℝ) ε, ContDiffAt ℝ (m + 1 : ℕ) f s)
    (hder : ∀ s ∈ Icc (0 : ℝ) ε, ‖iteratedDeriv (m + 1) f s‖ ≤ B) :
    ‖(∑ a, c a • f (ε * t a)) - f 0‖ ≤ (∑ a, |c a|) * (B * ε ^ (m + 1)) := by
  let S := Icc (0 : ℝ) ε
  have hrem (a : Fin (m + 1)) :
      ‖f (ε * t a) - taylorWithinEval f m S 0 (ε * t a)‖ ≤ B * ε ^ (m + 1) := by
    have ha : ε * t a ∈ S := ⟨mul_nonneg hε.le (ht a).1.le,
      mul_le_of_le_one_right hε.le (ht a).2⟩
    have h := taylor_mean_remainder_bound (C := B) hε.le
      (fun s hs => (hf s hs).contDiffWithinAt) ha (fun s hs => by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hε) (hf s hs) hs]
        exact hder s hs)
    refine h.trans ?_
    rw [sub_zero]
    calc
      _ ≤ B * (ε * t a) ^ (m + 1) := by
        apply div_le_self (mul_nonneg hB (pow_nonneg ha.1 _))
        exact_mod_cast Nat.factorial_pos m
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1 ha.2 _) hB
  rw [← signedTaylor_cancel f S m ε t c hc, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc
    _ ≤ ∑ a, ‖c a • (f (ε * t a) - taylorWithinEval f m S 0 (ε * t a))‖ := norm_sum_le _ _
    _ ≤ ∑ a, |c a| * (B * ε ^ (m + 1)) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hrem a) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

private theorem scaled_graphPath_eq {n : ℕ} (e v : Sph n) {ε t : ℝ}
    (hε : 0 < ε) (ht : |t| ≤ 1) (hv : 0 < height e v) :
    graphPath e (ε⁻¹ • spinProj (e : Amb n) (v : Amb n)) (ε * t) =
      (dilateSpin e t v : Amb n) := by
  rw [dilateSpin_coe e ht hv, graphPath_eq_graph, smul_smul,
    show (ε * t) * ε⁻¹ = t by field_simp, resize, radicand_eq, norm_eq_of_mem_sphere, one_pow]
  simp [graph, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

end ZonalWeighted

open ZonalWeighted

private theorem zonalDilationError_aux : ZonalDilationError.Stmt := by
  intro n m hn
  obtain ⟨C, hC, hjet⟩ := configPath_jetBound (m + 1)
  refine ⟨C, hC, ?_⟩
  intro ι E _ _ _ _ _ t c ε M F q ht hc hε hε' hM hF hpatch
  let μ := zonalProductLaw q ε
  have : IsProbabilityMeasure μ := zonalProductLaw_probability q hε hε'
  have hprob (a : Fin (m + 1)) :
      MeasurePreserving (dilateConfig q (t a)) μ (zonalProductLaw q (ε * t a)) :=
    measurePreserving_dilateConfig q hε hε' (ht a).1 (ht a).2
  let f := F ∘ (ambientConfig : Config ι n → ι → Amb n)
  have hf : Continuous f := hF.continuous.comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  have hfi (a : Fin (m + 1)) : Integrable (fun v => f (dilateConfig q (t a) v)) μ := by
    have : IsProbabilityMeasure (zonalProductLaw q (ε * t a)) :=
      zonalProductLaw_probability q (mul_pos hε (ht a).1)
        ((mul_le_of_le_one_right hε.le (ht a).2).trans hε')
    exact (hprob a).integrable_comp_of_integrable
      (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hci (a : Fin (m + 1)) : Integrable (fun v => c a • f (dilateConfig q (t a) v)) μ :=
    (hfi a).smul (c a)
  have hEq (a : Fin (m + 1)) :
      zonalAverage (ε * t a) f q = ∫ v, f (dilateConfig q (t a) v) ∂μ := by
    rw [zonalAverage_eq_integral q (mul_pos hε (ht a).1)
      ((mul_le_of_le_one_right hε.le (ht a).2).trans hε')]
    rw [← integral_map (hprob a).measurable.aemeasurable hf.aestronglyMeasurable, (hprob a).map_eq]
  change ‖(∑ a, c a • zonalAverage (ε * t a) f q) - F (ambientConfig q)‖ ≤ _
  simp_rw [hEq, ← integral_smul]
  rw [← integral_finsetSum _ (fun a _ => hci a)]
  have hconst : (∫ _v, F (ambientConfig q) ∂μ) = F (ambientConfig q) := by
    exact integral_eq_const (.of_forall fun _ => rfl)
  rw [← hconst]
  rw [← integral_sub (integrable_finsetSum _ fun a _ => hci a) (integrable_const _)]
  have hbound : ∀ᵐ v ∂μ, ‖(∑ a, c a • f (dilateConfig q (t a) v)) - F (ambientConfig q)‖ ≤
      (∑ a, |c a|) * ((C * (1 + Fintype.card ι) ^ (m + 1) * M) * ε ^ (m + 1)) := by
    filter_upwards [zonalProductLaw_ae_cap q hε hε'] with v hv
    let y := fun x => ε⁻¹ • spinProj (q x : Amb n) (v x : Amb n)
    have hy (x : ι) : ‖y x‖ ≤ 1 ∧ height (q x) (y x) = 0 := by
      refine ⟨?_, by simp [y, height_smul]⟩
      have hd := (hv x).2.le
      rw [show y x = ε⁻¹ • spinProj (q x : Amb n) (v x : Amb n) from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hε.le), ← div_eq_inv_mul, div_le_iff₀ hε, one_mul]
      exact hd
    let g := F ∘ configPath q y
    have hg (s : ℝ) (hs : s ∈ Icc 0 ε) : ContDiffAt ℝ (m + 1 : ℕ) g s := by
      apply hF.contDiffAt.of_le (by simp) |>.comp s
      apply contDiffAt_pi.mpr
      intro x
      exact graphPath_contDiffAt (q x) (hy x).1 (by rw [abs_of_nonneg hs.1]; linarith [hs.2]) _
    have hpath (a : Fin (m + 1)) : f (dilateConfig q (t a) v) = g (ε * t a) := by
      apply congrArg F
      funext x
      symm
      exact scaled_graphPath_eq (q x) (v x) hε (by rw [abs_of_pos (ht a).1]; exact (ht a).2)
        (hv x).1
    simp_rw [hpath, ← show g 0 = F (ambientConfig q) by simp [g]]
    exact signedTaylor_bound g m hε (by positivity) t c ht hc hg
      (hjet q y F ε M hε' hM hy hF hpatch)
  have hi := norm_integral_le_of_norm_le_const hbound
  have hμ : μ.real univ = 1 := by simp [measureReal_def]
  rw [hμ, mul_one] at hi
  exact hi.trans_eq (by ring)

theorem ZonalDilationError.proof : ZonalDilationError.Stmt := zonalDilationError_aux

end

end SigmaModel.Bg
