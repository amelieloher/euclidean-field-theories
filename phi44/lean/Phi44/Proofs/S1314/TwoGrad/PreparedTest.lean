module

public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Defs.S8b.Flow
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Phi44.Proofs.S1314.TwoGrad.ClippedTest
import Phi44.Proofs.S1314.TwoGrad.RealApproximation
import Phi44.Proofs.S1314.TwoGrad.ComplexClip
import Phi44.Proofs.S1314.TwoGrad.RareEventClip
import Phi44.Proofs.S1314.TwoGrad.RareEvent
import Phi44.Proofs.S1314.TwoGrad.TransferNorms
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm
import Phi44.Proofs.S12.OneForm.L2Calculus

/-!
# The clipped field in Step 2

Choose all smooth approximants at the same accuracy and then
clip each real component at the same threshold. Its rare
event is contained in the tail of the smooth approximant.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff

namespace Phi44.Proofs.TwoGrad

private theorem component_sq_of_approx {X : Type*} {μ : Measure (X → ℝ)}
    {q v : (X → ℝ) → ℂ} (hq : MemLp q 2 μ) (hv : MemLp v 2 μ) {δ : ℝ} (_hδ : 0 ≤ δ)
    (he : Real.sqrt (sqNorm μ (q - v)).toReal ≤ δ) :
    (sqNorm μ q).toReal ≤ 2 * (sqNorm μ v).toReal + 2 * δ ^ 2 := by
  rw [scalar_sqNorm_eq (hq.sub hv), MemLp.toLp_sub hq hv, Real.sqrt_sq (norm_nonneg _)] at he
  rw [scalar_sqNorm_eq hq, scalar_sqNorm_eq hv]
  have hN : ‖hq.toLp q‖ ≤ ‖hq.toLp q - hv.toLp v‖ + ‖hv.toLp v‖ := by
    simpa only [sub_add_cancel] using norm_add_le (hq.toLp q - hv.toLp v) (hv.toLp v)
  have hh := pow_le_pow_left₀ (norm_nonneg _) (hN.trans (add_le_add he le_rfl)) 2
  nlinarith only [hh, sq_nonneg (δ - ‖hv.toLp v‖)]

/-- Smooth clipping in Step 2 with explicit value, derivative,
tail and approximation bounds. The approximation tolerance can
be chosen after the size of the finite torus. -/
public theorem prepare_clipped_test :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    {H : (X → ℝ) → ℝ} (_hH : Continuous H) (_hD : HasGibbsDensity H)
    (v : (X → ℝ) → Y → ℂ) (U : (X → ℝ) → Y → X → ℂ)
    (_hv : ∀ i, IsWeakGrad (gibbsLaw H) (fun φ => v φ i) (fun φ x => U φ i x))
    (_hr : ∀ i, ∀ᵐ φ ∂gibbsLaw H, (v φ i).im = 0)
    (_hR : ∀ i x, ∀ᵐ φ ∂gibbsLaw H, (U φ i x).im = 0),
    ∀ {a δ : ℝ}, 0 < a → 0 < δ →
    let μ := gibbsLaw H
    ∃ (q w : (X → ℝ) → Y → ℂ) (E : Y → Set (X → ℝ)),
      (∀ i, MeasurableSet (E i)) ∧ (∀ i, MemLp (fun φ => q φ i) 2 μ) ∧
      (∀ i, ContDiff ℝ ∞ (fun φ => w φ i)) ∧
      (∀ i, IsWeakGrad μ (fun φ => w φ i) (classicalGrad fun φ => w φ i)) ∧
      (∀ φ i, (w φ i).im = 0 ∧ ‖w φ i‖ ≤ 2 * a) ∧
      (∀ i φ, φ ∉ E i → q φ i = w φ i) ∧ (∀ i φ, ‖q φ i - w φ i‖ ≤ ‖q φ i‖) ∧
      (∀ i, μ (E i) ≤ ENNReal.ofReal ((2 * (sqNorm μ (fun φ => v φ i)).toReal + 2 * δ ^ 2) / a ^ 2)) ∧
      (sqNormField μ (q - v)).toReal ≤ (Fintype.card Y : ℝ) * δ ^ 2 ∧
      (sqNormField μ q).toReal ≤ 2 * (sqNormField μ v).toReal + 2 * (Fintype.card Y : ℝ) * δ ^ 2 ∧
      (sqNormField μ w).toReal ≤ (sqNormField μ q).toReal ∧
      (∑ i, (sqNormField μ (classicalGrad (fun φ => w φ i))).toReal) ≤
        C ^ 2 * (2 * ∑ i, (sqNormField μ (fun φ x => U φ i x)).toReal +
          2 * (Fintype.card Y : ℝ) * (Fintype.card X : ℝ) * δ ^ 2) := by
  obtain ⟨C, hC, hclip⟩ := exists_smooth_complex_clip
  refine ⟨C, hC, ?_⟩
  intro X Y _ _ _ H hH hD v U hv hr hR a δ ha hδ μ
  obtain ⟨P, hP, hP₀, hP₁, hP₂, hP₃, hPr, hPD⟩ := hclip a ha
  have hh (i : Y) := approx_smooth_real_test hH hD (hv i) (hr i) (hR i) hδ
  choose q hqD hqr hq hQ hqV hQV using hh
  let w (φ : X → ℝ) (i : Y) := P (q i φ)
  let Q (φ : X → ℝ) (i : Y) := q i φ
  let E (i : Y) := {φ | a < ‖q i φ‖}
  have hw (i : Y) := clip_smooth_test hC ha hP hP₀ hP₁ hP₂ hP₃ hPD (q i) (hqD i) (hq i) (hQ i)
  have hWL (i : Y) : MemLp (fun φ => w φ i) 2 μ := (hw i).2.1.1
  have hWV (i : Y) : (sqNorm μ (fun φ => w φ i)).toReal ≤ (sqNorm μ (q i)).toReal := (hw i).2.2.2.2.2.1
  have hN (i : Y) : (sqNorm μ (q i)).toReal ≤ 2 * (sqNorm μ (fun φ => v φ i)).toReal + 2 * δ ^ 2 :=
    component_sq_of_approx (hq i) (hv i).1 hδ.le (hqV i).le
  refine ⟨Q, w, E, fun i => (hw i).1, hq, fun i => hP.comp (hqD i), fun i => (hw i).2.1,
    fun φ i => ⟨hPr _ (hqr i φ), hP₃ _⟩, fun i φ hφ => (hw i).2.2.2.1 φ hφ,
    fun i φ => hP₂ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hn := scalar_sqNorm_ne_top (hq i)
    have hqFin : sqNorm μ (q i) ≤ ENNReal.ofReal (2 * (sqNorm μ (fun φ => v φ i)).toReal + 2 * δ ^ 2) := by
      rw [← ENNReal.ofReal_toReal hn]
      exact ENNReal.ofReal_le_ofReal (hN i)
    refine (measure_clip_event_le (hq i) ha).trans ?_
    have hdiv := ENNReal.div_le_div_right hqFin (ENNReal.ofReal (a ^ 2))
    rw [← ENNReal.ofReal_div_of_pos (pow_pos ha _)] at hdiv
    exact hdiv
  · exact smooth_vector_error_sum _ (fun i => (hq i).sub (hv i).1) (fun i => (hqV i).le)
  · rw [field_norm_sum hq, field_norm_sum (fun i => (hv i).1)]
    calc
      _ ≤ ∑ i : Y, (2 * (sqNorm μ (fun φ => v φ i)).toReal + 2 * δ ^ 2) :=
        Finset.sum_le_sum fun i _ => hN i
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · rw [field_norm_sum hWL, field_norm_sum hq]
    exact Finset.sum_le_sum fun i _ => hWV i
  · have hGrad (i : Y) :
        (sqNormField μ (classicalGrad (q i))).toReal ≤
          2 * (sqNormField μ (fun φ x => U φ i x)).toReal + 2 * (Fintype.card X : ℝ) * δ ^ 2 := by
      change (sqNormField (gibbsLaw H) (fun φ x => partialAt (q i) x φ)).toReal ≤
        2 * (sqNormField (gibbsLaw H) (fun φ x => U φ i x)).toReal + _
      rw [field_norm_sum (hQ i), field_norm_sum (hv i).2.1]
      calc
        _ ≤ ∑ x, (2 * (sqNorm μ (fun φ => U φ i x)).toReal + 2 * δ ^ 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          exact component_sq_of_approx (hQ i x) ((hv i).2.1 x) hδ.le ((hQV i x).le)
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    calc
      _ ≤ ∑ i, C ^ 2 * (2 * (sqNormField μ (fun φ x => U φ i x)).toReal +
          2 * (Fintype.card X : ℝ) * δ ^ 2) := by
        exact Finset.sum_le_sum fun i _ => (hw i).2.2.2.2.2.2.trans
          (mul_le_mul_of_nonneg_left (hGrad i) (sq_nonneg _))
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        ring

end Phi44.Proofs.TwoGrad
