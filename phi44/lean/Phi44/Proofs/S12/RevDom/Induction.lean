module

public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S8b.Exports.PredictionContraction
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Integrable products and square-integrable transfers

A bounded link transfers each row separately. One-step domination gives
integrability in every posterior, and Jensen and the marginal identity
propagate the square integrability needed for the next step.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs.RevDom

private theorem bounded_product {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype ι] {μ : Measure X} (K : Y → Measure X) (F : X → ι → ℂ) (A : Y → X → ι → ℝ)
    {B : ℝ} (hA : ∀ y x i, |A y x i| ≤ B)
    (hmA : ∀ i, Measurable (fun p : Y × X => A p.1 p.2 i))
    (hF : ∀ i, MemLp (fun x => F x i) 2 μ)
    (hdom : ∀ y, ∃ k : ℝ≥0∞, k < ∞ ∧ K y ≤ k • μ)
    (y : Y) :
    MemLp (fun x => ∑ i, (A y x i : ℂ) * F x i) 2 (K y) := by
  obtain ⟨k, hk, hky⟩ := hdom y
  apply memLp_finsetSum
  intro i _
  have hf := (hF i).of_measure_le_smul hk.ne hky
  have ha := ((hmA i).comp (measurable_prodMk_left (x := y))).complex_ofReal
  refine (hf.norm.const_mul B).mono' (ha.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hA y x i) (norm_nonneg _)

private theorem bounded_step {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype ι] {μ : Measure X} {ν : Measure Y} (K : Y → Measure X) (F : X → ι → ℂ)
    (A : Y → X → ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ y x i, |A y x i| ≤ B)
    (hmA : ∀ i, Measurable (fun p : Y × X => A p.1 p.2 i))
    (hF : ∀ i, MemLp (fun x => F x i) 2 μ)
    (hdom : ∀ y, IsProbabilityMeasure (K y) ∧ ∃ k : ℝ≥0∞, k < ∞ ∧ K y ≤ k • μ)
    (hK : Measurable K) (hmargin : ν.bind K = μ) :
    MemLp (fun y => ∫ x, ∑ i, (A y x i : ℂ) * F x i ∂K y) 2 ν := by
  classical
  let G (x : X) (i : ι) := (hF i).aestronglyMeasurable.mk (fun x => F x i) x
  let H (p : Y × X) : ℂ := ∑ i, (A p.1 p.2 i : ℂ) * G p.2 i
  let R (x : X) : ℝ := B * ∑ i, ‖F x i‖
  let κ : Kernel Y X := ⟨K, hK⟩
  let : IsMarkovKernel κ := ⟨fun y => (hdom y).1⟩
  have hH : Measurable H := by
    exact Finset.measurable_sum _ fun i _ =>
      (hmA i).complex_ofReal.mul ((hF i).aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd)
  have heq (y : Y) : (fun x => ∑ i, (A y x i : ℂ) * F x i) =ᵐ[K y] fun x => H (y, x) := by
    obtain ⟨k, _, hky⟩ := (hdom y).2
    have hac : K y ≪ μ := (Measure.absolutelyContinuous_of_le hky).trans Measure.smul_absolutelyContinuous
    have hG : ∀ᵐ x ∂K y, ∀ i, F x i = G x i :=
      hac.ae_le (ae_all_iff.2 fun i => (hF i).aestronglyMeasurable.ae_eq_mk)
    filter_upwards [hG] with x hx
    exact Finset.sum_congr rfl fun i _ => congrArg ((A y x i : ℂ) * ·) (hx i)
  have hint : Measurable (fun y => ∫ x, ∑ i, (A y x i : ℂ) * F x i ∂K y) := by
    convert hH.stronglyMeasurable.integral_kernel_prod_right' (κ := κ) |>.measurable using 1
    funext y
    exact integral_congr_ae (heq y)
  have hR : MemLp R 2 μ :=
    (memLp_finsetSum Finset.univ fun i _ => (hF i).norm).const_mul B
  have hR₂ : (∫⁻ x, ‖R x‖ₑ ^ 2 ∂μ) < ∞ := by
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞) hR.eLpNorm_lt_top
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hint.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
  have hbound (y : Y) :
      ‖∫ x, ∑ i, (A y x i : ℂ) * F x i ∂K y‖ₑ ^ 2 ≤ ∫⁻ x, ‖R x‖ₑ ^ 2 ∂K y := by
    let P (x : X) := ∑ i, (A y x i : ℂ) * F x i
    have hP := bounded_product K F A hA hmA hF (fun z => (hdom z).2) y
    refine (exports_enorm_integral_sq_le (K y) (hdom y).1.measure_univ.le P
      hP.aestronglyMeasurable.aemeasurable).trans (lintegral_mono fun x => ?_)
    apply pow_le_pow_left'
    rw [← ofReal_norm, ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    calc
      ‖P x‖ ≤ ∑ i, ‖(A y x i : ℂ) * F x i‖ := norm_sum_le _ _
      _ ≤ ∑ i, B * ‖F x i‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hA y x i) (norm_nonneg _)
      _ = ‖R x‖ := by
        rw [Real.norm_of_nonneg (by dsimp [R]; positivity)]
        exact (Finset.mul_sum _ _ _).symm
  have hRbind : (∫⁻ y, ∫⁻ x, ‖R x‖ₑ ^ 2 ∂K y ∂ν) = ∫⁻ x, ‖R x‖ₑ ^ 2 ∂μ := by
    rw [← hmargin]
    exact (Measure.lintegral_bind hK.aemeasurable
      ((hmargin.symm ▸ hR).aestronglyMeasurable.aemeasurable.enorm.pow_const (2 : ℕ))).symm
  exact ((lintegral_mono hbound).trans_lt (hRbind ▸ hR₂)).ne

/-- Induction using jointly measurable, bounded link entries and the one-step posterior laws. -/
public theorem integrable_linkUp (Ch : ObservationChain) (J : Ch.LinkFamily)
    (hK : ∀ i (hi : i ≤ Ch.M), Measurable (Ch.stepLaw i hi))
    (hmargin : ∀ i (hi : i ≤ Ch.M), (Ch.extLaw (i + 1)).bind (Ch.stepLaw i hi) = Ch.extLaw i)
    (hdom : ∀ i (hi : i ≤ Ch.M) y, IsProbabilityMeasure (Ch.stepLaw i hi y) ∧
      ∃ k : ℝ≥0∞, k < ∞ ∧ Ch.stepLaw i hi y ≤ k • Ch.extLaw i)
    (hMeas : ∀ i ≤ Ch.M, ∀ u v,
      Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) => J i p.1 p.2 u v))
    (hBound : ∀ i ≤ Ch.M, ∃ B : ℝ, 0 ≤ B ∧ ∀ z x u v, |J i z x u v| ≤ B)
    (e d : ℕ) (h : e + (d + 1) ≤ Ch.M + 1)
    (F : TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ)
    (hF : ∀ u, MemLp (fun x => F x u) 2 (Ch.extLaw e))
    (z : TorusField (Ch.extSide (e + (d + 1)))) (v : TorusSite (Ch.extSide (e + (d + 1)))) :
    Integrable (fun x => ∑ u, (J (e + d) z x u v : ℂ) *
      Ch.linkUp J e d (by omega) (fun ψ (_ : Unit) u' => F ψ u') x () u)
      (Ch.stepLaw (e + d) (by omega) z) := by
  let G (k : ℕ) (hk : e + k ≤ Ch.M + 1) :=
    Ch.linkUp J e k hk (fun ψ (_ : Unit) u => F ψ u)
  have hLp (k : ℕ) (hk : e + k ≤ Ch.M + 1) (v : TorusSite (Ch.extSide (e + k))) :
      MemLp (fun x => G k hk x () v) 2 (Ch.extLaw (e + k)) := by
    induction k with
    | zero => exact hF v
    | succ k ih =>
      have hi : e + k ≤ Ch.M := by omega
      obtain ⟨B, hB, hbound⟩ := hBound (e + k) hi
      change MemLp (G (k + 1) hk · () v) 2 _
      simp only [G, ObservationChain.linkUp, ObservationChain.linkStepExt]
      exact bounded_step _ (fun x => G k (by omega) x ()) (fun y x u => J (e + k) y x u v)
        hB (fun y x u => hbound y x u v) (fun u => hMeas _ hi u v)
        (ih (by omega)) (hdom _ hi) (hK _ hi) (hmargin _ hi)
  have hi : e + d ≤ Ch.M := by omega
  obtain ⟨B, hB, hbound⟩ := hBound (e + d) hi
  let := (hdom _ hi z).1
  exact (bounded_product _ (fun x => G d (by omega) x ()) (fun y x u => J (e + d) y x u v)
    (fun y x u => hbound y x u v) (fun u => hMeas _ hi u v) (hLp d (by omega))
    (fun y => (hdom _ hi y).2) z).integrable (by norm_num)

end Phi44.Proofs.RevDom
