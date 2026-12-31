module

public import Phi44.Statements.Foundations.S12.Existence
import Phi44.Proofs.S8b.Exports.PredictionContraction
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Linearity of the links in their square-integrable domain

The products being integrated at every field in Step 6 (paper line 4286)
are integrable in the one-step posterior. The resulting row has finite
(L^2) norm for the next marginal.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44.Proofs.Average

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

/-- Representatives of an (L^2) row, with addition pointwise in
the field and the site. -/
@[expose] public def rowSpace (Ch : ObservationChain) (e : ℕ) :
    AddSubgroup (TorusField (Ch.extSide e) → TorusSite (Ch.extSide e) → ℂ) where
  carrier := { F | ∀ u, MemLp (fun φ => F φ u) 2 (Ch.extLaw e) }
  zero_mem' := fun _ => MemLp.zero
  add_mem' := fun hA hB u => (hA u).add (hB u)
  neg_mem' := fun hF u => (hF u).neg

/-- Bounded measurable links define an additive map on rows. -/
public noncomputable def linkRowMap (Ch : ObservationChain) (J : Ch.LinkFamily)
    (e : ℕ) (he : e ≤ Ch.M)
    (hK : Measurable (Ch.stepLaw e he))
    (hmargin : (Ch.extLaw (e + 1)).bind (Ch.stepLaw e he) = Ch.extLaw e)
    (hdom : ∀ s, IsProbabilityMeasure (Ch.stepLaw e he s) ∧
      ∃ k : ℝ≥0∞, k < ∞ ∧ Ch.stepLaw e he s ≤ k • Ch.extLaw e)
    (hmJ : ∀ u v, Measurable
      (fun p : TorusField (Ch.extSide (e + 1)) × TorusField (Ch.extSide e) => J e p.1 p.2 u v))
    {B : ℝ} (hB : 0 ≤ B) (hJ : ∀ s z u y, |J e s z u y| ≤ B) :
    rowSpace Ch e →+ rowSpace Ch (e + 1) where
  toFun F := ⟨fun s y => Ch.linkStepExt J e he (fun z (_ : Unit) u => F.1 z u) s () y,
    fun y => bounded_step _ F.1 (fun s z u => J e s z u y) hB
      (fun s z u => hJ s z u y) (fun u => hmJ u y) F.2 hdom hK hmargin⟩
  map_zero' := by
    ext s y
    simp [ObservationChain.linkStepExt]
  map_add' F G := by
    ext s y
    change (∫ z, ∑ u, (J e s z u y : ℂ) * (F.1 z u + G.1 z u) ∂Ch.stepLaw e he s) =
      (∫ z, ∑ u, (J e s z u y : ℂ) * F.1 z u ∂Ch.stepLaw e he s) +
        ∫ z, ∑ u, (J e s z u y : ℂ) * G.1 z u ∂Ch.stepLaw e he s
    let : IsProbabilityMeasure (Ch.stepLaw e he s) := (hdom s).1
    have hF := bounded_product (Ch.stepLaw e he) F.1 (fun s z u => J e s z u y)
      (fun s z u => hJ s z u y) (fun u => hmJ u y) F.2 (fun s => (hdom s).2) s
    have hG := bounded_product (Ch.stepLaw e he) G.1 (fun s z u => J e s z u y)
      (fun s z u => hJ s z u y) (fun u => hmJ u y) G.2 (fun s => (hdom s).2) s
    simp only [mul_add, Finset.sum_add_distrib]
    exact integral_add (hF.integrable (by norm_num)) (hG.integrable (by norm_num))

/-- The additive link map is the entrywise conditional integral. -/
public theorem linkRowMap_apply (Ch : ObservationChain) (J : Ch.LinkFamily)
    (e : ℕ) (he : e ≤ Ch.M)
    (hK : Measurable (Ch.stepLaw e he))
    (hmargin : (Ch.extLaw (e + 1)).bind (Ch.stepLaw e he) = Ch.extLaw e)
    (hdom : ∀ s, IsProbabilityMeasure (Ch.stepLaw e he s) ∧
      ∃ k : ℝ≥0∞, k < ∞ ∧ Ch.stepLaw e he s ≤ k • Ch.extLaw e)
    (hmJ : ∀ u v, Measurable
      (fun p : TorusField (Ch.extSide (e + 1)) × TorusField (Ch.extSide e) => J e p.1 p.2 u v))
    {B : ℝ} (hB : 0 ≤ B) (hJ : ∀ s z u y, |J e s z u y| ≤ B)
    (F : rowSpace Ch e) (s : TorusField (Ch.extSide (e + 1))) (y : TorusSite (Ch.extSide (e + 1))) :
    (linkRowMap Ch J e he hK hmargin hdom hmJ hB hJ F).1 s y =
      Ch.linkStepExt J e he (fun z (_ : Unit) u => F.1 z u) s () y := by
  unfold linkRowMap
  rfl

end Phi44.Proofs.Average
