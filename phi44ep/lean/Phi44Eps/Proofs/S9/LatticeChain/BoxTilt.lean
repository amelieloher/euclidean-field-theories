module

public import Phi44Eps.Defs.S5.Volume
public import Mathlib.Probability.Kernel.Defs
import Phi44Eps.Proofs.Foundations.FerroLaw.Derivative
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Free laws in a finite set: the kernel in the source, and the completed square

Paper `paper/phi44eps.tex`, lines 2985–2988, for the free law in a finite set `Λ` instead of the law on a torus.
* `boxKernel g b J Λ` is the kernel `k ↦ boxLaw g b J Λ k`.
* `lintegral_tilt_boxLaw`: the free law with the kernel `J`, tilted by `exp(⟨k,φ⟩ - ½⟨φ,Dφ⟩)`, is a multiple of the free law with the kernel `J - D` in the field `k`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LatticeChain

private theorem measurable_ferroMeasure_apply {X : Type} [Fintype X] (g : ℝ≥0∞) (b : ℝ) (J : Matrix X X ℝ) {s : Set (X → ℝ)} (hs : MeasurableSet s) :
    Measurable fun k : X → ℝ => ferroMeasure g b J k s := by
  have hc : Continuous fun p : (X → ℝ) × (X → ℝ) => ferroExponent J p.1 p.2 := by
    unfold ferroExponent
    fun_prop
  simp only [ferroMeasure, withDensity_apply _ hs]
  exact Measurable.lintegral_prod_right' (f := fun p : (X → ℝ) × (X → ℝ) => ENNReal.ofReal (Real.exp (ferroExponent J p.1 p.2)))
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hc).measurable)

/-- The kernel `k ↦ boxLaw g b J Λ k`. -/
@[expose] noncomputable def boxKernel (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) : Kernel Field Field where
  toFun k := boxLaw g b J Λ k
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hs' := measurable_extendZero Λ hs
    have hr : Measurable fun (k : Field) (x : Λ) => k x := Measurable.of_eval fun x => measurable_pi_apply _
    have h1 (k : Field) : boxLaw g b J Λ k s = (ferroMeasure g b (kernelMatrix J Λ) (fun x : Λ => k x) Set.univ)⁻¹ *
        ferroMeasure g b (kernelMatrix J Λ) (fun x : Λ => k x) (extendZero Λ ⁻¹' s) := by
      rw [boxLaw, Measure.map_apply (measurable_extendZero Λ) hs]
      rfl
    simp only [h1]
    exact ((measurable_ferroMeasure_apply _ _ _ MeasurableSet.univ).comp hr).inv.mul ((measurable_ferroMeasure_apply _ _ _ hs').comp hr)

theorem isMarkovKernel_boxKernel {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) : IsMarkovKernel (boxKernel g b J Λ) := by
  refine ⟨fun k => ?_⟩
  have h := isProbabilityMeasure_ferroLaw hg b (kernelMatrix J Λ) fun x : Λ => k x
  exact (Measure.isProbabilityMeasure_map_iff (μ := finiteLaw g b J Λ k) (measurable_extendZero Λ).aemeasurable).2 h

/-- `⟨k,φ⟩ - ½⟨φ,Dφ⟩` on the finite set `Λ`. -/
@[expose] noncomputable def tiltExponent (Λ : Finset Site) (D : Site → ℝ) (k φ : Field) : ℝ :=
  ∑ y ∈ Λ, k y * φ y - (∑ x ∈ Λ, ∑ y ∈ Λ, D (x - y) * φ x * φ y) / 2

theorem lintegral_tilt_boxLaw {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J D : Site → ℝ) (Λ : Finset Site) (k : Field) {f : Field → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ φ, ENNReal.ofReal (Real.exp (tiltExponent Λ D k φ)) * f φ ∂boxLaw g b J Λ 0 =
      (ferroPartition g b (kernelMatrix J Λ) 0)⁻¹ * ferroPartition g b (kernelMatrix (J - D) Λ) (fun x : Λ => k x) * ∫⁻ φ, f φ ∂boxLaw g b (J - D) Λ k := by
  have he := measurable_extendZero Λ
  have ht : Measurable fun φ : Field => ENNReal.ofReal (Real.exp (tiltExponent Λ D k φ)) := by
    unfold tiltExponent
    fun_prop
  have hm (J : Matrix Λ Λ ℝ) (k : Λ → ℝ) : Measurable fun φ => ENNReal.ofReal (Real.exp (ferroExponent J k φ)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_ferroExponent J k)).measurable
  have hz (φ : Λ → ℝ) (y : Λ) : extendZero Λ φ y = φ y := by simp [extendZero]
  have hexp (φ : Λ → ℝ) : ferroExponent (kernelMatrix (J - D) Λ) (fun x : Λ => k x) φ = ferroExponent (kernelMatrix J Λ) 0 φ + tiltExponent Λ D k (extendZero Λ φ) := by
    unfold tiltExponent
    rw [← Finset.sum_coe_sort Λ fun y => k y * extendZero Λ φ y, ← Finset.sum_coe_sort Λ fun x => ∑ y ∈ Λ, D (x - y) * extendZero Λ φ x * extendZero Λ φ y]
    have h1 (x : Λ) : ∑ y ∈ Λ, D (x - y) * extendZero Λ φ x * extendZero Λ φ y = ∑ y : Λ, D (x - y) * φ x * φ y := by
      rw [← Finset.sum_coe_sort Λ fun y => D (x - y) * extendZero Λ φ x * extendZero Λ φ y]
      simp only [hz]
    simp only [h1]
    simp only [hz, ferroExponent, kernelMatrix, Pi.sub_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_mul, Finset.sum_sub_distrib]
    ring
  have h1 := ferroPartition_pos (X := Λ) hg b (kernelMatrix (J - D) Λ) fun x => k x
  have h2 := ferroPartition_lt_top (X := Λ) hg b (kernelMatrix (J - D) Λ) fun x => k x
  have hth : Measurable fun φ => ENNReal.ofReal (Real.exp (tiltExponent Λ D k φ)) * f φ := ht.mul hf
  have hz0 : (fun x : Λ => (0 : Field) x) = 0 := rfl
  rw [boxLaw, boxLaw, lintegral_map hth he, lintegral_map hf he, finiteLaw, finiteLaw, ferroLaw, ferroLaw, lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul,
    smul_eq_mul, hz0, mul_assoc, ← mul_assoc (ferroPartition g b (kernelMatrix (J - D) Λ) _), ENNReal.mul_inv_cancel h1.ne' h2.ne, one_mul, ferroMeasure, ferroMeasure]
  congr 1
  refine (lintegral_withDensity_eq_lintegral_mul _ (hm _ _) (hth.comp he)).trans ((lintegral_congr fun φ => ?_).trans
    (lintegral_withDensity_eq_lintegral_mul _ (hm _ _) (hf.comp he)).symm)
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [hexp, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]

end Phi44Eps.Proofs.LatticeChain
