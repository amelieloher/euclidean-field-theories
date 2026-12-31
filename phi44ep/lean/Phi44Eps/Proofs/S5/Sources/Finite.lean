module

public import Phi44Eps.Defs.S5.Volume
public import Mathlib.MeasureTheory.Measure.Tilted
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability

/-!
# Finite ferromagnets with a source: weight and reflection

Paper `paper/phi44eps.tex`, lines 744–749 and 1058. The law of a finite ferromagnet is the reference measure with the weight `exp(½⟨φ,Jφ⟩ + ⟨h,φ⟩)`, normalised. So a change of
the source is a further weight, and `φ ↦ -φ` changes the source into its negative, since the single-spin measures are symmetric.

* `ferroLaw_add_source`: `E_{h+q}` is `E_h` with the weight `e^{⟨q,φ⟩}`.
* `ferroLaw_map_neg`: the image of `E_h` under `φ ↦ -φ` is `E_{-h}`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Sources

variable {X : Type*} [Fintype X]

private theorem ferroLaw_eq_tilted {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    ferroLaw g b J h = (ferroRef g b X).tilted (ferroExponent J h) := by
  have hZ := integral_exp_ferroExponent_pos hg b J h
  rw [ferroLaw, ferroPartition_eq_ofReal hg, ferroMeasure_eq, Measure.tilted, ← withDensity_smul _ (by fun_prop)]
  congr 1
  funext φ
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_div_of_pos hZ, ENNReal.div_eq_inv_mul]

private theorem ferroExponent_add_source (J : Matrix X X ℝ) (h q φ : X → ℝ) :
    ferroExponent J (h + q) φ = ferroExponent J h φ + linearSum univ q φ := by
  simp only [ferroExponent, linearSum, Pi.add_apply, add_mul, sum_add_distrib]
  ring

/-- A change of the source of a finite ferromagnet is a weight. -/
theorem ferroLaw_add_source {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h q : X → ℝ) :
    ferroLaw g b J (h + q) = (ferroLaw g b J h).tilted (linearSum univ q) := by
  rw [ferroLaw_eq_tilted hg, ferroLaw_eq_tilted hg, tilted_tilted (integrable_exp_ferroExponent hg b J h)]
  exact congrArg _ (funext fun φ => ferroExponent_add_source J h q φ)

private theorem singleSpin_map_neg (g : ℝ≥0∞) (b : ℝ) : (singleSpin g b).map (fun x => -x) = singleSpin g b := by
  by_cases ht : g = ⊤
  · subst ht
    rw [singleSpin_top, Measure.map_add _ _ measurable_neg, Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg, add_comm]
  · have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-(g.toReal / 4 * x ^ 4))) := by fun_prop
    rw [singleSpin, ite_eq_right ht]
    ext A hA
    rw [Measure.map_apply measurable_neg hA, withDensity_apply _ (measurable_neg hA), withDensity_apply _ hA,
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage hA hm]
    refine lintegral_congr fun x => ?_
    rw [Even.neg_pow (by decide)]

private theorem measurePreserving_neg_ferroRef (g : ℝ≥0∞) (b : ℝ) :
    MeasurePreserving (fun φ : X → ℝ => -φ) (ferroRef g b X) (ferroRef g b X) :=
  measurePreserving_pi _ _ fun _ => ⟨measurable_neg, singleSpin_map_neg g b⟩

private theorem ferroExponent_neg (J : Matrix X X ℝ) (h φ : X → ℝ) : ferroExponent J (-h) (-φ) = ferroExponent J h φ := by
  simp only [ferroExponent, Pi.neg_apply, mul_neg, neg_mul, neg_neg]

/-- The image of a finite ferromagnet under `φ ↦ -φ`. -/
theorem ferroLaw_map_neg {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) :
    (ferroLaw g b J h).map (fun φ => -φ) = ferroLaw g b J (-h) := by
  have hT := measurePreserving_neg_ferroRef (X := X) g b
  have hI : ∫ φ, Real.exp (ferroExponent J (-h) φ) ∂ferroRef g b X = ∫ φ, Real.exp (ferroExponent J h φ) ∂ferroRef g b X := by
    rw [← hT.integral_comp (MeasurableEquiv.neg (X → ℝ)).measurableEmbedding]
    simp only [ferroExponent_neg]
  rw [ferroLaw_eq_tilted hg, ferroLaw_eq_tilted hg]
  ext A hA
  rw [Measure.map_apply hT.measurable hA, tilted_apply' _ _ (hT.measurable hA), tilted_apply' _ _ hA, hI,
    ← hT.setLIntegral_comp_preimage hA (by fun_prop)]
  simp only [ferroExponent_neg]

end Phi44Eps.Proofs.Sources
