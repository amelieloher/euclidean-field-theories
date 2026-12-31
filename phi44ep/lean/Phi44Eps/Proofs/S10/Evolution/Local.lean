module

public import Phi44Eps.Proofs.S10.Calculus.Localize
import Phi44Eps.Proofs.S10.Calculus.Signed
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Two more forms of the localisation (paper, e.fix.localize, line 3591)

* `localize_of_integrable`: the localisation for functions that need not be bounded, if the product is integrable. It is used for the Taylor polynomial in the case `s = 2` of e.fix.dilation (line 3640).
* `localize_point`: only the first test function is localised (line 3630: "We localise `q₁(u ·)` near `b₁`").
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.KernelEvolution

open KernelNorm

variable {m : ℕ} {ψ : Space → ℝ} {P : ℝ} {q : Fin m → Space → ℝ}

private theorem integral_factor (hψ : IsLocProfile ψ P) (x : Fin m → Space) : ∫ b : Fin m → Space, ∏ i, q i (x i) * ψ (x i - b i) = ∏ i, q i (x i) := by
  rw [integral_fintype_prod_volume_eq_prod (fun i b => q i (x i) * ψ (x i - b))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_sub_left_eq_self ψ volume (x i), hψ.integral, mul_one]

private theorem integral_norm_factor (hψ : IsLocProfile ψ P) (x : Fin m → Space) :
    ∫ b : Fin m → Space, ‖∏ i, q i (x i) * ψ (x i - b i)‖ = |∏ i, q i (x i)| := by
  rw [Finset.abs_prod, ← integral_factor (q := fun i z => |q i z|) hψ x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  dsimp only
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hψ.nonneg _)]

/-- **Localisation** for a product that is integrable in the configuration and the translation. -/
public theorem localize_of_integrable (μ : SignedMeasure (Fin m → Space)) (hψ : IsLocProfile ψ P) (hq : ∀ i, Continuous (q i))
    (hint : Integrable (fun p : (Fin m → Space) × Space => ∏ i, q i (p.2 + p.1 i)) (μ.variation.prod volume)) {w : Fin m → Space → ℝ}
    (hw : ∀ i, IsLoc ψ (w i) (q i)) : ‖configForm μ q‖ₑ ≤ ∫⁻ b : Fin m → Space, (∏ i, ENNReal.ofReal (w i (b i))) * testSup μ b := by
  have := isFiniteMeasure_variation μ
  have hc : Continuous fun p : ((Fin m → Space) × Space) × (Fin m → Space) => ∏ i, q i (p.1.2 + p.1.1 i) * ψ (p.1.2 + p.1.1 i - p.2 i) :=
    continuous_finsetProd _ fun i _ => ((hq i).comp (by fun_prop)).mul (hψ.contDiff.continuous.comp (by fun_prop))
  have hj : Integrable (fun p : ((Fin m → Space) × Space) × (Fin m → Space) => ∏ i, q i (p.1.2 + p.1.1 i) * ψ (p.1.2 + p.1.1 i - p.2 i))
      ((μ.variation.prod volume).prod volume) := by
    rw [integrable_prod_iff hc.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · exact Integrable.fintype_prod (f := fun i b => q i (p.2 + p.1 i) * ψ (p.2 + p.1 i - b)) fun i => (hψ.integrable.comp_sub_left _).const_mul _
    · simp only [integral_norm_factor hψ fun i => _ + _]
      exact hint.abs
  let e : ((Fin m → Space) × (Fin m → Space)) × Space → ((Fin m → Space) × Space) × (Fin m → Space) := fun p => ((p.1.1, p.2), p.1.2)
  have he : MeasurePreserving e ((μ.variation.prod volume).prod volume) ((μ.variation.prod volume).prod volume) := by
    have h1 := measurePreserving_prodAssoc μ.variation (volume : Measure (Fin m → Space)) (volume : Measure Space)
    have h2 : MeasurePreserving (Prod.map id Prod.swap) (μ.variation.prod ((volume : Measure (Fin m → Space)).prod (volume : Measure Space)))
        (μ.variation.prod ((volume : Measure Space).prod (volume : Measure (Fin m → Space)))) := (MeasurePreserving.id _).prod Measure.measurePreserving_swap
    have h3 := (measurePreserving_prodAssoc μ.variation (volume : Measure Space) (volume : Measure (Fin m → Space))).symm
    exact h3.comp (h2.comp h1)
  have h2 : Integrable (fun p : (Fin m → Space) × (Fin m → Space) => tupleInt (fun i y => q i y * ψ (y - p.2 i)) p.1) (μ.variation.prod volume) :=
    (he.integrable_comp_of_integrable hj).integral_prod_left
  have h1 : ∀ᵐ z ∂μ.variation, tupleInt q z = ∫ b : Fin m → Space, tupleInt (fun i y => q i y * ψ (y - b i)) z := by
    have hj' : Integrable (fun p : (Fin m → Space) × (Space × (Fin m → Space)) => ∏ i, q i (p.2.1 + p.1 i) * ψ (p.2.1 + p.1 i - p.2.2 i))
        (μ.variation.prod (volume.prod volume)) :=
      ((measurePreserving_prodAssoc μ.variation (volume : Measure Space) (volume : Measure (Fin m → Space))).symm).integrable_comp_of_integrable hj
    filter_upwards [hj'.prod_right_ae] with z hz
    unfold tupleInt
    rw [← integral_integral_swap hz]
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => (integral_factor hψ fun i => a + z i).symm)
  rw [configForm_eq, VectorMeasure.integral_congr_ae h1]
  refine (enorm_integral_param_le μ volume h2).trans (lintegral_mono fun b => ?_)
  choose hw0 u hu hqu using fun i => hw i (b i)
  have h3 (z : Fin m → Space) : tupleInt (fun i y => q i y * ψ (y - b i)) z = (∏ i, w i (b i)) • tupleInt u z := by
    simp only [tupleInt, hqu, Finset.prod_mul_distrib, integral_const_mul, smul_eq_mul]
  simp only [h3]
  rw [VectorMeasure.integral_fun_smul, enorm_smul, Real.enorm_of_nonneg (Finset.prod_nonneg fun i _ => hw0 i), ENNReal.ofReal_prod_of_nonneg fun i _ => hw0 i]
  exact mul_le_mul_right (le_testSup μ hu) _

/-- The tests `q` with the one at `j` multiplied by `ψ(· - c)`. -/
@[expose] public def pointTests (ψ : Space → ℝ) (j : Fin m) (c : Space) (q : Fin m → Space → ℝ) : Fin m → Space → ℝ :=
  fun i y => if i = j then q i y * ψ (y - c) else q i y

public theorem prod_pointTests (j : Fin m) (c : Space) (x : Fin m → Space) : ∏ i, pointTests ψ j c q i (x i) = (∏ i, q i (x i)) * ψ (x j - c) := by
  have h (i : Fin m) : pointTests ψ j c q i (x i) = q i (x i) * if i = j then ψ (x j - c) else 1 := by
    unfold pointTests
    split_ifs with hi
    · rw [hi]
    · rw [mul_one]
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

/-- **Localisation of one test function.** -/
public theorem localize_point (μ : SignedMeasure (Fin m → Space)) (hψ : IsLocProfile ψ P) {j : Fin m} {M : ℝ} (hq : IsTuple q j M) :
    ‖configForm μ q‖ₑ ≤ ∫⁻ c : Space, ‖configForm μ (pointTests ψ j c q)‖ₑ := by
  have hi (y : Space) : ∫ c, ψ (y - c) = 1 := by rw [integral_sub_left_eq_self ψ volume y, hψ.integral]
  have hn (z : Fin m → Space) (a : Space) : ∫ c, ‖(∏ i, q i (a + z i)) * ψ (a + z j - c)‖ = |∏ i, q i (a + z i)| := by
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hψ.nonneg _)]
    rw [integral_const_mul, hi, mul_one]
  have h1 (z : Fin m → Space) : tupleInt q z = ∫ a : Space, ∫ c : Space, (∏ i, q i (a + z i)) * ψ (a + z j - c) := by
    simp only [integral_const_mul, hi, mul_one]
    rfl
  have hc : Continuous fun p : (Fin m → Space) × (Space × Space) => (∏ i, q i (p.2.2 + p.1 i)) * ψ (p.2.2 + p.1 j - p.2.1) :=
    (continuous_finsetProd _ fun i _ => (hq.continuous i).comp (by fun_prop)).mul (hψ.contDiff.continuous.comp (by fun_prop))
  have key := enorm_integral_triple_le μ (volume : Measure Space) (volume : Measure Space) (F := fun z c a => (∏ i, q i (a + z i)) * ψ (a + z j - c))
    (B := M ^ m * ∫ a, |q j a|) hc.stronglyMeasurable (fun z a => (hψ.integrable.comp_sub_left _).const_mul _)
    (fun z => by simp only [hn]; exact (hq.integrable_point z).abs) (fun z => by simp only [hn]; exact hq.integral_abs_le z)
  simp only [← h1] at key
  refine (configForm_eq μ q ▸ key).trans_eq (lintegral_congr fun c => ?_)
  simp only [configForm, prod_pointTests j c fun i => _ + _]

end Phi44Eps.Proofs.KernelEvolution
