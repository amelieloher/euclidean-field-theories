module

public import Phi44.Proofs.S12.Transfers.NativeUnweighted
import Phi44.Proofs.S1314.TwoGrad.KernelContraction
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Additive link operators for the weighted expansion

The operators act on measurable square-integrable rows of the arrays
in Proposition 12.3, paper lines 4080–4086.
-/

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Matrix

namespace Phi44.Proofs.Transfers

/-- Measurable row representatives with square-integrable entries. -/
@[expose] public def rowSpace (Ch : ObservationChain) (i : ℕ) :
    AddSubgroup (TorusField (Ch.extSide i) → TorusSite (Ch.extSide i) → ℂ) where
  carrier := { F | ∀ u, Measurable (fun x => F x u) ∧ MemLp (fun x => F x u) 2 (Ch.extLaw i) }
  zero_mem' := fun _ => ⟨measurable_const, MemLp.zero⟩
  add_mem' hF hG := fun u => ⟨(hF u).1.add (hG u).1, (hF u).2.add (hG u).2⟩
  neg_mem' hF := fun u => ⟨(hF u).1.neg, (hF u).2.neg⟩

/-- Coordinatewise integration of the transposed link over the posterior. -/
@[expose] public noncomputable def rowStep (Ch : ObservationChain)
    (J : Ch.LinkFamily) (i : ℕ) (hi : i ≤ Ch.M)
    (F : TorusField (Ch.extSide i) → TorusSite (Ch.extSide i) → ℂ)
    (z : TorusField (Ch.extSide (i + 1))) (y : TorusSite (Ch.extSide (i + 1))) : ℂ :=
  ∫ x, act (J i z x)ᵀ (F x) y ∂Ch.stepLaw i hi z

variable (Ch : ObservationChain)
  (J : Ch.LinkFamily) (i : ℕ) (hi : i ≤ Ch.M)
  (hK : Measurable (Ch.stepLaw i hi))
  (hMarg : (Ch.extLaw (i + 1)).bind (Ch.stepLaw i hi) = Ch.extLaw i)
  (hDom : ∀ z, IsProbabilityMeasure (Ch.stepLaw i hi z) ∧
    ∃ c : ℝ≥0∞, c < ∞ ∧ Ch.stepLaw i hi z ≤ c • Ch.extLaw i)
  (hMeas : ∀ u v, Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) =>
      J i p.1 p.2 u v))
  (B : ℝ) (hB : 0 ≤ B) (hBound : ∀ z x u v, |J i z x u v| ≤ B)

include hMeas in
private theorem measurable_rowIntegrand
    (F : rowSpace Ch i) (y : TorusSite (Ch.extSide (i + 1))) :
    Measurable (fun p : TorusField (Ch.extSide (i + 1)) × TorusField (Ch.extSide i) =>
      act (J i p.1 p.2)ᵀ (F.val p.2) y) := by
  exact Finset.measurable_sum _ fun u _ =>
    (hMeas u y).complex_ofReal.mul (((F.property u).1).comp measurable_snd)

include hDom hMeas hBound in
/-- Each component under the one-link integral is truly integrable. -/
public theorem rowIntegrand_integrable (F : rowSpace Ch i)
    (z : TorusField (Ch.extSide (i + 1))) (y : TorusSite (Ch.extSide (i + 1))) :
    Integrable (fun x => act (J i z x)ᵀ (F.val x) y) (Ch.stepLaw i hi z) := by
  have hp := (hDom z).1
  obtain ⟨K, hK', hle⟩ := (hDom z).2
  refine MemLp.integrable (q := 2) (by norm_num) ?_
  apply memLp_finsetSum
  intro u _
  have hx := ((F.property u).2).of_measure_le_smul hK'.ne hle
  have hJ := ((hMeas u y).comp (measurable_prodMk_left (x := z))).complex_ofReal
  refine (hx.norm.const_mul B).mono' (hJ.aestronglyMeasurable.mul hx.aestronglyMeasurable) ?_
  exact ae_of_all _ fun x => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hBound z x u y) (norm_nonneg _)

include hK hDom hMeas hMarg hB hBound in
private theorem rowStep_mem (F : rowSpace Ch i) : rowStep Ch J i hi F.val ∈ rowSpace Ch (i + 1) := by
  intro y
  let K : Kernel _ _ := ⟨Ch.stepLaw i hi, hK⟩
  let : IsMarkovKernel K := ⟨fun z => (hDom z).1⟩
  have hMeas' : Measurable (fun z => rowStep Ch J i hi F.val z y) :=
    (measurable_rowIntegrand Ch J i hMeas F y).stronglyMeasurable.integral_kernel_prod_right'
      (κ := K) |>.measurable
  refine ⟨hMeas', ?_⟩
  let R (x : TorusField (Ch.extSide i)) := B * ∑ u, ‖F.val x u‖
  have hR : MemLp R 2 (Ch.extLaw i) :=
    (memLp_finsetSum _ fun u _ => ((F.property u).2).norm).const_mul B
  have hR₂ : (∫⁻ x, ‖R x‖ₑ ^ 2 ∂Ch.extLaw i) < ∞ := by
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞) hR.eLpNorm_lt_top
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hMeas'.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
  have hpoint (z : TorusField (Ch.extSide (i + 1))) :
      ‖rowStep Ch J i hi F.val z y‖ₑ ^ 2 ≤ ∫⁻ x, ‖R x‖ₑ ^ 2 ∂Ch.stepLaw i hi z := by
    have hInt := rowIntegrand_integrable Ch J i hi hDom hMeas B hBound F z y
    refine (TwoGrad.enorm_integral_sq_le (Ch.stepLaw i hi z) (hDom z).1.measure_univ.le
      _ hInt.aestronglyMeasurable.aemeasurable).trans (lintegral_mono fun x => ?_)
    apply pow_le_pow_left'
    simp only [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    calc
      ‖act (J i z x)ᵀ (F.val x) y‖ ≤ ∑ u, ‖(J i z x u y : ℂ) * F.val x u‖ := norm_sum_le _ _
      _ ≤ ∑ u, B * ‖F.val x u‖ := Finset.sum_le_sum fun u _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hBound z x u y) (norm_nonneg _)
      _ = ‖R x‖ := by
        rw [Real.norm_of_nonneg (by dsimp [R]; positivity)]
        exact (Finset.mul_sum _ _ _).symm
  have hbind := Measure.lintegral_bind hK.aemeasurable
    ((hMarg.symm ▸ hR).aestronglyMeasurable.aemeasurable.enorm.pow_const (2 : ℕ))
  rw [hMarg] at hbind
  exact ((lintegral_mono hpoint).trans_lt (hbind ▸ hR₂)).ne

/-- The normalized link is an additive operator on the row spaces. -/
@[expose] public noncomputable def rowOperator :
    rowSpace Ch i →+ rowSpace Ch (i + 1) where
  toFun F := ⟨fun z y => (Ch.extEll i / Ch.extEll (i + 1) : ℝ) * rowStep Ch J i hi F.val z y, by
    intro y
    have hm := rowStep_mem Ch J i hi hK hMarg hDom hMeas B hB hBound F y
    exact ⟨hm.1.const_mul _, hm.2.const_mul _⟩⟩
  map_zero' := by
    apply Subtype.ext
    funext z y
    simp [rowStep, act]
  map_add' F G := by
    apply Subtype.ext
    funext z y
    change (↑(Ch.extEll i / Ch.extEll (i + 1)) : ℂ) * rowStep Ch J i hi (F.val + G.val) z y = _
    have he (x : TorusField (Ch.extSide i)) :
        act (J i z x)ᵀ ((F.val + G.val) x) y =
          act (J i z x)ᵀ (F.val x) y + act (J i z x)ᵀ (G.val x) y := by
      simp only [act, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    simp only [rowStep, he]
    rw [integral_add (rowIntegrand_integrable Ch J i hi hDom hMeas B hBound F z y)
      (rowIntegrand_integrable Ch J i hi hDom hMeas B hBound G z y), mul_add]
    rfl

end Phi44.Proofs.Transfers
