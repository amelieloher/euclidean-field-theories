module

public import SigmaModel.Statements.Cal.ReverseSteps
public import SigmaModel.Proofs.Cal.MGFPinsker.CountablyGeneratedPi
public import SigmaModel.Proofs.Entropy.KL.Variational
public import SigmaModel.Proofs.Entropy.Product.ConditionalKL
public import SigmaModel.Proofs.Prob.Disintegration.ConditionalTV

/-!
# `CalMGFPinsker`, P2:L4771–4778

Exponential moments of sums of window tests give an entropy bound for the mean total variation
distance of the windows.

The outputs are first pushed forward to the product of the window spaces, which is countably
generated. At almost every input, the Gibbs variational inequality is applied to the test which is
a sum of indicators of optimal events of the windows. The result is integrated over the inputs and
then optimised in the parameter `t`. The optimal events need no measurable choice in the input,
because the hypothesis holds for all tests at once. Countable generation is used for the
measurability of the total variation distance and of the conditional relative entropy.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

namespace CalMGFPinsker

/-- A set attaining a truncated difference `P A - Q A = d`, where `d` also bounds `Q A - P A`,
attains it as a real difference. -/
private theorem toReal_sub_of_tsub_eq {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set X}
    (hA : MeasurableSet A) (h : P A - Q A = Bg.tv P Q) :
    P.real A - Q.real A = (Bg.tv P Q).toReal := by
  rcases le_total (Q A) (P A) with hle | hle
  · rw [← h, ENNReal.toReal_sub_of_le hle (measure_ne_top _ _)]
    rfl
  · have h0 : Bg.tv P Q = 0 := by rw [← h, tsub_eq_zero_of_le hle]
    have h1 : (P A - Q A) + (Q A - P A) ≤ Bg.tv P Q :=
      le_iSup₂ (f := fun B (_ : MeasurableSet B) => (P B - Q B) + (Q B - P B)) A hA
    rw [h0, nonpos_iff_eq_zero, add_eq_zero] at h1
    have heq : P A = Q A := le_antisymm hle (tsub_eq_zero_iff_le.mp h1.2)
    simp [h0, measureReal_def, heq]

/-- The total variation distance of two probability laws is at most one. -/
private theorem tv_le_one {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : Bg.tv P Q ≤ 1 := by
  refine iSup₂_le fun A _ => ?_
  rcases le_total (P A) (Q A) with h | h
  · rw [tsub_eq_zero_of_le h, zero_add]; exact tsub_le_self.trans prob_le_one
  · rw [tsub_eq_zero_of_le h, add_zero]; exact tsub_le_self.trans prob_le_one

/-- The variational inequality for the test `t (F - ∫ F dQ)`. -/
private theorem gap_le {Z : Type*} [MeasurableSpace Z]
    (P Q : Measure Z) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hkl : klDiv P Q ≠ ∞) (F : Z → ℝ) (M : ℝ) (hF : Measurable F) (hM : ∀ z, |F z| ≤ M)
    (t c : ℝ)
    (hmgf : Real.log (∫ z, Real.exp (t * (F z - ∫ z', F z' ∂Q)) ∂Q) ≤ c) :
    t * ((∫ z, F z ∂P) - ∫ z, F z ∂Q) ≤ (klDiv P Q).toReal + c := by
  have hFP : Integrable F P :=
    Integrable.of_bound hF.aestronglyMeasurable M (.of_forall fun z => by simpa using hM z)
  have h := EntropyVariational.proof Z P Q hkl (fun z => t * (F z - ∫ z', F z' ∂Q))
    (|t| * (M + |∫ z', F z' ∂Q|)) ((hF.sub_const _).const_mul t) (fun z => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hM z) le_rfl))
        (abs_nonneg t))
  rw [integral_const_mul, integral_sub hFP (integrable_const _), integral_const,
    probReal_univ, one_smul] at h
  exact h.trans (add_le_add le_rfl hmgf)

/-- The bound at one input: the sum of the window distances of two laws on the product of the
window spaces is controlled by their relative entropy and the exponential moments. -/
private theorem pointwise {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ a, MeasurableSpace (X a)]
    [∀ a, MeasurableSpace.CountablyGenerated (X a)]
    (P Q : Measure (∀ a, X a)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hkl : klDiv P Q ≠ ∞) (t c : ℝ)
    (hmgf : ∀ f : ∀ a, X a → ℝ, (∀ a, Measurable (f a) ∧ ∀ x, |f a x| ≤ 1) →
      Real.log (∫ z, Real.exp (t * ((∑ a, f a (z a)) - ∫ z', ∑ a, f a (z' a) ∂Q)) ∂Q) ≤ c) :
    t * ∑ a, (Bg.tv (P.map fun z => z a) (Q.map fun z => z a)).toReal ≤
      (klDiv P Q).toReal + c := by
  have hP (a : ι) : IsProbabilityMeasure (P.map fun z => z a) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply a).aemeasurable).mpr inferInstance
  have hQ (a : ι) : IsProbabilityMeasure (Q.map fun z => z a) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply a).aemeasurable).mpr inferInstance
  have hopt (a : ι) : ∃ A : Set (X a), MeasurableSet A ∧
      (P.map fun z => z a).real A - (Q.map fun z => z a).real A =
        (Bg.tv (P.map fun z => z a) (Q.map fun z => z a)).toReal := by
    obtain ⟨_, s, hs, h⟩ := ProbConditionalTV.proof Unit (X a)
      (Kernel.const Unit (P.map fun z => z a)) (Kernel.const Unit (Q.map fun z => z a))
    have hA : MeasurableSet (Prod.mk () ⁻¹' s) := measurable_prodMk_left hs
    exact ⟨_, hA, toReal_sub_of_tsub_eq _ _ hA (h ())⟩
  choose A hA hgap using hopt
  let f : ∀ a, X a → ℝ := fun a => (A a).indicator 1
  have hf (a : ι) : Measurable (f a) ∧ ∀ x, |f a x| ≤ 1 := by
    refine ⟨measurable_one.indicator (hA a), fun x => ?_⟩
    by_cases hx : x ∈ A a <;> simp [f, hx]
  have hF : Measurable fun z : ∀ a, X a => ∑ a, f a (z a) :=
    Finset.measurable_sum _ fun a _ => (hf a).1.comp (measurable_pi_apply a)
  have hbound (z : ∀ a, X a) : |∑ a, f a (z a)| ≤ (Fintype.card ι : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) fun a _ => (hf a).2 (z a)
  have hint (R : Measure (∀ a, X a)) [IsProbabilityMeasure R] :
      ∫ z, ∑ a, f a (z a) ∂R = ∑ a, (R.map fun z => z a).real (A a) := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [← integral_indicator_one (hA a),
        integral_map (measurable_pi_apply a).aemeasurable (hf a).1.aestronglyMeasurable]
    · exact fun a _ => Integrable.of_bound
        ((hf a).1.comp (measurable_pi_apply a)).aestronglyMeasurable 1
        (.of_forall fun z => by simpa using (hf a).2 (z a))
  have h := gap_le P Q hkl _ _ hF hbound t c (hmgf f hf)
  rwa [hint P, hint Q, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun a _ => hgap a] at h

/-- The optimisation in `t`: a number at most one which is bounded by `h / t + B t` for all
small `t` is at most a multiple of `√h`. -/
private theorem optimise {B t₀ h x : ℝ} (hB : 0 < B) (ht₀ : 0 < t₀) (hh : 0 ≤ h) (hx : x ≤ 1)
    (hb : ∀ t, 0 < t → t ≤ t₀ → t * x ≤ h + B * t ^ 2) :
    x ≤ Real.sqrt ((4 * B + 1 / (B * t₀ ^ 2)) * h) := by
  have h4 : 0 ≤ 4 * B := by positivity
  have hi : 0 ≤ 1 / (B * t₀ ^ 2) := by positivity
  rcases hh.eq_or_lt with h0 | hpos
  · subst h0
    rw [mul_zero, Real.sqrt_zero]
    by_contra hx0
    rw [not_le] at hx0
    have ht : 0 < min t₀ (x / (2 * B)) := lt_min ht₀ (by positivity)
    have h1 := hb _ ht (min_le_left _ _)
    have h2 : min t₀ (x / (2 * B)) * (2 * B) ≤ x :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [mul_pos ht hx0]
  rcases le_or_gt x 0 with hx0 | hx0
  · exact hx0.trans (Real.sqrt_nonneg _)
  refine Real.le_sqrt_of_sq_le ?_
  rw [add_mul]
  rcases le_or_gt (Real.sqrt (h / B)) t₀ with ht | ht
  · have hs : 0 < Real.sqrt (h / B) := Real.sqrt_pos.mpr (div_pos hpos hB)
    have h1 := hb _ hs ht
    have h2 : B * Real.sqrt (h / B) ^ 2 = h := by
      rw [Real.sq_sqrt (div_nonneg hh hB.le), mul_div_cancel₀ _ hB.ne']
    rw [h2] at h1
    have h3 : (Real.sqrt (h / B) * x) ^ 2 ≤ (h + h) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hs.le hx0.le) h1 2
    have h4' : x ^ 2 ≤ 4 * B * h := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hs 2)
      have h5 : Real.sqrt (h / B) ^ 2 * (4 * B * h) = (h + h) ^ 2 := by
        linear_combination 4 * h * h2
      rw [h5, ← mul_pow]
      exact h3
    exact h4'.trans (le_add_of_nonneg_right (mul_nonneg hi hh))
  · have h1 : t₀ ^ 2 < h / B := (Real.lt_sqrt ht₀.le).mp ht
    rw [lt_div_iff₀ hB, mul_comm] at h1
    have h2 : 1 ≤ 1 / (B * t₀ ^ 2) * h := by
      rw [one_div_mul_eq_div, one_le_div (by positivity)]
      exact h1.le
    exact (pow_le_one₀ hx0.le hx).trans
      (h2.trans (le_add_of_nonneg_left (mul_nonneg h4 hh)))

end CalMGFPinsker

open CalMGFPinsker in
/-- `CalMGFPinsker`, P2:L4771–4778. -/
theorem CalMGFPinsker.proof : CalMGFPinsker.Stmt := by
  intro B t₀ hB ht₀
  refine ⟨4 * B + 1 / (B * t₀ ^ 2), by positivity, ?_⟩
  intro W Y _ _ m hm X _ _ read hread μ ν _ _ η κ _ _ hkl hmgf
  have htv (a : Fin m) :
      Measurable fun w => Bg.tv ((η.map (read a)) w) ((κ.map (read a)) w) := by
    have : IsMarkovKernel (η.map (read a)) := Kernel.IsMarkovKernel.map η (hread a)
    have : IsMarkovKernel (κ.map (read a)) := Kernel.IsMarkovKernel.map κ (hread a)
    exact (ProbConditionalTV.proof W (X a) (η.map (read a)) (κ.map (read a))).1
  refine ⟨htv, ?_⟩
  -- push the outputs forward to the product of the window spaces
  let R : Y → ∀ a, X a := fun y a => read a y
  have hR : Measurable R := Measurable.of_eval hread
  have : IsMarkovKernel (η.map R) := Kernel.IsMarkovKernel.map η hR
  have : IsMarkovKernel (κ.map R) := Kernel.IsMarkovKernel.map κ hR
  have hdata : klDiv (μ ⊗ₘ η.map R) (ν ⊗ₘ κ.map R) ≤ klDiv (μ ⊗ₘ η) (ν ⊗ₘ κ) := by
    rw [Measure.compProd_map hR, Measure.compProd_map hR]
    exact klDiv_map_le _ _ (measurable_id.prodMap hR)
  have hsplit := klDiv_compProd_eq_add μ ν (η.map R) (κ.map R)
  have hμν : klDiv μ ν ≠ ∞ :=
    ne_top_of_le_ne_top hkl (le_trans (hsplit ▸ le_self_add) hdata)
  have hac : μ ≪ ν := (klDiv_ne_top_iff.mp hμν).1
  have : MeasurableSpace.CountablyGenerated (∀ a, X a) := countablyGenerated_pi_of_countable
  obtain ⟨hDm, hDint⟩ :=
    EntropyConditionalKL.proof W (∀ a, X a) μ (η.map R) (κ.map R)
  have hDle : ∫⁻ w, klDiv ((η.map R) w) ((κ.map R) w) ∂μ ≤ klDiv (μ ⊗ₘ η) (ν ⊗ₘ κ) := by
    rw [← hDint]
    exact le_trans (hsplit ▸ le_add_self) hdata
  have hDne := ne_top_of_le_ne_top hkl hDle
  have hDfin := ae_lt_top hDm hDne
  set H := (klDiv (μ ⊗ₘ η) (ν ⊗ₘ κ)).toReal with hH
  let d : Fin m → W → ℝ := fun a w =>
    (Bg.tv ((η.map (read a)) w) ((κ.map (read a)) w)).toReal
  have hd1 (a : Fin m) (w : W) : d a w ≤ 1 := by
    have : IsMarkovKernel (η.map (read a)) := Kernel.IsMarkovKernel.map η (hread a)
    have : IsMarkovKernel (κ.map (read a)) := Kernel.IsMarkovKernel.map κ (hread a)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using tv_le_one ((η.map (read a)) w) ((κ.map (read a)) w))
  have hdi (a : Fin m) : Integrable (d a) μ :=
    Integrable.of_bound (htv a).ennreal_toReal.aestronglyMeasurable 1 (.of_forall fun w => by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact hd1 a w)
  change (∑ a, ∫ w, d a w ∂μ) / m ≤ _
  set S := ∑ a, ∫ w, d a w ∂μ with hS
  have hDi : Integrable (fun w => (klDiv ((η.map R) w) ((κ.map R) w)).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hDm.aemeasurable hDne
  have hDH : ∫ w, (klDiv ((η.map R) w) ((κ.map R) w)).toReal ∂μ ≤ H := by
    rw [integral_toReal hDm.aemeasurable hDfin]
    exact ENNReal.toReal_mono hkl hDle
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hSm : S ≤ m := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun a (_ : a ∈ Finset.univ) =>
      integral_mono (hdi a) (integrable_const (1 : ℝ)) (hd1 a)
    simpa using h
  have hSt : ∀ t, 0 < t → t ≤ t₀ → t * S ≤ H + B * m * t ^ 2 := by
    intro t ht htt
    have hae : ∀ᵐ w ∂μ, t * ∑ a, d a w ≤
        (klDiv ((η.map R) w) ((κ.map R) w)).toReal + B * m * t ^ 2 := by
      filter_upwards [hac.ae_le hmgf, hDfin] with w hw hfin
      have hmarg (ξ : Kernel W Y) (a : Fin m) :
          ((ξ.map R) w).map (fun z => z a) = (ξ.map (read a)) w := by
        rw [Kernel.map_apply ξ hR, Kernel.map_apply ξ (hread a),
          Measure.map_map (measurable_pi_apply a) hR]
        rfl
      have h := pointwise ((η.map R) w) ((κ.map R) w) hfin.ne t (B * m * t ^ 2) (fun f hf => by
        have hF : Measurable fun z : ∀ a, X a => ∑ a, f a (z a) :=
          Finset.measurable_sum _ fun a _ => (hf a).1.comp (measurable_pi_apply a)
        rw [Kernel.map_apply κ hR, integral_map hR.aemeasurable hF.aestronglyMeasurable,
          integral_map hR.aemeasurable
            ((((hF.sub_const _).const_mul t).exp).aestronglyMeasurable)]
        exact hw f hf t ((abs_of_pos ht).le.trans htt))
      simpa only [hmarg] using h
    have h := integral_mono_ae ((integrable_finsetSum _ fun a _ => hdi a).const_mul t)
      (hDi.add (integrable_const _)) hae
    rw [integral_const_mul, integral_finsetSum _ fun a _ => hdi a,
      integral_add' hDi (integrable_const _), integral_const, probReal_univ, one_smul] at h
    exact h.trans (add_le_add hDH le_rfl)
  have hfin : S / m ≤ Real.sqrt ((4 * B + 1 / (B * t₀ ^ 2)) * (H / m)) := by
    refine optimise hB ht₀ (div_nonneg ENNReal.toReal_nonneg hm'.le)
      ((div_le_one hm').mpr hSm) fun t ht htt => ?_
    have h := div_le_div_of_nonneg_right (hSt t ht htt) hm'.le
    have e : (H + B * m * t ^ 2) / m = H / m + B * t ^ 2 := by
      field_simp
    rwa [mul_div_assoc, e] at h
  rwa [mul_div_assoc]

end SigmaModel
