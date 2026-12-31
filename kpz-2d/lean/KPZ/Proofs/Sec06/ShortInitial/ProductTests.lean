module

public import KPZ.Proofs.Sec06.ShortInitial.Coefficients
import KPZ.Proofs.Sec06.ShortInitial.FreeRatio

/-! Product test algebra and the two cancellation conditions of Theorem 6.4. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.ShortInitial

public theorem split_product {M : Type*} [CommMonoid M] (a : ObservationShape) (s : ℕ)
    (F : Fin (augmented a s).positions → M) :
    (∏ i, F i) = (∏ i, F (extra a s i)) * ∏ i, F (retained a s i) := by
  rw [← Equiv.prod_comp (finCongr (augmented_positions a s).symm) F, Fin.prod_univ_add]
  rfl

public theorem split_index (a : ObservationShape) (s : ℕ)
    (P : Fin (augmented a s).positions → Prop)
    (h₁ : ∀ i, P (extra a s i)) (h₂ : ∀ i, P (retained a s i)) : ∀ i, P i := by
  intro i
  obtain ⟨j, rfl⟩ := (finCongr (augmented_positions a s).symm).surjective i
  cases j using Fin.addCases with
  | left j => exact h₁ j
  | right j => exact h₂ j

variable {l : ℝ≥0∞} {T : ℝ}

public theorem ratio_centered (hl : 1 ≤ l) (hT : T ∈ Icc 0 1) :
    (∫ x, ratio l T x - 1 ∂observationFreeLaw T 0) = 0 := by
  let _ := free_probability hT 0
  let _ := free_probability hT 1
  have hi : Integrable (ratio l T) (observationFreeLaw T 0) := by
    refine Integrable.of_bound (ratio_measurable l T).aestronglyMeasurable 2
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (ratio_pos_le_two hl T x).1]
    exact (ratio_pos_le_two hl T x).2
  have he := free_change hl hT (f := fun _ => 1) measurable_const
    (fun _ _ _ => rfl) (fun _ => by simp)
  simp only [mul_one, integral_const, probReal_univ, one_smul] at he
  rw [integral_sub hi (integrable_const _), he, integral_const, probReal_univ, one_smul, sub_self]

public theorem signed_bounded {n : ℕ} (ν : PositionMeasures n)
    {f : (Fin n → Plane) → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ X, |f X| ≤ M) :
    ν.Integrable f := by
  rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
  exact Integrable.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le (hb X))

public theorem assemble_integral (a : ObservationShape) (k : ℕ) (hl : 1 ≤ l) (T : ℝ)
    (ν : ∀ s, PositionMeasures (augmented a s).positions)
    {f : (Fin a.positions → Plane) → ℝ} (hf : Measurable f) {M : ℝ} (hb : ∀ X, |f X| ≤ M) :
    integrateSigned (assemble a k l T ν) f =
      ∑ s ∈ terms a k, scalar a k s *
        integrateSigned (ν s) (fun X => weight a s l T X * f (forget a s X)) := by
  unfold assemble integrateSigned
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun _ _ => signed_bounded _ hf hb)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
  exact congrArg (scalar a k s * ·) ((marginal_spec a s hl T (ν s)).1 f hf ⟨M, hb⟩)

private theorem cancel_scaled {b : ObservationShape} {j : ℕ} {ν : PositionMeasures b.positions}
    (h : ∀ f : Fin b.positions → Plane → ℝ,
      (∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, |f i x| ≤ 1) →
      ∀ J : Finset (Fin b.positions),
      (∀ i ∈ J, ∫ x, f i x ∂observationFreeLaw T (b.group i) = 0) →
      (2*j < J.card + b.firstPower + b.secondPower ∨
        j < (if 0 < b.firstPower then 1 else 0) + (if 0 < b.secondPower then 1 else 0)) →
      integrateSigned ν (fun X => ∏ i, f i (X i)) = 0)
    (g : Fin b.positions → Plane → ℝ)
    (hg : ∀ i, Measurable (g i) ∧ IsPeriodic l (g i) ∧ ∀ x, |g i x| ≤ 2)
    (J : Finset (Fin b.positions))
    (hc : ∀ i ∈ J, ∫ x, g i x ∂observationFreeLaw T (b.group i) = 0)
    (hn : 2*j < J.card + b.firstPower + b.secondPower ∨
        j < (if 0 < b.firstPower then 1 else 0) + (if 0 < b.secondPower then 1 else 0)) :
    integrateSigned ν (fun X => ∏ i, g i (X i)) = 0 := by
  have hh := h (fun i x => (2 : ℝ)⁻¹ * g i x) (fun i =>
    ⟨measurable_const.mul (hg i).1, fun β hβ x => by simp only [(hg i).2.1 β hβ x],
      fun x => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
                  linarith only [(hg i).2.2 x]⟩) J
    (fun i hi => by rw [integral_const_mul, hc i hi, mul_zero]) hn
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  have he : integrateSigned ν (fun X => (2 : ℝ)⁻¹ ^ b.positions * ∏ i, g i (X i)) =
      (2 : ℝ)⁻¹ ^ b.positions * integrateSigned ν (fun X => ∏ i, g i (X i)) :=
    VectorMeasure.integral_fun_smul ν (ContinuousLinearMap.mul ℝ ℝ) ((2 : ℝ)⁻¹ ^ b.positions)
      (fun X => ∏ i, g i (X i))
  exact (mul_eq_zero.mp (he.symm.trans hh)).resolve_left (by positivity)

public theorem assemble_cancel (a : ObservationShape) (k j : ℕ) (hl : 1 ≤ l) (hT : T ∈ Icc 0 1)
    (ν : ∀ s, PositionMeasures (augmented a s).positions)
    (h : ∀ s ∈ terms a k, ∀ f : Fin (augmented a s).positions → Plane → ℝ,
      (∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, |f i x| ≤ 1) →
      ∀ J : Finset (Fin (augmented a s).positions),
      (∀ i ∈ J, ∫ x, f i x ∂observationFreeLaw T ((augmented a s).group i) = 0) →
      (2*j < J.card + a.firstPower + a.secondPower ∨
        j < (if 0 < a.firstPower then 1 else 0) + (if 0 < a.secondPower then 1 else 0)) →
      integrateSigned (ν s) (fun X => ∏ i, f i (X i)) = 0)
    (f : Fin a.positions → Plane → ℝ)
    (hf : ∀ i, Measurable (f i) ∧ IsPeriodic l (f i) ∧ ∀ x, |f i x| ≤ 1)
    (J : Finset (Fin a.positions))
    (hc : ∀ i ∈ J, ∫ x, f i x ∂observationFreeLaw T (a.group i) = 0)
    (hn : 2*j < J.card + a.firstPower + a.secondPower ∨
        j < (if 0 < a.firstPower then 1 else 0) + (if 0 < a.secondPower then 1 else 0)) :
    integrateSigned (assemble a k l T ν) (fun X => ∏ i, f i (X i)) = 0 := by
  have hm : Measurable (fun X : Fin a.positions → Plane => ∏ i, f i (X i)) :=
    Finset.measurable_prod _ fun i _ => (hf i).1.comp (measurable_pi_apply i)
  have hb (X : Fin a.positions → Plane) : |∏ i, f i (X i)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => (hf i).2.2 _
  rw [assemble_integral a k hl T ν hm hb]
  refine Finset.sum_eq_zero fun s hs => mul_eq_zero_of_right _ ?_
  let G (i : Fin a.positions) (x : Plane) :=
    (if a.group i = 1 then ratio l T x else 1) * f i x
  let g (i : Fin (augmented a s).positions) :=
    Fin.append (fun _ : Fin s => fun x => ratio l T x - 1) G
      (finCongr (augmented_positions a s) i)
  have ge (i : Fin s) : g (extra a s i) = fun x => ratio l T x - 1 := by
    change Fin.append _ G ((finCongr (augmented_positions a s))
      ((finCongr (augmented_positions a s)).symm (Fin.castAdd a.positions i))) = _
    rw [Equiv.apply_symm_apply, Fin.append_left]
  have gr (i : Fin a.positions) : g (retained a s i) = G i := by
    change Fin.append _ G ((finCongr (augmented_positions a s))
      ((finCongr (augmented_positions a s)).symm (Fin.natAdd s i))) = _
    rw [Equiv.apply_symm_apply, Fin.append_right]
  have heq : (fun X => weight a s l T X * ∏ i, f i (forget a s X i)) =
      (fun X => ∏ i, g i (X i)) := by
    funext X
    rw [split_product a s]
    simp only [ge, gr, G, Finset.prod_mul_distrib, weight, forget, Function.comp_apply]
    ac_rfl
  rw [heq]
  apply cancel_scaled (b := augmented a s) (j := j) (h s hs) g _ (J.map (retained a s))
  · intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
    rw [gr, retained_group]
    by_cases h₁ : a.group r = 1
    · simp only [G, h₁, ↓reduceIte]
      rw [free_change hl hT (hf r).1 (hf r).2.1 (hf r).2.2, ← h₁]
      exact hc r hr
    · simpa only [G, ite_eq_right h₁, one_mul] using hc r hr
  · rw [Finset.card_map]
    exact hn
  · apply split_index a s
    · intro i
      rw [ge]
      refine ⟨(ratio_measurable l T).sub_const 1, fun β hβ x => by simp only [ratio_periodic hl hT β hβ x],
        fun x => ?_⟩
      obtain ⟨hp, hu⟩ := ratio_pos_le_two hl T x
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro i
      rw [gr]
      by_cases h₁ : a.group i = 1
      · simp only [G, ite_eq_left h₁]
        refine ⟨(ratio_measurable l T).mul (hf i).1, fun β hβ x => by
          simp only [ratio_periodic hl hT β hβ x, (hf i).2.1 β hβ x], fun x => ?_⟩
        obtain ⟨hp, hu⟩ := ratio_pos_le_two hl T x
        rw [abs_mul, abs_of_pos hp]
        exact (mul_le_of_le_one_right hp.le ((hf i).2.2 x)).trans hu
      · simp only [G, ite_eq_right h₁, one_mul]
        exact ⟨(hf i).1, (hf i).2.1, fun x => ((hf i).2.2 x).trans (by norm_num)⟩

end KPZ.ShortInitial
