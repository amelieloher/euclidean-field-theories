module

public import SigmaModel.Proofs.Gap.RatioUpgrade.Density
public import SigmaModel.Proofs.Gap.RatioUpgrade.Variation

/-! The separated test expectations for GapRatioUpgrade, P2:L6040–6046. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.GapRatioUpgrade

open Gap

noncomputable section

variable {X : Type} [MeasurableSpace X] {v : VertexLaw X} {C : ℝ}

def ringTest (S Y : v.Sites) (q : v.Array) (z : Y → X) : ℝ :=
  v.conditionalDensity S Y (fill Y q z) / v.density S q

theorem ringTest_measurable (h : DensityFacts v C) {S Y : v.Sites} (hSY : Disjoint S Y)
    (q : v.Array) : Measurable (ringTest S Y q) :=
  ((h.measurable_conditional _ _ hSY).comp (measurable_fill _ _)).div_const _

theorem ringTest_pos (h : DensityFacts v C) (S Y : v.Sites) (q : v.Array) (z : Y → X) :
    0 < ringTest S Y q z := div_pos (h.cond_pos _ _ _) (h.density_pos _ _)

theorem ringTest_eq_exp (h : DensityFacts v C) {S Y : v.Sites} (hSY : Disjoint S Y)
    (q : v.Array) (z : Y → X) : ringTest S Y q z = Real.exp (v.logRatio S Y (fill Y q z)) := by
  rw [h.exp_ratio, ringTest, density_congr (q := fill Y q z) (q' := q)
    (fun x hx => by simp [fill, Finset.disjoint_left.mp hSY hx])]

theorem ringTest_mean (h : DensityFacts v C) {S Y : v.Sites} (hSY : Disjoint S Y)
    (q : v.Array) : (∫ z, ringTest S Y q z ∂marginal v.law Y) = 1 := by
  rw [← given_empty q, h.integral_marginal Y ∅ (by simp) q]
  simp_rw [ringTest, conditional_empty]
  have he (z : Y → X) :
      v.density Y (fill Y q z) *
        (v.conditionalDensity S Y (fill Y q z) / v.density S q) =
      v.conditionalDensity Y S (fill Y q z) := by
    rw [← density_congr (q := fill Y q z) (q' := q) (S := S)
      (fun x hx => by simp [fill, Finset.disjoint_left.mp hSY hx])]
    unfold VertexLaw.density VertexLaw.conditionalDensity
    rw [Finset.union_comm Y S]
    field_simp [(h.mass_pos _ _).ne']
  simp_rw [he]
  exact h.integral_conditional Y S hSY.symm q

theorem ringTest_value (S Y : v.Sites)
    (q a : v.Array) (hq : ∀ x ∈ S, a x = q x) :
    ringTest S Y q (Y.restrict a) = v.conditionalDensity S Y a / v.density S q := by
  unfold ringTest
  rw [conditional_congr (q' := a)]
  intro x hx
  by_cases hy : x ∈ Y
  · simp [fill, hy, Finset.restrict]
  · obtain hs | hy' := Finset.mem_union.mp hx
    · simp [fill, hy, ← hq x hs]
    · exact (hy hy').elim

private theorem joint_conditional (h : DensityFacts v C) (S T Y : v.Sites) (a : v.Array) :
    v.conditionalDensity (S ∪ T) Y a =
      v.conditionalDensity S (Y ∪ T) a * v.conditionalDensity T Y a := by
  unfold VertexLaw.conditionalDensity
  rw [show S ∪ T ∪ Y = S ∪ (Y ∪ T) by ac_rfl, Finset.union_comm T Y]
  field_simp [(h.mass_pos _ _).ne']

private theorem test_log_error (h : DensityFacts v C) {S T P Q : v.Sites}
    (q a : v.Array) (hq : ∀ x ∈ S ∪ T, a x = q x)
    {e₁ e₂ : ℝ}
    (h₁ : |Real.log (v.conditionalDensity S ((P ∪ Q) ∪ T) a /
        v.conditionalDensity S P a)| ≤ e₁)
    (h₂ : |Real.log (v.conditionalDensity T (P ∪ Q) a /
        v.conditionalDensity T Q a)| ≤ e₂) :
    |Real.log ((v.conditionalDensity (S ∪ T) (P ∪ Q) a /
        (v.density S q * v.density T q)) /
      (ringTest S P q (P.restrict a) * ringTest T Q q (Q.restrict a)))| ≤ e₁+e₂ := by
  rw [ringTest_value S P q a (fun x hx => hq x (Finset.mem_union_left _ hx)),
    ringTest_value T Q q a (fun x hx => hq x (Finset.mem_union_right _ hx)),
    joint_conditional h S T (P ∪ Q)]
  have he :
      (v.conditionalDensity S (P ∪ Q ∪ T) a * v.conditionalDensity T (P ∪ Q) a /
        (v.density S q * v.density T q)) /
        (v.conditionalDensity S P a / v.density S q *
          (v.conditionalDensity T Q a / v.density T q)) =
      (v.conditionalDensity S (P ∪ Q ∪ T) a / v.conditionalDensity S P a) *
        (v.conditionalDensity T (P ∪ Q) a / v.conditionalDensity T Q a) := by
    field_simp [(h.cond_pos _ _ _).ne', (h.density_pos _ _).ne']
  rw [he, Real.log_mul (div_pos (h.cond_pos _ _ _) (h.cond_pos _ _ _)).ne'
    (div_pos (h.cond_pos _ _ _) (h.cond_pos _ _ _)).ne']
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem test_product_approx (h : DensityFacts v C) {S T P Q : v.Sites}
    (hSP : Disjoint S P) (hTQ : Disjoint T Q) (hSY : Disjoint (S ∪ T) (P ∪ Q))
    (q : v.Array) {e₁ e₂ B₁ B₂ δ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hδ : 0 ≤ δ)
    (hP : ∀ z, ringTest S P q z ≤ B₁) (hQ : ∀ z, ringTest T Q q z ≤ B₂)
    (htv : jointTV v.law P Q ≤ ENNReal.ofReal δ)
    (h₁ : ∀ a, |Real.log (v.conditionalDensity S (P ∪ Q ∪ T) a /
        v.conditionalDensity S P a)| ≤ e₁)
    (h₂ : ∀ a, |Real.log (v.conditionalDensity T (P ∪ Q) a /
        v.conditionalDensity T Q a)| ≤ e₂) :
    ∃ m : ℝ, |m - 1| ≤ B₁*B₂*δ ∧
      Real.exp (-(e₁+e₂))*m ≤ Real.exp (v.logRatio S T q) ∧
      Real.exp (v.logRatio S T q) ≤ Real.exp (e₁+e₂)*m := by
  have : IsProbabilityMeasure v.law := h.law_prob
  let Y := P ∪ Q
  let f := ringTest S P q
  let g := ringTest T Q q
  let H (a : v.Array) := f (P.restrict a) * g (Q.restrict a)
  let J (z : Y → X) := v.conditionalDensity (S ∪ T) Y (fill Y q z) /
    (v.density S q * v.density T q)
  have hf := ringTest_measurable h hSP q
  have hg := ringTest_measurable h hTQ q
  have hm (U : v.Sites) : Measurable (U.restrict : v.Array → U → X) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hH : Measurable H := (hf.comp (hm P)).mul (hg.comp (hm Q))
  have hJ : Measurable J :=
    ((h.measurable_conditional _ _ hSY).comp (measurable_fill _ _)).div_const _
  have hH₀ (a : v.Array) : 0 < H a :=
    mul_pos (ringTest_pos h _ _ _ _) (ringTest_pos h _ _ _ _)
  have hJ₀ (z : Y → X) : 0 < J z :=
    div_pos (h.cond_pos _ _ _) (mul_pos (h.density_pos _ _) (h.density_pos _ _))
  have hJ_bound (z : Y → X) :
      J z ≤ Real.exp (C*(S ∪ T).card) / (v.density S q * v.density T q) :=
    div_le_div_of_nonneg_right (h.cond_bound _ _ hSY _)
      (mul_pos (h.density_pos S q) (h.density_pos T q)).le
  have hJ_mean : (∫ a, J (Y.restrict a) ∂v.law) = Real.exp (v.logRatio S T q) := by
    rw [← integral_map (hm Y).aemeasurable hJ.aestronglyMeasurable]
    change (∫ z, J z ∂marginal v.law Y) = _
    have he (z : Y → X) :
        J z = Real.exp (v.logRatio S T q) * ringTest (S ∪ T) Y q z := by
      unfold J ringTest
      have hpos := div_pos (h.density_pos (S ∪ T) q)
        (mul_pos (h.density_pos S q) (h.density_pos T q))
      rw [VertexLaw.logRatio, Real.exp_log hpos]
      field_simp [(h.density_pos _ _).ne']
    simp_rw [he]
    rw [integral_const_mul, ringTest_mean h hSY q, mul_one]
  have htest (a : v.Array) :
      Real.exp (-(e₁+e₂))*H a ≤ J (Y.restrict a) ∧
        J (Y.restrict a) ≤ Real.exp (e₁+e₂)*H a := by
    let b := fill Y q (Y.restrict a)
    have hb (x) (hx : x ∈ S ∪ T) : b x = q x := by
      have hn : x ∉ Y := Finset.disjoint_left.mp hSY hx
      simp [b, fill, hn]
    have hbP : P.restrict b = P.restrict a := by
      funext x
      simp [b, fill, Finset.restrict, Y, x.2]
    have hbQ : Q.restrict b = Q.restrict a := by
      funext x
      simp [b, fill, Finset.restrict, Y, x.2]
    have he := test_log_error h q b hb (h₁ b) (h₂ b)
    rw [hbP, hbQ] at he
    exact (log_ratio_bounds (hJ₀ _) (hH₀ a)).mp he
  have hHi : Integrable H v.law :=
    Integrable.of_bound hH.aestronglyMeasurable (B₁*B₂) (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_of_pos (hH₀ a)]
      exact mul_le_mul (hP _) (hQ _) (ringTest_pos h _ _ _ _).le hB₁)
  have hJi : Integrable (fun a => J (Y.restrict a)) v.law :=
    Integrable.of_bound (hJ.comp (hm Y)).aestronglyMeasurable _ (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_of_pos (hJ₀ _)]
      exact hJ_bound _)
  have : IsFiniteMeasure (marginal v.law P) := by unfold marginal; infer_instance
  have : IsFiniteMeasure (marginal v.law Q) := by unfold marginal; infer_instance
  have hfg : Measurable (fun z : (P → X) × (Q → X) => f z.1 * g z.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have htv' := abs_integral_sub_le_of_tv hfg
    (fun z => mul_nonneg (ringTest_pos h S P q z.1).le (ringTest_pos h T Q q z.2).le)
    (mul_nonneg hB₁ hB₂)
    (fun z => mul_le_mul (hP z.1) (hQ z.2) (ringTest_pos h T Q q z.2).le hB₁) hδ htv
  rw [integral_prod_mul, ringTest_mean h hSP q, ringTest_mean h hTQ q, mul_one,
    integral_map ((hm P).prodMk (hm Q)).aemeasurable
      hfg.aestronglyMeasurable] at htv'
  refine ⟨∫ a, H a ∂v.law, htv', ?_, ?_⟩
  · rw [← hJ_mean, ← integral_const_mul]
    exact integral_mono (hHi.const_mul _) hJi (fun a => (htest a).1)
  · rw [← hJ_mean, ← integral_const_mul]
    exact integral_mono hJi (hHi.const_mul _) (fun a => (htest a).2)

end

end SigmaModel.GapRatioUpgrade
