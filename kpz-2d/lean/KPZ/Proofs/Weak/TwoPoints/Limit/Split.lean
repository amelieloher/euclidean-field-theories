module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Paper 1, Remark 6.7: cutting `σ ∈ (1, 1+δ]` off the integral over `σ > 1`

An abstract splitting lemma, used both on the torus and on the plane. Let `k(p, σ)` be jointly
measurable with `|k(p, σ)| ≤ C W(p) σ⁻²` for `σ ≥ 1 + δ` and
`∫ Q(p) ∫_{(1, 1+δ]} |k(p, σ)| dσ dp ≤ E < ∞`, where `Q ≥ 0` and `Q W` is integrable. Then for every
bounded measurable `g` (`|g| ≤ M`):
`∫ Q (∫_{σ>1} k) g = ∫ Q (∫_{(1,1+δ]} k) g + ∫ Q (∫_{σ>1+δ} k) g`, both terms integrable, and the
first is at most `M E` in absolute value.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Weak.TwoPoints.LimitAux

/-- `σ ↦ σ⁻²` is integrable on `(c, ∞)` for `c > 0`. -/
theorem integrableOn_inv_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun σ : ℝ => (σ ^ 2)⁻¹) (Ioi c) := by
  have h := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hc
  refine h.congr_fun (fun σ hσ => ?_) measurableSet_Ioi
  change σ ^ (-(2 : ℝ)) = (σ ^ 2)⁻¹
  rw [Real.rpow_neg (hc.trans hσ).le, Real.rpow_two]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **The splitting lemma.** -/
theorem split_near_far {k : α → ℝ → ℝ} (hk : StronglyMeasurable (Function.uncurry k))
    {Q W g : α → ℝ} (hQm : Measurable Q) (hQ : ∀ p, 0 ≤ Q p) (hgm : Measurable g)
    {M : ℝ} (hM : 0 ≤ M) (hg : ∀ p, |g p| ≤ M)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hW : ∀ p, 0 ≤ W p)
    (hfar : ∀ p σ, 1 + δ ≤ σ → |k p σ| ≤ C * W p * (σ ^ 2)⁻¹)
    (hQW : Integrable (fun p => Q p * W p) μ)
    {E : ℝ≥0∞} (hE : E ≠ ⊤)
    (hnear : ∫⁻ p, ENNReal.ofReal (Q p) * (∫⁻ σ in Ioc 1 (1 + δ), ‖k p σ‖ₑ) ∂μ ≤ E) :
    Integrable (fun p => Q p * (∫ σ in Ioi 1, k p σ) * g p) μ ∧
    Integrable (fun p => Q p * (∫ σ in Ioi (1 + δ), k p σ) * g p) μ ∧
    (∫ p, Q p * (∫ σ in Ioi 1, k p σ) * g p ∂μ) =
      (∫ p, Q p * (∫ σ in Ioc 1 (1 + δ), k p σ) * g p ∂μ) +
        ∫ p, Q p * (∫ σ in Ioi (1 + δ), k p σ) * g p ∂μ ∧
    |∫ p, Q p * (∫ σ in Ioc 1 (1 + δ), k p σ) * g p ∂μ| ≤ M * E.toReal := by
  set N := fun p => ∫ σ in Ioc 1 (1 + δ), k p σ with hNdef
  set A := fun p => ∫ σ in Ioi (1 + δ), k p σ with hAdef
  set B := ∫ σ in Ioi (1 + δ), (σ ^ 2)⁻¹ with hBdef
  have hδ1 : 0 < 1 + δ := by linarith
  have hint := integrableOn_inv_sq hδ1
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun σ _ => by positivity
  have hsec (p : α) : StronglyMeasurable (k p) := hk.of_uncurry_left
  have hbd (p : α) : ∀ σ ∈ Ioi (1 + δ), ‖k p σ‖ ≤ C * W p * (σ ^ 2)⁻¹ := fun σ hσ => by
    rw [Real.norm_eq_abs]
    exact hfar p σ (le_of_lt hσ)
  have hfarI (p : α) : IntegrableOn (k p) (Ioi (1 + δ)) :=
    (hint.const_mul (C * W p)).mono' (hsec p).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi (hbd p))
  have hA (p : α) : |A p| ≤ C * W p * B := by
    rw [← Real.norm_eq_abs, hBdef, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hint.const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi (hbd p))
  have hAm : StronglyMeasurable A := hk.integral_prod_right'
  have hNm : StronglyMeasurable N := hk.integral_prod_right'
  have hQ' := hQm.stronglyMeasurable
  have hg' := hgm.stronglyMeasurable
  -- the far term is dominated
  have hAI : Integrable (fun p => Q p * A p * g p) μ := by
    refine (hQW.mul_const (C * B * M)).mono' ((hQ'.mul hAm).mul hg').aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hQ p)]
    have hW0 := hW p
    calc Q p * |A p| * |g p| ≤ Q p * (C * W p * B) * M := by
          have h1 := hA p
          have h2 := hg p
          have h3 : 0 ≤ Q p * (C * W p * B) := by
            have := hQ p
            positivity
          have hQp := hQ p
          calc Q p * |A p| * |g p| ≤ Q p * (C * W p * B) * |g p| := by gcongr
            _ ≤ Q p * (C * W p * B) * M := mul_le_mul_of_nonneg_left h2 h3
      _ = Q p * W p * (C * B * M) := by ring
  -- the near term
  have hlin : ∫⁻ p, ‖Q p * N p * g p‖ₑ ∂μ ≤ E * ENNReal.ofReal M := by
    have hpt (p : α) : ‖Q p * N p * g p‖ₑ ≤
        ENNReal.ofReal (Q p) * (∫⁻ σ in Ioc 1 (1 + δ), ‖k p σ‖ₑ) * ENNReal.ofReal M := by
      rw [enorm_mul, enorm_mul, Real.enorm_eq_ofReal (hQ p)]
      gcongr
      · exact enorm_integral_le_lintegral_enorm _
      · rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hg p)
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    gcongr
  have hNI : Integrable (fun p => Q p * N p * g p) μ :=
    ⟨((hQ'.mul hNm).mul hg').aestronglyMeasurable,
      lt_of_le_of_lt hlin (ENNReal.mul_lt_top hE.lt_top ENNReal.ofReal_lt_top)⟩
  have hNbound : |∫ p, Q p * N p * g p ∂μ| ≤ M * E.toReal := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_lintegral_norm _).trans ?_
    simp_rw [ofReal_norm]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hE ENNReal.ofReal_ne_top) hlin).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, mul_comm]
  -- the splitting, almost everywhere
  have hmeasL : Measurable (fun p => ENNReal.ofReal (Q p) * ∫⁻ σ in Ioc 1 (1 + δ), ‖k p σ‖ₑ) :=
    hQm.ennreal_ofReal.mul (hk.measurable.enorm.lintegral_prod_right')
  have hfin := ae_lt_top (μ := μ) hmeasL (ne_top_of_le_ne_top hE hnear)
  have hae : ∀ᵐ p ∂μ, Q p * (∫ σ in Ioi 1, k p σ) * g p = Q p * N p * g p + Q p * A p * g p := by
    filter_upwards [hfin] with p hp
    by_cases hQ0 : Q p = 0
    · simp only [hQ0, zero_mul, add_zero]
    · have hpos : ENNReal.ofReal (Q p) ≠ 0 := by
        rw [Ne, ENNReal.ofReal_eq_zero, not_le]
        exact lt_of_le_of_ne (hQ p) (Ne.symm hQ0)
      have hlt : (∫⁻ σ in Ioc 1 (1 + δ), ‖k p σ‖ₑ) < ⊤ := by
        rcases ENNReal.mul_lt_top_iff.1 hp with h | h | h
        · exact h.2
        · exact absurd h hpos
        · rw [h]
          exact ENNReal.zero_lt_top
      have hIoc : IntegrableOn (k p) (Ioc 1 (1 + δ)) :=
        ⟨(hsec p).aestronglyMeasurable, hlt⟩
      rw [← Ioc_union_Ioi_eq_Ioi (by linarith : (1 : ℝ) ≤ 1 + δ),
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc (hfarI p)]
      ring
  refine ⟨(hNI.add hAI).congr (hae.mono fun p hp => hp.symm), hAI, ?_, hNbound⟩
  rw [integral_congr_ae hae, integral_add hNI hAI]

end KPZ.Weak.TwoPoints.LimitAux
