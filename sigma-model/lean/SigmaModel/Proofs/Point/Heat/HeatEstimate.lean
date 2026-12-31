module

public import SigmaModel.Proofs.Point.Heat.Multiplier
public import SigmaModel.Proofs.Point.Quadratic.Average

/-! Hilbert-space proof of the heat and gradient estimates at L7712–L7722. -/

public section

open scoped NNReal InnerProductSpace

namespace SigmaModel.PointHeatProof

open Bg.Spectrum Bg.HeatCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}
  {I V : Type} [Fintype I]

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
/-- The sum of squared norms of differences is bounded by twice the individual sums. -/
theorem sum_norm_sub_sq_le (f g : I → E) :
    ∑ i, ‖f i - g i‖ ^ 2 ≤ 2 * (∑ i, ‖f i‖ ^ 2) + 2 * (∑ i, ‖g i‖ ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := norm_sub_le (f i) (g i)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖f i‖ - ‖g i‖)]

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
/-- The corresponding estimate for addition. -/
theorem sum_norm_add_sq_le (f g : I → E) :
    ∑ i, ‖f i + g i‖ ^ 2 ≤ 2 * (∑ i, ‖f i‖ ^ 2) + 2 * (∑ i, ‖g i‖ ^ 2) := by
  simpa [sub_neg_eq_add] using sum_norm_sub_sq_le f (fun i => -g i)

private theorem average_bound (A : Finset V) (x : V) (hx : x ∈ A)
    (q : V → ℝ) {ε : ℝ} (hq : ∀ v ∈ A, 0 ≤ q v ∧ q v ≤ ε) :
    0 ≤ (∑ v ∈ A, q v) / A.card ∧ (∑ v ∈ A, q v) / A.card ≤ ε := by
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
  refine ⟨div_nonneg (Finset.sum_nonneg fun v hv => (hq v hv).1) ha.le, ?_⟩
  apply (div_le_iff₀ ha).mpr
  calc
    _ ≤ ∑ _v ∈ A, ε := Finset.sum_le_sum fun v hv => (hq v hv).2
    _ = ε * A.card := by simp [mul_comm]

private theorem heat_average_defect (hP : IsCalculus P) {t : ℝ} (ht : 0 ≤ t) (U : I → E)
    {ε : ℝ} (hU : ∑ i, ‖P (fun r => (highFilter t r : ℂ)) (U i)‖ ^ 2 ≤ ε) :
    0 ≤ (∑ i, ‖U i‖ ^ 2) -
        (∑ i, (⟪U i, P (fun r => (heatMultiplier t r : ℂ)) (U i)⟫_ℂ).re) ∧
    (∑ i, ‖U i‖ ^ 2) -
        (∑ i, (⟪U i, P (fun r => (heatMultiplier t r : ℂ)) (U i)⟫_ℂ).re) ≤ ε := by
  let m (r : ℝ≥0) := 1 - heatMultiplier t r
  have hm : IsSymbol (fun r => (m r : ℂ)) := by
    simpa [m] using symbolSub (symbolConst (1 : ℂ)) (heatMultiplier_symbol ht)
  have he (i : I) : (⟪U i, P (fun r => (m r : ℂ)) (U i)⟫_ℂ).re =
      ‖U i‖ ^ 2 - (⟪U i, P (fun r => (heatMultiplier t r : ℂ)) (U i)⟫_ℂ).re := by
    simp only [m, Complex.ofReal_sub, Complex.ofReal_one]
    rw [calculusSub hP (symbolConst _) (heatMultiplier_symbol ht), hP.one]
    simp [inner_sub_right, ← Complex.ofReal_pow]
  rw [← Finset.sum_sub_distrib]
  simp_rw [← he]
  refine ⟨Finset.sum_nonneg fun i _ => pairing_nonneg hP hm
    (fun r => (heatMultiplier_defect ht r).1) _, ?_⟩
  exact (Finset.sum_le_sum fun i _ => pairing_le_square hP hm (highFilter_symbol t)
    (fun r => (heatMultiplier_defect ht r).2) (U i)).trans hU

/-- The heat pairing is within five comparison budgets of one. -/
theorem heat_pairing_bound (hP : IsCalculus P) {t : ℝ} (ht : 0 ≤ t)
    (A : Finset V) (x y : V) (hx : x ∈ A) (hy : y ∈ A)
    (X : V → I → E)
    (hdiag : ∀ v ∈ A, (∑ i, (⟪X v i, P (fun r => (heatMultiplier t r : ℂ))
      (X v i)⟫_ℂ).re) = ∑ i, (⟪X x i, P (fun r => (heatMultiplier t r : ℂ)) (X x i)⟫_ℂ).re)
    {ε : ℝ} :
    let U := fun i => (((A.card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ v ∈ A, X v i
    |(∑ i, ‖U i‖ ^ 2) - 1| ≤ ε →
    (∀ v ∈ A, ∑ i, ‖P (fun r => (lowFilter t r : ℂ)) (X v i - U i)‖ ^ 2 ≤ ε) →
    (∑ i, ‖P (fun r => (highFilter t r : ℂ)) (U i)‖ ^ 2 ≤ ε) →
    |(∑ i, (⟪X x i, P (fun r => (heatMultiplier t r : ℂ)) (X y i)⟫_ℂ).re) - 1| ≤ 5 * ε := by
  intro U hn hl hh
  let W := P (fun r => (heatMultiplier t r : ℂ))
  let K := P (fun r => (lowFilter t r : ℂ))
  have hm := heatMultiplier_symbol ht
  have hK := lowFilter_symbol ht
  have hq (z : I → E) : 0 ≤ ∑ i, (⟪z i, W (z i)⟫_ℂ).re ∧
      ∑ i, (⟪z i, W (z i)⟫_ℂ).re ≤ ∑ i, ‖K (z i)‖ ^ 2 :=
    ⟨Finset.sum_nonneg fun i _ => pairing_nonneg hP hm (heatMultiplier_nonneg t) _,
      Finset.sum_le_sum fun i _ => pairing_le_square hP hm hK (heatMultiplier_le_low ht) _⟩
  obtain ⟨ha, hb⟩ := PointQuadraticAverage.proof V I E A x y hx hy X W
    (real_pairing_symm hP hm) hdiag
  have hav := average_bound A x hx (fun v => ∑ i, (⟪X v i - U i, W (X v i - U i)⟫_ℂ).re)
    (fun v hv => ⟨(hq _).1, (hq _).2.trans (hl v hv)⟩)
  have hdiff : (∑ i, ‖K (X x i - X y i)‖ ^ 2) ≤ 4 * ε := by
    have hs := sum_norm_sub_sq_le (fun i => K (X x i - U i)) (fun i => K (X y i - U i))
    simp only [← map_sub, sub_sub_sub_cancel_right] at hs
    linarith [hl x hx, hl y hy]
  have hc := hq (fun i => X x i - X y i)
  have hmU := heat_average_defect hP ht U hh
  change |(∑ i, (⟪X x i, W (X y i)⟫_ℂ).re) - 1| ≤ _
  rw [abs_le] at hn ⊢
  constructor <;> linarith [hav.1, hav.2, hc.1, hc.2, hmU.1, hmU.2, hdiff,
    hn.1, hn.2]

/-- The energy pairing is bounded by the two comparison budgets at a point. -/
theorem energy_pairing_bound (hP : IsCalculus P) {t : ℝ} (ht : 0 ≤ t)
    (X U : I → E) {ε : ℝ}
    (hl : ∑ i, ‖P (fun r => (lowFilter t r : ℂ)) (X i - U i)‖ ^ 2 ≤ ε)
    (hh : ∑ i, ‖P (fun r => (highFilter t r : ℂ)) (U i)‖ ^ 2 ≤ ε) :
    (∑ i, (⟪X i, P (fun r => (energyMultiplier t r : ℂ)) (X i)⟫_ℂ).re) ≤ 4 * ε := by
  let m (r : ℝ≥0) := (energyMultiplier t r).sqrt
  have hm : IsSymbol (fun r => (m r : ℂ)) := by
    have hmeas : Measurable (energyMultiplier t) := by
      simpa [Function.comp_def] using Complex.measurable_re.comp (energyMultiplier_symbol ht).1
    apply realSymbol hmeas.sqrt 1
    intro r
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have h : energyMultiplier t r ≤ 1 := (energyMultiplier_le_high ht r).trans
      (by rw [highFilter_sq ht]; exact min_le_left ..)
    simpa [m] using h
  have he (f : E) : (⟪f, P (fun r => (energyMultiplier t r : ℂ)) f⟫_ℂ).re =
      ‖P (fun r => (m r : ℂ)) f‖ ^ 2 := by
    rw [← square_pairing hP hm]
    have heq : (fun r => (energyMultiplier t r : ℂ)) =
        fun r => ((m r ^ 2 : ℝ) : ℂ) := by
      funext r
      simp only [m, Real.sq_sqrt (energyMultiplier_nonneg ht r)]
    rw [heq]
  have ha : ∑ i, ‖P (fun r => (m r : ℂ)) (X i - U i)‖ ^ 2 ≤ ε := by
    simp_rw [← he]
    exact (Finset.sum_le_sum fun i _ => pairing_le_square hP (energyMultiplier_symbol ht)
      (lowFilter_symbol ht) (energyMultiplier_le_low ht) (X i - U i)).trans hl
  have hb : ∑ i, ‖P (fun r => (m r : ℂ)) (U i)‖ ^ 2 ≤ ε := by
    simp_rw [← he]
    exact (Finset.sum_le_sum fun i _ => pairing_le_square hP (energyMultiplier_symbol ht)
      (highFilter_symbol t) (energyMultiplier_le_high ht) (U i)).trans hh
  have hs := sum_norm_add_sq_le (fun i => P (fun r => (m r : ℂ)) (X i - U i))
    (fun i => P (fun r => (m r : ℂ)) (U i))
  simp only [← map_add, sub_add_cancel] at hs
  simp_rw [he]
  linarith

end SigmaModel.PointHeatProof
