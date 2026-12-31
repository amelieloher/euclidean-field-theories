module

public import SigmaModel.Statements.Point.Printed
public import SigmaModel.Proofs.Point.Early.Closed.PointEarlyDerivative
public import SigmaModel.Proofs.Point.Early.Scales
public import SigmaModel.Proofs.Point.Limit.Closed.PointCorrelationLimit
public import SigmaModel.Proofs.Point.Axial.RelativePlane
public import SigmaModel.Proofs.Bg.Oper.HeatTime.HeatTime
public import SigmaModel.Proofs.Model.Closable.ModelClosable

/-! The time derivative of the correlations in every law of t.slow (L7769–L7779): the torus bound is
uniform in the side and passes to the plane as a Lipschitz bound on `[s/2, s]`. -/

public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal NNReal

namespace SigmaModel.PointPrinted

open PointEarlyTools

theorem closed_model {n : ℕ} (hn : 3 ≤ n) {a β : ℝ} (hβ : 0 < β) {R : ℕ}
    {μ : Measure (Config (Site R R) n)} (hμ : IsModelLaw n a β R μ) :
    Bg.Spectrum.IsClosedGraph (gradGraph μ) := by
  cases hμ with
  | torus R h3 hR => exact (ModelClosable.proof.1 n hn β hβ).1 R R h3 h3
  | plane μ h => exact ModelClosable.proof.2 n hn β hβ μ h

theorem corr_derivative {ι : Type} [MeasurableSpace ι] {n l : ℕ}
    {μ : Measure (Config ι n)} [IsFiniteMeasure μ]
    (hcl : Bg.Spectrum.IsClosedGraph (gradGraph μ)) (x y : ι) {s : ℝ} (hs : 0 < s) :
    ∃ f g : (Fin l → Fin n) → FormL2 μ,
      (∀ i, WithLp.toLp 2 (heat μ (s / 2) (harmonicL2 μ l x i), f i) ∈ gradGraph μ) ∧
      (∀ i, WithLp.toLp 2 (heat μ (s / 2) (harmonicL2 μ l y i), g i) ∈ gradGraph μ) ∧
      HasDerivAt (fun t => corrHarmonic μ l t x y) (∑ i, (-⟪f i, g i⟫_ℂ).re) s := by
  obtain ⟨P, hP, _, hheat⟩ := ModelHeatCalculus.proof μ hcl
  have hex (z : ι) (i : Fin l → Fin n) : ∃ d : FormL2 μ,
      WithLp.toLp 2 (heat μ (s / 2) (harmonicL2 μ l z i), d) ∈ gradGraph μ := by
    obtain ⟨d, hd, _⟩ := Bg.SpectrumSmoothing.proof _ _ _ P hP (s / 2) (harmonicL2 μ l z i)
      (by positivity)
    exact ⟨d, by rw [hheat]; exact hd⟩
  choose f hf using hex x
  choose g hg using hex y
  refine ⟨f, g, hf, hg, ?_⟩
  have hd (i : Fin l → Fin n) : HasDerivAt
      (fun t => (⟪harmonicL2 μ l x i, heat μ t (harmonicL2 μ l y i)⟫_ℂ).re)
      (-⟪f i, g i⟫_ℂ).re s := by
    have h := Bg.SpectrumCorrelationDerivative.proof _ _ _ P hP s
      (harmonicL2 μ l x i) (harmonicL2 μ l y i) (f i) (g i) hs
      (by rw [← hheat]; exact hf i) (by rw [← hheat]; exact hg i)
    have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
    simpa only [Function.comp_def, Complex.reCLM_apply, ← hheat] using hreal
  convert (HasDerivAt.sum (u := Finset.univ) fun i _ => hd i) using 1
  funext t
  simp only [corrHarmonic, Finset.sum_apply]

/-- A left Lipschitz bound controls the derivative. -/
theorem deriv_le_left {F : ℝ → ℝ} {v s G : ℝ} (hs : 0 < s) (hv : HasDerivAt F v s)
    (h : ∀ t ∈ Set.Ico (s / 2) s, |F t - F s| ≤ G * (s - t)) : |v| ≤ G := by
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hv).mono_left
    (nhdsWithin_mono s (fun t (ht : t ∈ Set.Iio s) => ne_of_lt ht))
  refine le_of_tendsto hslope.abs ?_
  filter_upwards [Ico_mem_nhdsLT (show s / 2 < s by linarith)] with t ht
  have hst : 0 < s - t := sub_pos.mpr ht.2
  rw [slope_def_field, abs_div, abs_sub_comm t s, abs_of_pos hst, div_le_iff₀ hst]
  exact h t ht

/-- The derivative bound of l.point.early (L7775–L7779) in every law of Theorem E. -/
theorem derivative_model : ∀ (n : ℕ), 3 ≤ n → ∀ (a : ℝ), 0 < a → ∀ (l : ℕ), 1 ≤ l →
    ∃ C B₀ : ℝ, 0 < C ∧ 1 ≤ B₀ ∧
    ∀ (β s B : ℝ), 0 < s → IsRemaining n β (pointLength β s) B → B₀ ≤ B →
    ∀ (R : ℕ) (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ],
      IsModelLaw n a β R μ → ∀ (x y : Site R R) (v : ℝ),
      HasDerivAt (fun τ => corrHarmonic μ l τ x y) v s →
        |v| ≤ C * pointGradientScale n l β (pointLength β s) B ^ 2 *
          Real.exp (-(siteDist x y : ℝ) / pointLength β s) := by
  intro n hn a ha l hl
  obtain ⟨C, B₀, hC, hB₀, hD⟩ := PointEarlyDerivative.proof n hn a ha l hl
  let p := harmonicExponent n l
  let A := (n : ℝ) ^ (p - 1) * (2 : ℝ) ^ (p + 1)
  have hp : 0 ≤ p - 1 := exponent_sub_one_nonneg hn hl
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hn' hp)
    (Real.one_le_rpow (by norm_num) (by linarith))
  refine ⟨C * A, B₀, by positivity, hB₀, ?_⟩
  intro β s B hs hB hBB R μ _ hμ
  have hβ : 0 < β := (zero_lt_one.trans_le (hB₀.trans hBB)).trans_le (hB.le hn)
  cases hμ with
  | torus R h3 hR =>
    intro x y v hv
    obtain ⟨w, hw, hwb⟩ := hD β s B hs hB hBB R h3 hR x y
    rw [hv.unique hw]
    refine hwb.trans ?_
    gcongr
    exact le_mul_of_one_le_right hC.le hA
  | plane μ h =>
    intro x y v hv
    let r := pointLength β s
    let G := C * A * pointGradientScale n l β r B ^ 2 * Real.exp (-(siteDist x y : ℝ) / r)
    have hr0 : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
    refine deriv_le_left hs hv fun t ht => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (a * rBeta n β)
    have ht0 : 0 < t := (half_pos hs).trans_le ht.1
    refine le_of_tendsto (((PointCorrelationLimit.proof n hn β hβ μ h l x y t ht0.le).sub
      (PointCorrelationLimit.proof n hn β hβ μ h l x y s hs.le)).abs) ?_
    filter_upwards [eventually_ge_atTop N, PointRelativePlane.eventually_siteDist x y]
      with R hR hd
    have hside : a * rBeta n β ≤ (R + 3 : ℕ) :=
      hN.trans (by exact_mod_cast (show N ≤ R + 3 by omega))
    have key : ∀ u ∈ Set.Icc t s, ∃ w, HasDerivWithinAt (fun τ => corrHarmonic
        (torusLaw β (R + 3) (R + 3) n) l τ (toTorus (R + 3) x) (toTorus (R + 3) y)) w
        (Set.Icc t s) u ∧ ‖w‖ ≤ G := by
      intro u hu
      have hu0 : 0 < u := ht0.trans_le hu.1
      let q := pointLength β u
      have hq : 1 ≤ q := le_max_left _ _
      have hq0 : 0 < q := zero_lt_one.trans_le hq
      have hqr : q ≤ r := pointLength_mono hβ.le hu.2
      obtain ⟨b, hb, hBb⟩ := shorter_remaining hn hB hq hqr
      obtain ⟨w, hw, hwb⟩ := hD β u b hu0 hb (hBB.trans hBb) (R + 3) (by omega) hside
        (toTorus (R + 3) x) (toTorus (R + 3) y)
      refine ⟨w, hw.hasDerivWithinAt, hwb.trans ?_⟩
      rw [hd]
      have hscale := gradientScale_compare hn hl hB hb (hB₀.trans hBB) hqr
      have hratio : r / q ≤ 2 := by
        rw [div_le_iff₀ hq0]
        refine (pointLength_half hβ.le hs.le).trans ?_
        exact mul_le_mul_of_nonneg_left (pointLength_mono hβ.le (ht.1.trans hu.1)) (by norm_num)
      have hk : pointGradientScale n l β q b ^ 2 ≤ A * pointGradientScale n l β r B ^ 2 := by
        refine hscale.trans ?_
        dsimp only [A, p]
        gcongr
        linarith
      have he : Real.exp (-(siteDist x y : ℝ) / q) ≤ Real.exp (-(siteDist x y : ℝ) / r) := by
        apply Real.exp_le_exp.mpr
        have h := div_le_div_of_nonneg_left (Nat.cast_nonneg (siteDist x y)) hq0 hqr
        simpa only [neg_div] using neg_le_neg h
      calc
        _ ≤ C * (A * pointGradientScale n l β r B ^ 2) *
            Real.exp (-(siteDist x y : ℝ) / r) := by gcongr
        _ = G := by dsimp only [G]; ring
    choose! w hw hwb using key
    have hm := (convex_Icc t s).norm_image_sub_le_of_norm_hasDerivWithin_le (C := G) hw hwb
      (Set.right_mem_Icc.mpr ht.2.le) (Set.left_mem_Icc.mpr ht.2.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm t s,
      abs_of_nonneg (sub_nonneg.mpr ht.2.le)] at hm
    exact hm

theorem scale_time (n l : ℕ) {β r B : ℝ} (hβ : 0 < β) (hr : 0 < r) (hB : 0 < B) :
    pointGradientScale n l β r B ^ 2 * pointTime β r =
      (B / β) ^ harmonicExponent n l / B := by
  rw [gradientScale_sq n l hβ hB, pointTime, Real.rpow_sub (div_pos hB hβ), Real.rpow_one]
  field_simp

end SigmaModel.PointPrinted
