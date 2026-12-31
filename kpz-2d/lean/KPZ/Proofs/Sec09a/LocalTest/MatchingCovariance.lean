module

public import KPZ.Proofs.Sec09a.LocalTest.PairMoment
public import KPZ.Proofs.Sec09a.LocalTest.TestVersions
import KPZ.Proofs.Sec09a.LocalTest.Truncation
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Weight

/-!
# The matching covariance and its truncation

The semigroup pairing and the lower pair moment give equation (9.6) in
Step 2 of the proof of Lemma 9.10. The real integrals use the finite mixed moments.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.LocalTest

public theorem measurable_lawMass {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ} (hξ : IsRegularWhiteNoise l ξ P)
    (η : Mollifier) {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {I : Set ℝ} (hI : MeasurableSet I) (a b : ℝ) (μ : Measure Path) [IsFiniteMeasure μ] :
    Measurable (lawMass η d v ξ I a b μ) := by
  let J := I ∩ Icc a b
  have hj : Bornology.IsBounded J := (Metric.isBounded_Icc a b).subset inter_subset_right
  have hJ : MeasurableSet J := hI.inter measurableSet_Icc
  have hl : 0 < l := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  let W := fun (p : Path × Ω) => ENNReal.ofReal (weight η d v ξ J p.1 p.2)
  have hW : Measurable W := ENNReal.measurable_ofReal.comp
    (Foundations.Measurability.measurable_weight η hd hv hl hξ.measurable_uncurry hJ hj)
  exact @Measurable.lintegral_prod_left' Path Ω _ _ μ _ W hW

public theorem middleBridgeMass_eq_lawMass {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞}
    {ξ : NoiseSpace l → Ω → ℝ} (η : Mollifier) (d v t : ℝ) (y₁ y₂ : Plane) :
    middleBridgeMass η d v ξ t y₁ y₂ = lawMass η d v ξ (Icc (t + 1 / 4) (t + 3 / 4))
      (t + 1 / 4) (t + 3 / 4) (bridge (t + 1 / 4) (t + 3 / 4) y₁ y₂) := by
  funext ω
  simp only [middleBridgeMass, lawMass, inter_self]

private theorem halfHeat_matched_ge (y₁ y₂ u : Plane)
    (hu : ‖(2 : ℝ) • (y₂ - y₁) - u‖ ≤ 1) :
    heatLower ≤ heatKernel (1 / 2) (y₂ - y₁ - (1 / 2 : ℝ) • u) := by
  have he : y₂ - y₁ - (1 / 2 : ℝ) • u = (1 / 2 : ℝ) • ((2 : ℝ) • (y₂ - y₁) - u) := by module
  have hnorm : ‖y₂ - y₁ - (1 / 2 : ℝ) • u‖ ≤ 5 := by
    rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have ht : (2 : ℝ) * (1 / 4) = 1 / 2 := by norm_num
  simpa only [ht] using heatLower_le (s := 1 / 4) (by norm_num) (by norm_num) hnorm

private theorem matching_third_bound (hSemigroup : Moments.partSemigroup.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ B : ℝ, 0 < B ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P → ∀ {d v : ℝ},
      Window Cw d v → 8 ≤ l → ENNReal.ofReal d ≤ l → ∀ (t : ℝ) (y₁ y₂ x u : Plane),
      ‖(2 : ℝ) • (y₂ - y₁) - u‖ ≤ 1 →
      (∫⁻ ω, middleBridgeMass η d v ξ t y₁ y₂ ω * testMass η d v ξ t x u ω ^ 2 ∂P) ≤
        ENNReal.ofReal B := by
  obtain ⟨A, hA, hsem⟩ := testMoment_pairing_bound hSemigroup η Cw hCw
  let b := heatLower * Real.pi ^ 2
  have hb : 0 < b := by dsimp [b]; positivity [heatLower_pos, Real.pi_pos]
  refine ⟨A / b, div_pos hA hb, ?_⟩
  intro Ω _ l P _ ξ hξ d v hw hl hdl t y₁ y₂ x u hu
  let μ := ∫⁻ ω, middleBridgeMass η d v ξ t y₁ y₂ ω * testMass η d v ξ t x u ω ^ 2 ∂P
  have hk := thirdMoment_pairing hξ η hw.d_pos hw.v_pos.le hdl t y₁ y₂ x u
  have h := hsem d v hw l hl hdl (fun _ => u) (y₁ + (1 / 8 : ℝ) • u) x
    (y₂ - (1 / 8 : ℝ) • u) (x + (1 / 4 : ℝ) • u)
  have hbμ : ENNReal.ofReal b * μ ≤ ENNReal.ofReal A := by
    refine le_trans ?_ (hk.trans_le h)
    rw [ENNReal.ofReal_mul heatLower_pos.le, ENNReal.ofReal_pow Real.pi_pos.le]
    exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (halfHeat_matched_ge _ _ _ hu)) _) _
  have hbA : ENNReal.ofReal b * ENNReal.ofReal (A / b) = ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_mul hb.le]
    congr 1
    field_simp [hb.ne']
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hb).ne' ENNReal.ofReal_ne_top).1
    (hbμ.trans_eq hbA.symm)

private theorem pair_lintegral_finite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z M : Ω → ℝ≥0∞} (hZ : Measurable Z) (hZint : (∫⁻ ω, Z ω ∂P) < ⊤)
    (hthird : (∫⁻ ω, Z ω * M ω ^ 2 ∂P) < ⊤) :
    (∫⁻ ω, Z ω * M ω ∂P) < ⊤ := by
  have hle (ω : Ω) : Z ω * M ω ≤ Z ω + Z ω * M ω ^ 2 := by
    by_cases h : M ω ≤ 1
    · exact (mul_le_of_le_one_right' h).trans le_self_add
    · have hsq : M ω ≤ M ω ^ 2 := by
        simpa only [pow_two, one_mul] using mul_le_mul_left (le_of_not_ge h) (M ω)
      exact (mul_le_mul_right hsq _).trans le_add_self
  exact (lintegral_mono hle).trans_lt (by
    rw [lintegral_add_left hZ]
    exact ENNReal.add_lt_top.2 ⟨hZint, hthird⟩)

private theorem integral_prod_toReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z M : Ω → ℝ≥0∞} (hZ : Measurable Z) (hM : Measurable M) (n : ℕ)
    (h : (∫⁻ ω, Z ω * M ω ^ n ∂P) < ⊤) :
    Integrable (fun ω => (Z ω).toReal * (M ω).toReal ^ n) P ∧
      (∫ ω, (Z ω).toReal * (M ω).toReal ^ n ∂P) = (∫⁻ ω, Z ω * M ω ^ n ∂P).toReal := by
  have hm := hZ.mul (hM.pow_const n)
  simp_rw [← ENNReal.toReal_pow, ← ENNReal.toReal_mul]
  exact ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable h.ne,
    integral_toReal hm.aemeasurable (ae_lt_top hm h.ne)⟩

private theorem matched_covariance_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z M : Ω → ℝ≥0∞} (hZ : Measurable Z) (hM : Measurable M)
    (hZmean : (∫⁻ ω, Z ω ∂P) = 1) (hMfin : (∫⁻ ω, M ω ∂P) < ⊤)
    {κ : ℝ} (hκ : 0 < κ)
    (hc : (∫⁻ ω, M ω ∂P) + ENNReal.ofReal κ ≤ ∫⁻ ω, Z ω * M ω ∂P)
    (hthird : (∫⁻ ω, Z ω * M ω ^ 2 ∂P) ≤ ENNReal.ofReal κ⁻¹)
    {f : Ω → ℝ} (hf : f =ᵐ[P] fun ω => clipMass (2 * κ⁻¹ ^ 2) (M ω)) :
    Integrable (fun ω => (Z ω).toReal) P ∧ (∫ ω, (Z ω).toReal ∂P) = 1 ∧
    Integrable (fun ω => f ω * (Z ω).toReal) P ∧
      κ / 2 ≤ (∫ ω, f ω * (Z ω).toReal ∂P) - ∫ ω, f ω ∂P := by
  have hZfin : (∫⁻ ω, Z ω ∂P) < ⊤ := by rw [hZmean]; exact ENNReal.one_lt_top
  have ht := hthird.trans_lt ENNReal.ofReal_lt_top
  have hp := pair_lintegral_finite hZ hZfin ht
  have ⟨hpair, hpairEq⟩ := integral_prod_toReal (P := P) hZ hM 1 (by simpa only [pow_one] using hp)
  simp only [pow_one] at hpair hpairEq
  have ⟨hthirdI, hthirdEq⟩ := integral_prod_toReal hZ hM 2 ht
  have hZi := integrable_toReal_of_lintegral_ne_top hZ.aemeasurable hZfin.ne
  have hMi := integrable_toReal_of_lintegral_ne_top hM.aemeasurable hMfin.ne
  have hZ' := integral_toReal hZ.aemeasurable (ae_lt_top hZ hZfin.ne)
  rw [hZmean, ENNReal.toReal_one] at hZ'
  have hM' := integral_toReal hM.aemeasurable (ae_lt_top hM hMfin.ne)
  have hcov := ENNReal.toReal_mono hp.ne hc
  rw [ENNReal.toReal_add hMfin.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hκ.le,
    ← hpairEq, ← hM'] at hcov
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hthird
  rw [← hthirdEq, ENNReal.toReal_ofReal (inv_nonneg.mpr hκ.le)] at htr
  have hreal : κ ≤ (∫ ω, (Z ω).toReal * (M ω).toReal ∂P) -
      (∫ ω, (Z ω).toReal ∂P) * ∫ ω, (M ω).toReal ∂P := by rw [hZ', one_mul]; linarith
  have ⟨_, hi, hcov'⟩ := truncated_match_covariance hκ hZi hMi
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hpair hthirdI hreal htr
  let g := fun ω => min (M ω).toReal (2 * κ⁻¹ ^ 2)
  have hfg : f =ᵐ[P] g := by
    filter_upwards [hf, ae_lt_top hM hMfin.ne] with ω hfω hMω
    exact hfω.trans (clipMass_eq_min (by positivity) hMω.ne)
  have hfgZ : (fun ω => f ω * (Z ω).toReal) =ᵐ[P] fun ω => (Z ω).toReal * g ω :=
    hfg.mono fun ω hω => by
      change f ω * (Z ω).toReal = (Z ω).toReal * g ω
      rw [hω, mul_comm]
  refine ⟨hZi, hZ', hi.congr hfgZ.symm, ?_⟩
  rw [integral_congr_ae hfgZ, integral_congr_ae hfg]
  rw [hZ', one_mul] at hcov'
  exact hcov'

/-- Steps 2 and 3 give a uniform positive matching covariance after truncation. -/
public theorem matching_clipped_covariance (hSemigroup : Moments.partSemigroup.Stmt)
    (η : Mollifier) (Cw : ℝ) (hCw : 1 ≤ Cw) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {l : ℝ≥0∞} {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P → ∀ {d v : ℝ},
      TwoSidedWindow Cw d v → 8 ≤ l → ENNReal.ofReal d ≤ l → ∀ (t : ℝ) (y₁ y₂ x u : Plane)
      (f : Ω → ℝ), (f =ᵐ[P] fun ω => clipMass (2 * κ⁻¹ ^ 2) (testMass η d v ξ t x u ω)) →
      ‖(4 : ℝ)⁻¹ • ((3 : ℝ) • y₁ + y₂) - x‖ ≤ 1 → ‖(2 : ℝ) • (y₂ - y₁) - u‖ ≤ 1 →
      let Z := fun ω => (middleBridgeMass η d v ξ t y₁ y₂ ω).toReal
      Integrable (fun ω => f ω * Z ω) P ∧ κ / 2 ≤ (∫ ω, f ω * Z ω ∂P) - ∫ ω, f ω ∂P := by
  obtain ⟨B, hB, hthird⟩ := matching_third_bound hSemigroup η Cw hCw
  let δ := heatLower ^ 6 * Real.pi ^ 3 / (256 * (Cw + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity [heatLower_pos, Real.pi_pos]
  let κ := min 1 (min δ B⁻¹)
  have hκ : 0 < κ := lt_min zero_lt_one (lt_min hδ (inv_pos.mpr hB))
  refine ⟨κ, hκ, min_le_left _ _, ?_⟩
  intro Ω _ l P _ ξ hξ d v hw hl hdl t y₁ y₂ x u f hf hx hu
  let Z := middleBridgeMass η d v ξ t y₁ y₂
  let M := testMass η d v ξ t x u
  have hδκ : κ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hκB : κ ≤ B⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hBκ : B ≤ κ⁻¹ := by
    have hh := inv_le_inv₀ (inv_pos.mpr hB) hκ |>.2 hκB
    rwa [inv_inv] at hh
  have hZlaw := middleBridgeMass_eq_lawMass (ξ := ξ) η d v t y₁ y₂
  have hMlaw := testMass_eq_lawMass hξ η hw.d_pos hw.v_pos.le hdl t x u
  have hZa : Measurable Z := by
    unfold Z
    rw [hZlaw]
    exact measurable_lawMass hξ η hw.d_pos hw.v_pos.le hdl measurableSet_Icc _ _ _
  have hMa : Measurable M := by
    unfold M
    rw [hMlaw]
    exact measurable_lawMass hξ η hw.d_pos hw.v_pos.le hdl measurableSet_Icc _ _ _
  have hZmean : (∫⁻ ω, Z ω ∂P) = 1 := by
    unfold Z
    rw [hZlaw, lintegral_lawMass_finite hξ η hw.d_pos hw.v_pos.le hdl measurableSet_Icc, measure_univ]
  have hMmean : (∫⁻ ω, M ω ∂P) = testEnds x u univ := by
    unfold M
    rw [hMlaw, lintegral_lawMass_finite hξ η hw.d_pos hw.v_pos.le hdl measurableSet_Icc,
      bridgeMixture, Measure.map_apply (Foundations.Measurability.measurable_bridgePath _ _) MeasurableSet.univ,
      preimage_univ]
    calc
      _ = ((testEnds x u).prod stdBridge) (univ ×ˢ univ) := by rw [univ_prod_univ]
      _ = _ := by
        rw [Measure.prod_prod, show stdBridge univ = 1 from measure_univ, mul_one]
  have hMfin : (∫⁻ ω, M ω ∂P) < ⊤ := hMmean ▸ measure_lt_top _ _
  have hp := pairMoment_excess hξ η hCw hw hdl t y₁ y₂ x u hx hu
  have hc : (∫⁻ ω, M ω ∂P) + ENNReal.ofReal κ ≤ ∫⁻ ω, Z ω * M ω ∂P := by
    rw [hMmean]
    exact (add_le_add_right (ENNReal.ofReal_le_ofReal hδκ) _).trans hp
  have ht := (hthird hξ hw.toWindow hl hdl t y₁ y₂ x u hu).trans (ENNReal.ofReal_le_ofReal hBκ)
  exact (matched_covariance_real hZa hMa hZmean hMfin hκ hc ht hf).2.2

end KPZ.LocalTest
