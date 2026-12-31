module

public import KPZ.Proofs.Sec06.Covariance.PlaneComparison
public import KPZ.Statements.Sec06.Functions
import KPZ.Proofs.Sec06.Covariance.Approximation
import KPZ.Proofs.Sec06.Covariance.Readouts
import KPZ.Proofs.Sec06.Covariance.Reexpand
import KPZ.Proofs.Foundations.WeakCoordinate.ChangeUnits

/-! The local covariance expansion in the original weak coupling,
Steps 1 and 2 of the proof of Lemma 6.10. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.CovarianceExpansion

open Foundations

private theorem scale_power_bound {U a r e : ℝ} (hU : 0 ≤ U) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (haR : a ≤ 2 * r) (he : 0 ≤ e) :
    (U * a ^ 2) ^ e ≤ (4 * U) ^ e * r ^ (2 * e) := by
  have hh : U * a ^ 2 ≤ (4 * U) * r ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha haR 2) hU).trans_eq (by ring)
  refine (Real.rpow_le_rpow (mul_nonneg hU (sq_nonneg _)) hh he).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_natCast r 2, ← Real.rpow_mul hr]
  norm_num

private theorem half_polynomial (k : ℕ) (u : ℝ) (A : ℕ → ℝ) :
    expansionPolynomial k u (fun i => A i / 2) = expansionPolynomial k u A / 2 := by
  unfold expansionPolynomial
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by simp only [smul_eq_mul, mul_div_assoc]

/-- At the chosen smoothing length, the Taylor approximation and observation
expansion give the local remainder in the physical coupling coordinate. -/
public theorem local_covariance_expansion {η : Mollifier} {k : ℕ}
    (hk : 1 ≤ k) (E : EvaluatedObservations η k) (hfun : SampledFunctionExpansion.Stmt) :
    ∃ u₀ α C : ℝ, 0 < u₀ ∧ 1 ≤ α ∧ 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (l : ℝ≥0∞) (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ P →
      1 ≤ l → l < ⊤ → ∀ d v, WeakCoupling η u₀ d v → ∀ μ, IsStationaryLaw η d v l μ →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : Plane,
      let u := referenceCoupling η d v
      let r := 1 + torusNorm l y
      u * Real.log r ≤ 1 →
      |stationaryMeanCovariance η d v μ P ξ t 1 0 y -
        expansionPolynomial k u (fun j => torusCoefficient E d l j (t, y))| ≤
          C * r ^ α * u ^ (k + 1) := by
  obtain ⟨U, D, hU, hD, hP, hT, hCmp⟩ := scaledTest_bounds
  obtain ⟨u₈, B, hu₈, hB, hread⟩ := readout_reduction η
  obtain ⟨u₁, C₁, ε, hu₁, hC₁, hε, hApprox⟩ := replace_logs hfun η k hk B hB
  obtain ⟨u₂, hu₂, hChange⟩ := referenceCouplingChangeUnits η
  obtain ⟨C₂, hC₂, hRe⟩ := reexpand_error k
  let w := min (min 1 u₂) (min (u₈ / 2) (min (u₁ / 2) (E.threshold / 2)))
  let m := 2 * k + 2
  let W := covarianceWeight (2 * k + 1)
  let α := max (2 * ε) (2 * (m : ℝ) + k)
  let K₁ := C₁ * (4 * U) ^ ε * 2 ^ (k + 1)
  let K₂ := W * (4 * U) ^ (m : ℝ) * E.coefConst * 2 ^ (k + 1)
  let K₃ := C₂ * W * (4 * U) ^ (m : ℝ) * E.coefConst * 2 ^ k
  let C := K₁ + K₂ + K₃
  have hW : 0 < W := covarianceWeight_pos _
  have hU₀ := zero_lt_one.trans_le hU
  have hα : 1 ≤ α := by
    refine le_trans ?_ (le_max_right (2 * ε) (2 * (m : ℝ) + k))
    have hm : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
    linarith only [hm, Nat.cast_nonneg (α := ℝ) k]
  have hw₀ : 0 < w := by dsimp [w]; positivity [E.threshold_pos]
  have hw₁ : w ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hw₂ : w ≤ u₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hw₈ : w ≤ u₈ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hwA : w ≤ u₁ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hwE : w ≤ E.threshold / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC : 0 < C := by dsimp only [C, K₁, K₂, K₃]; positivity [E.coefConst_pos]
  refine ⟨w, α, C, hw₀, hα, hC, ?_⟩
  intro Ω _ P _ l ξ hξ hl hlt d v hw μ hμ t ht y u r hlog
  let a := smoothingLength l y
  let L := l / ENNReal.ofReal a
  let s := 1 / a ^ 2
  let T := t / a ^ 2
  let z := torusRepresentative l y
  let M := U * a ^ 2
  let f := scaledTest L a z
  let b := scaleSlope a
  let K := E.torus (d / a) L T f
  let c := reexpand b K
  let u' := referenceCoupling η (d / a) v
  obtain ⟨ha, haL, har⟩ := smoothingLength_bounds hl hlt y
  have ha₀ := zero_lt_one.trans_le ha
  have hr : 1 ≤ r := le_add_of_nonneg_right Metric.infDist_nonneg
  have hr₀ := zero_lt_one.trans_le hr
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ ha)
  have hb₀ : 0 ≤ b := (slope_bounds ha).1
  have hub : u * b ≤ 1 / 2 := (smoothingLength_log ha har hr hw.coupling_pos
    (hw.coupling_le.trans hw₁) hlog).2
  have hHub : u * b < 1 := hub.trans_lt (by norm_num)
  have hda : d ≤ a := hw.d_le_one.trans ha
  have htw := hChange d v {hw with coupling_le := hw.coupling_le.trans hw₂} a hda hHub
  have hu' : u' = u / (1 - u * b) := htw.2.2
  have hu'₂ : u' ≤ 2 * u := by
    rw [hu', div_le_iff₀ (by linarith)]
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - u * b) by linarith) hw.coupling_pos.le
    linarith only [h]
  have hUp : u' ≤ 2 * w :=
    hu'₂.trans (mul_le_mul_of_nonneg_left hw.coupling_le (by norm_num))
  have hw' : WeakCoupling η (2 * w) (d / a) v := { htw.1 with coupling_le := hUp }
  have hw₈' : WeakCoupling η u₈ (d / a) v :=
    { hw' with coupling_le := hw'.coupling_le.trans (by linarith only [hw₈]) }
  have hw₁' : WeakCoupling η u₁ (d / a) v :=
    { hw' with coupling_le := hw'.coupling_le.trans (by linarith only [hwA]) }
  have hwE' : WeakCoupling η E.threshold (d / a) v :=
    { hw' with coupling_le := hw'.coupling_le.trans (by linarith only [hwE]) }
  have hs₀ : 0 < s := by dsimp [s]; positivity
  obtain ⟨hL, hLt⟩ := scaled_side hlt ha₀ haL
  have hTm := scale_time_mem ht ha
  have hf : AdmissibleTests L M f := by
    intro i
    exact ⟨(heatTest_measurable L).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)), heatTest_periodic L _ _,
      hT L hL hLt a z (scale_tests hl hlt y) i⟩
  have hfree (i : Fin 2) (g : Fin 4) (hg : g = 2 ∨ g = 3) :
      ∫ x, f i x ∂observationFreeLaw T g = 1 := by
    have hg₀ : g ≠ 0 := hg.elim (fun h => h ▸ (by decide : (2 : Fin 4) ≠ 0))
      (fun h => h ▸ (by decide : (3 : Fin 4) ≠ 0))
    exact heatTest_free_mean (zero_lt_one.trans_le hL) hLt hs₀ _ T hg₀
  have hK0 : K 0 = 0 := E.zero ⟨hw'.d_pos, hw'.d_le_one⟩ hL hLt hTm hM hf hfree
  let F : Height → Height := fun h => h.comp ⟨fun x => a • x, continuous_const_smul a⟩
  let ζ : NoiseSpace L → Ω → ℝ := mapNoise (spaceTimeUnitChange a) (a⁻¹ ^ 2) ξ
  let ν := μ.map F
  let sampleLaw := observationInputLaw ν P
  let Y := futureIncrement η (d / a) v ζ T
  let Z := covarianceTestValues η (d / a) v ζ T f
  let L₀ := logReadoutDifference η (d / a) v ζ T s 0
  let L₁ := logReadoutDifference η (d / a) v ζ T s (a⁻¹ • z)
  let V := fun x => MvPolynomial.eval (covarianceCoordinates (Z x) (fun i => Y i x))
      (covariancePolynomial (2 * k + 1))
  let G := fun x => (Y 0 x - Y 1 x + L₀ x) * (Y 0 x - Y 1 x + L₁ x)
  obtain ⟨hζ, hν, _, hLmom, hcov⟩ := hread hξ hl hlt hμ ht ha haL
    {hw with coupling_le := hw.coupling_le.trans (hw₈.trans (div_le_self hu₈.le (by norm_num)))} hw₈'
  have hVz := E.expansion hζ hL hLt hwE' hν hTm hM hf
  have hG := hApprox hζ hL hLt hw₁' hν hTm M hM f hf hfree (hLmom 0).1 (hLmom 0).2
    (hLmom (a⁻¹ • z)).1 (hLmom (a⁻¹ • z)).2 hVz.1
  have hcov' : 2 * stationaryMeanCovariance η d v μ P ξ t 1 0 y = ∫ x, G x ∂sampleLaw := by
    rw [← covariance_representative hw.d_pos hw.v_pos.le
      ((ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl) hlt hξ hμ ht.1 y]
    exact hcov z
  have heA : |(∫ x, G x ∂sampleLaw) - ∫ x, V x ∂sampleLaw| ≤ C₁ * M ^ ε * u' ^ (k + 1) := hG
  have heK : |(∫ x, V x ∂sampleLaw) - expansionPolynomial k u' K| ≤
      W * M ^ m * E.coefConst * u' ^ (k + 1) := hVz.2
  have hK (i : ℕ) (hi₀ : 1 ≤ i) (hi : i ≤ k) : |K i| ≤ W * M ^ m * E.coefConst := by
    simpa only [mul_assoc] using E.torus_bound ⟨hw'.d_pos, hw'.d_le_one⟩ hL hLt hTm hM hf i hi
  have hRe' := hRe b u (W * M ^ m * E.coefConst) hb₀ hw.coupling_pos hub
    (by positivity [E.coefConst_pos]) K hK0 hK
  have hmE : M ^ ε ≤ (4 * U) ^ ε * r ^ (2 * ε) :=
    scale_power_bound hU₀.le ha₀.le hr₀.le har hε.le
  have hmM : M ^ m ≤ (4 * U) ^ (m : ℝ) * r ^ (2 * (m : ℝ)) := by
    rw [← Real.rpow_natCast M m]
    exact scale_power_bound hU₀.le ha₀.le hr₀.le har (Nat.cast_nonneg _)
  have hbPow : (1 + b) ^ k ≤ 2 ^ k * r ^ (k : ℝ) := by
    rw [Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) ((slope_bounds ha).2.trans har) _
  have huP : u' ^ (k + 1) ≤ 2 ^ (k + 1) * u ^ (k + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hw'.coupling_pos.le hu'₂ _
  have hupos : 0 < u := hw.coupling_pos
  have hu'pos : 0 < u' := hw'.coupling_pos
  have hEc : 0 < E.coefConst := E.coefConst_pos
  have her₁ : C₁ * M ^ ε * u' ^ (k + 1) ≤ K₁ * r ^ α * u ^ (k + 1) := calc
    _ ≤ C₁ * ((4 * U) ^ ε * r ^ (2 * ε)) * (2 ^ (k + 1) * u ^ (k + 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmE hC₁.le) huP (by positivity) (by positivity)
    _ = K₁ * r ^ (2 * ε) * u ^ (k + 1) := by dsimp [K₁]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr (le_max_left _ _)) (by dsimp [K₁]; positivity))
      (pow_nonneg hupos.le _)
  have her₂ : W * M ^ m * E.coefConst * u' ^ (k + 1) ≤ K₂ * r ^ α * u ^ (k + 1) := calc
    _ ≤ W * ((4 * U) ^ (m : ℝ) * r ^ (2 * (m : ℝ))) * E.coefConst *
        (2 ^ (k + 1) * u ^ (k + 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmM hW.le) hEc.le)
        huP (by positivity) (by positivity)
    _ = K₂ * r ^ (2 * (m : ℝ)) * u ^ (k + 1) := by dsimp [K₂]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr
        ((le_add_of_nonneg_right (Nat.cast_nonneg k)).trans (le_max_right _ _)))
        (by dsimp [K₂]; positivity)) (pow_nonneg hupos.le _)
  have her₃ : C₂ * (W * M ^ m * E.coefConst) * (1 + b) ^ k * u ^ (k + 1) ≤
      K₃ * r ^ α * u ^ (k + 1) := calc
    _ ≤ C₂ * (W * ((4 * U) ^ (m : ℝ) * r ^ (2 * (m : ℝ))) * E.coefConst) *
        (2 ^ k * r ^ (k : ℝ)) * u ^ (k + 1) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmM hW.le) hEc.le) hC₂.le)
          hbPow (by positivity) (by positivity)) (pow_nonneg hupos.le _)
    _ = K₃ * r ^ (2 * (m : ℝ) + k) * u ^ (k + 1) := by
      dsimp only [K₃]
      rw [Real.rpow_add hr₀]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr (le_max_right _ _)) (by dsimp [K₃]; positivity))
      (pow_nonneg hupos.le _)
  let X := stationaryMeanCovariance η d v μ P ξ t 1 0 y
  change 2 * X = ∫ x, G x ∂sampleLaw at hcov'
  have hReBound : |expansionPolynomial k u' K - expansionPolynomial k u c| ≤
      K₃ * r ^ α * u ^ (k + 1) := by
    rw [hu']
    exact hRe'.trans her₃
  let A₀ := (∫ x, G x ∂sampleLaw) - ∫ x, V x ∂sampleLaw
  let A₁ := (∫ x, V x ∂sampleLaw) - expansionPolynomial k u' K
  let A₂ := expansionPolynomial k u' K - expansionPolynomial k u c
  have hAX : |2 * X - expansionPolynomial k u c| ≤ C * r ^ α * u ^ (k + 1) := calc
    _ = |A₀ + A₁ + A₂| := by dsimp only [A₀, A₁, A₂]; rw [← hcov']; ring_nf
    _ ≤ (|A₀| + |A₁|) + |A₂| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (K₁ * r ^ α * u ^ (k + 1) + K₂ * r ^ α * u ^ (k + 1)) +
        K₃ * r ^ α * u ^ (k + 1) :=
      add_le_add (add_le_add (heA.trans her₁) (heK.trans her₂)) hReBound
    _ = _ := by dsimp only [C]; ring
  change |X - expansionPolynomial k u (fun j => c j / 2)| ≤ _
  rw [half_polynomial, show X - expansionPolynomial k u c / 2 =
    (2 * X - expansionPolynomial k u c) / 2 by ring, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans hAX

end KPZ.CovarianceExpansion
