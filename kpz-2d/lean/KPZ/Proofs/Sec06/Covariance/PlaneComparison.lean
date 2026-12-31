module

public import KPZ.Proofs.Sec06.Covariance.Evaluated
public import KPZ.Proofs.Sec06.Covariance.ScaledTests
public import KPZ.Proofs.Sec06.Covariance.Reexpand
import Mathlib.Analysis.Real.Pi.Bounds

/-! The finite and planar coefficient families in the original units,
with the cutoff-period comparison in Step 4 of the proof of Lemma 6.10. -/

open Set
open scoped ENNReal

namespace KPZ.CovarianceExpansion

/-- Slope in the reciprocal change of weak coordinate. -/
@[expose] public noncomputable def scaleSlope (a : ℝ) : ℝ := Real.log a / (2 * Real.pi)

public theorem slope_bounds {a : ℝ} (ha : 1 ≤ a) : 0 ≤ scaleSlope a ∧ 1 + scaleSlope a ≤ a := by
  have hp : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  have hlog := Real.log_nonneg ha
  have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le ha)
  have he := div_le_self hlog hp
  exact ⟨div_nonneg hlog (by positivity), by dsimp [scaleSlope]; linarith⟩

/-- The covariance coefficient at a torus point in the original units. -/
@[expose] public noncomputable def torusCoefficient {η : Mollifier} {k : ℕ}
    (E : EvaluatedObservations η k) (d : ℝ) (l : ℝ≥0∞) (j : ℕ) (p : ℝ × Plane) : ℝ :=
  let a := smoothingLength l p.2
  let L := l / ENNReal.ofReal a
  reexpand (scaleSlope a)
    (E.torus (d / a) L (p.1 / a ^ 2) (scaledTest L a (torusRepresentative l p.2))) j / 2

/-- The same coefficient computed from the planar observation coefficients. -/
@[expose] public noncomputable def planeCoefficient {η : Mollifier} {k : ℕ}
    (E : EvaluatedObservations η k) (j : ℕ) (p : ℝ × Plane) : ℝ :=
  let a := planeSmoothingLength p.2
  reexpand (scaleSlope a) (E.plane (p.1 / a ^ 2) (scaledTest ⊤ a p.2)) j / 2

public theorem torusCoefficient_zero {η : Mollifier} {k : ℕ}
    (E : EvaluatedObservations η k) (d : ℝ) (l : ℝ≥0∞) (p : ℝ × Plane) :
    torusCoefficient E d l 0 p = 0 := by
  dsimp only [torusCoefficient]
  rw [reexpand_zero, zero_div]

public theorem scale_time_mem {t a : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : 1 ≤ a) :
    t / a ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg ht.1 (sq_nonneg _), div_le_one_of_le₀ (ht.2.trans (one_le_pow₀ ha)) (sq_nonneg _)⟩

public theorem one_le_planeSmoothingLength (y : Plane) : 1 ≤ planeSmoothingLength y := by
  have h : 1 ≤ Real.sqrt 2 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
  exact h.trans (le_max_left _ _)

public theorem scale_tests {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) (y : Plane) :
    let a := smoothingLength l y
    let L := l / ENNReal.ofReal a
    (Real.sqrt 2 ≤ a ∧ ‖torusRepresentative l y‖ ≤ a) ∨ (a = 1 ∧ L.toReal ≤ 2) := by
  intro a L
  by_cases hh : Real.sqrt 2 ≤ l.toReal
  · have he : a = max (Real.sqrt 2) (torusNorm l y) := ite_eq_left hh
    exact Or.inl ⟨he ▸ le_max_left _ _, by
      rw [norm_representative (ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne), he]
      exact le_max_right _ _⟩
  · have he : a = 1 := ite_eq_right hh
    refine Or.inr ⟨he, ?_⟩
    change (l / ENNReal.ofReal a).toReal ≤ 2
    rw [he, ENNReal.ofReal_one, div_one]
    exact (le_of_not_ge hh).trans (Real.sqrt_le_iff.mpr (by norm_num))

/-- The tested finite and planar coefficients agree at the cutoff-period rate
of the paper, with polynomial dependence on the distance. -/
public theorem compare_original_coefficients {η : Mollifier} {k : ℕ}
    (E : EvaluatedObservations η k) :
    ∃ θ α C : ℝ, 0 < θ ∧ 1 ≤ α ∧ 0 < C ∧
    ∀ {d : ℝ} {l : ℝ≥0∞} {t : ℝ}, d ∈ Ioc (0 : ℝ) 1 → 1 ≤ l → l < ⊤ →
      t ∈ Icc (0 : ℝ) 1 → ∀ y : Plane, ∀ j ≤ k,
      |torusCoefficient E d l j (t, y) - planeCoefficient E j (t, torusRepresentative l y)| ≤
        C * (1 + torusNorm l y) ^ α * (d ^ θ + l.toReal ^ (-θ)) := by
  obtain ⟨U, D, hU, hD, hP, hT, hCmp⟩ := scaledTest_bounds
  obtain ⟨C₀, hC₀, hbnd⟩ := reexpand_norm k
  let θ := min E.rate 1
  let m := 2 * k + 2
  let p := 2 * m + k
  let α : ℝ := (p : ℝ) + θ
  let C₁ := C₀ * covarianceWeight (2 * k + 1) * U ^ m * E.coefConst
  let C₂ := C₁ * (1 + ((m : ℝ) * D + 32 * E.coefConst))
  let C := (2 * C₁ * 2 ^ (θ + (p : ℝ)) + C₂ * 2 ^ α)
  have hθ : 0 < θ := lt_min E.rate_pos one_pos
  have hθ₁ : θ ≤ 1 := min_le_right _ _
  have hθr : θ ≤ E.rate := min_le_left _ _
  have hα : 1 ≤ α := by
    have hp : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (show 1 ≤ p by dsimp [p, m]; omega)
    exact hp.trans (le_add_of_nonneg_right hθ.le)
  have hC₁ : 0 < C₁ := by
    dsimp only [C₁]
    exact mul_pos (mul_pos (mul_pos hC₀ (covarianceWeight_pos _))
      (pow_pos (zero_lt_one.trans_le hU) _)) E.coefConst_pos
  have hC₂ : 0 < C₂ := by dsimp [C₂]; positivity [E.coefConst_pos]
  refine ⟨θ, α, C, hθ, hα, by dsimp [C]; positivity, ?_⟩
  intro d l t hd hl hlt ht y j hj
  let r := 1 + torusNorm l y
  let y' := torusRepresentative l y
  let a := smoothingLength l y
  let ap := planeSmoothingLength y'
  let L := l / ENNReal.ofReal a
  have hr : 1 ≤ r := le_add_of_nonneg_right Metric.infDist_nonneg
  have hr₀ := zero_lt_one.trans_le hr
  obtain ⟨ha, haL, har⟩ := smoothingLength_bounds hl hlt y
  have ha₀ := zero_lt_one.trans_le ha
  have hL₀ : 0 < l.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hl).ne' hlt.ne
  have hLreal : 1 ≤ l.toReal := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hlt.ne hl
  have hnorm : ‖y'‖ = torusNorm l y := norm_representative hL₀ y
  have hap := one_le_planeSmoothingLength y'
  have hapr : ap ≤ 2 * r := by
    have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    exact max_le (hs.trans (by linarith)) (by rw [hnorm]; dsimp [r]; linarith [Metric.infDist_nonneg (x := y) (s := lattice l)])
  obtain ⟨hL, hLt⟩ := scaled_side hlt ha₀ haL
  have hd' : d / a ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos hd.1 ha₀, (div_le_one₀ ha₀).mpr (hd.2.trans ha)⟩
  have hsF : AdmissibleTests L (U * a ^ 2) (scaledTest L a y') := by
    intro i
    refine ⟨(heatTest_measurable L).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)), heatTest_periodic L _ _, ?_⟩
    exact hT L hL hLt a y' (scale_tests hl hlt y) i
  have hsP (b : ℝ) (hb : Real.sqrt 2 ≤ b) (hby : ‖y'‖ ≤ b) :
      AdmissibleTests ⊤ (U * b ^ 2) (scaledTest ⊤ b y') := by
    intro i
    exact ⟨(heatTest_measurable ⊤).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)), heatTest_periodic ⊤ _ _, hP b y' hb hby i⟩
  have hap_s : Real.sqrt 2 ≤ ap := le_max_left _ _
  have hap_y : ‖y'‖ ≤ ap := le_max_right _ _
  have hU₀ := zero_lt_one.trans_le hU
  have hUp (b : ℝ) (hb : 1 ≤ b) : 1 ≤ U * b ^ 2 :=
    one_le_mul_of_one_le_of_one_le hU (one_le_pow₀ hb)
  have hpbound (b : ℝ) (hb : 1 ≤ b) :
      C₀ * (1 + scaleSlope b) ^ k *
        (covarianceWeight (2 * k + 1) * ((U * b ^ 2) ^ m * E.coefConst)) ≤ C₁ * b ^ p := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [(slope_bounds hb).1]) (slope_bounds hb).2 _) hC₀.le)
      (by positivity [covarianceWeight_pos (2 * k + 1), E.coefConst_pos])).trans_eq ?_
    dsimp only [C₁, p, m]
    rw [mul_pow, pow_add, pow_mul]
    ring
  have hB (b : ℝ) (hb : 1 ≤ b) {F : ℕ → ℝ}
      (hF : ∀ i, 1 ≤ i → i ≤ k → |F i| ≤
        covarianceWeight (2 * k + 1) * ((U * b ^ 2) ^ m * E.coefConst)) :
      |reexpand (scaleSlope b) F j / 2| ≤ C₁ * b ^ p := by
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans ((hbnd _ _
      (slope_bounds hb).1 (by positivity [covarianceWeight_pos (2 * k + 1), E.coefConst_pos]) F hF j hj).trans
      (hpbound b hb))
  by_cases hlarge : Real.sqrt 2 ≤ l.toReal
  · have ha' : a = ap := by
      dsimp only [a, ap, smoothingLength, planeSmoothingLength]
      rw [ite_eq_left hlarge, hnorm]
    have hcmp := E.comparison hd' hL hLt (scale_time_mem ht ha) (hUp a ha) hD.le hsF
      (hsP a (ha'.symm ▸ hap_s) (ha'.symm ▸ hap_y))
      (hCmp L hL hLt a y' (ha'.symm ▸ hap_s) (ha'.symm ▸ hap_y))
    have hLr : L.toReal = l.toReal / a := by
      rw [show L = l / ENNReal.ofReal a from rfl, ENNReal.toReal_div, ENNReal.toReal_ofReal ha₀.le]
    have hLr₁ : 1 ≤ L.toReal := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hLt.ne hL
    have hdθ : (d / a) ^ E.rate ≤ d ^ θ :=
      (Real.rpow_le_rpow_of_exponent_ge hd'.1 hd'.2 hθr).trans
        (Real.rpow_le_rpow hd'.1.le (div_le_self hd.1.le ha) hθ.le)
    have hLθ : L.toReal ^ (-θ) = a ^ θ * l.toReal ^ (-θ) := by
      rw [hLr, Real.div_rpow hL₀.le ha₀.le, Real.rpow_neg ha₀.le, div_inv_eq_mul, mul_comm]
    have hL2 : 1 / L.toReal ^ 2 ≤ L.toReal ^ (-θ) := by
      rw [one_div, ← Real.rpow_natCast L.toReal 2, ← Real.rpow_neg (zero_le_one.trans hLr₁)]
      exact Real.rpow_le_rpow_of_exponent_le hLr₁
        (show (-2 : ℝ) ≤ -θ from neg_le_neg (hθ₁.trans (by norm_num)))
    have hLa : L.toReal ^ (-E.rate) ≤ a ^ θ * l.toReal ^ (-θ) :=
      (Real.rpow_le_rpow_of_exponent_le hLr₁ (neg_le_neg hθr)).trans_eq hLθ
    have hX : ∀ i, 1 ≤ i → i ≤ k →
        |E.torus (d / a) L (t / a ^ 2) (scaledTest L a y') i -
          E.plane (t / a ^ 2) (scaledTest ⊤ a y') i| ≤
          covarianceWeight (2 * k + 1) * ((U * a ^ 2) ^ m *
            (E.coefConst * (1 + ((m : ℝ) * D + 32 * E.coefConst)) *
              (a ^ θ * (d ^ θ + l.toReal ^ (-θ))))) := by
      intro i _ hi
      apply (hcmp i hi).trans
      apply mul_le_mul_of_nonneg_left _ (covarianceWeight_pos _).le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hD₀ : 0 ≤ (m : ℝ) * D + 32 * E.coefConst := by positivity [E.coefConst_pos]
      have hd'θ : d ^ θ ≤ a ^ θ * d ^ θ :=
        le_mul_of_one_le_left (Real.rpow_nonneg hd.1.le _) (Real.one_le_rpow ha hθ.le)
      have h₁ := add_le_add (hdθ.trans hd'θ) hLa
      have h₂ : (E.coefConst * ((m : ℝ) * D + 32 * E.coefConst)) / L.toReal ^ 2 ≤
          E.coefConst * ((m : ℝ) * D + 32 * E.coefConst) * (a ^ θ * l.toReal ^ (-θ)) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hL2.trans_eq hLθ) (mul_nonneg E.coefConst_pos.le hD₀)
      have h₂' : E.coefConst * ((2 * (k : ℝ) + 2) * D + 32 * E.coefConst) / L.toReal ^ 2 ≤
          E.coefConst * ((m : ℝ) * D + 32 * E.coefConst) * (a ^ θ * l.toReal ^ (-θ)) := by
        simpa only [m, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using h₂
      have hdnon := mul_nonneg (Real.rpow_nonneg ha₀.le θ) (Real.rpow_nonneg hd.1.le θ)
      calc
        _ ≤ E.coefConst * (a ^ θ * d ^ θ + a ^ θ * l.toReal ^ (-θ)) +
            E.coefConst * ((m : ℝ) * D + 32 * E.coefConst) * (a ^ θ * l.toReal ^ (-θ)) :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ E.coefConst_pos.le) h₂'
        _ ≤ _ := by
          have hh := mul_nonneg (mul_nonneg E.coefConst_pos.le hD₀) hdnon
          linarith only [hh]
    have hdpos : 0 < d := hd.1
    have hre := hbnd (scaleSlope a) _ (slope_bounds ha).1
      (by positivity [covarianceWeight_pos (2 * k + 1), E.coefConst_pos])
      _ hX j hj
    dsimp only [torusCoefficient, planeCoefficient]
    change |reexpand (scaleSlope a) (E.torus (d / a) L (t / a ^ 2) (scaledTest L a y')) j / 2 -
      reexpand (scaleSlope ap) (E.plane (t / ap ^ 2) (scaledTest ⊤ ap y')) j / 2| ≤ _
    rw [← ha', ← sub_div, ← reexpand_sub, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    apply (div_le_self (abs_nonneg _) (by norm_num)).trans
    apply hre.trans
    have hp' := hpbound a ha
    have hrpow : a ^ α ≤ 2 ^ α * r ^ α := by
      rw [← Real.mul_rpow (by norm_num) hr₀.le]
      exact Real.rpow_le_rpow ha₀.le har (zero_le_one.trans hα)
    calc
      _ = (C₀ * (1 + scaleSlope a) ^ k *
          (covarianceWeight (2 * k + 1) * ((U * a ^ 2) ^ m * E.coefConst))) *
            (1 + ((m : ℝ) * D + 32 * E.coefConst)) * (a ^ θ * (d ^ θ + l.toReal ^ (-θ))) := by ring
      _ ≤ C₂ * a ^ α * (d ^ θ + l.toReal ^ (-θ)) := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp'
          (by positivity [E.coefConst_pos] : 0 ≤ 1 + ((m : ℝ) * D + 32 * E.coefConst)))
          (by positivity : 0 ≤ a ^ θ * (d ^ θ + l.toReal ^ (-θ)))
        refine h.trans_eq ?_
        rw [← Real.rpow_natCast a p]
        dsimp only [C₂, α]
        rw [Real.rpow_add ha₀]
        ring
      _ ≤ _ := by
        have hCr : C₂ * 2 ^ α ≤ C := le_add_of_nonneg_left (by positivity)
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hrpow hC₂.le).trans (by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hCr (Real.rpow_nonneg hr₀.le _)))
          (by positivity)
  · have hsmall : l.toReal ≤ 2 :=
      (le_of_not_ge hlarge).trans (Real.sqrt_le_iff.mpr (by norm_num))
    have hA := hB a ha (fun i _ hi => E.torus_bound hd' hL hLt (scale_time_mem ht ha)
      (hUp a ha) hsF i hi)
    have hB' := hB ap hap (fun i _ hi => E.plane_bound (scale_time_mem ht hap)
      (hUp ap hap) (hsP ap hap_s hap_y) i hi)
    have hpow (b : ℝ) (hb : 0 ≤ b) (hbr : b ≤ 2 * r) : b ^ p ≤ 2 ^ (p : ℝ) * r ^ α := by
      rw [← Real.rpow_natCast b p]
      calc
        _ ≤ (2 * r) ^ (p : ℝ) := Real.rpow_le_rpow hb hbr (Nat.cast_nonneg _)
        _ = 2 ^ (p : ℝ) * r ^ (p : ℝ) := Real.mul_rpow (by norm_num) hr₀.le
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hr (le_add_of_nonneg_right hθ.le)) (by positivity)
    have hAp (b : ℝ) (hb : 0 ≤ b) (hbr : b ≤ 2 * r) :
        C₁ * b ^ p ≤ C₁ * (2 ^ (p : ℝ) * r ^ α) :=
      mul_le_mul_of_nonneg_left (hpow b hb hbr) hC₁.le
    have hlθ : (2 : ℝ) ^ (-θ) ≤ d ^ θ + l.toReal ^ (-θ) :=
      (Real.rpow_le_rpow_of_nonpos hL₀ hsmall (neg_nonpos.mpr hθ.le)).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hd.1.le _))
    have hK : 2 * C₁ * 2 ^ (θ + (p : ℝ)) ≤ C := le_add_of_nonneg_right (by positivity)
    dsimp only [torusCoefficient, planeCoefficient]
    change |reexpand (scaleSlope a) _ j / 2 - reexpand (scaleSlope ap) _ j / 2| ≤ _
    refine (abs_sub _ _).trans ((add_le_add (hA.trans (hAp a ha₀.le har))
      (hB'.trans (hAp ap (zero_le_one.trans hap) hapr))).trans ?_)
    calc
      _ = (2 * C₁ * 2 ^ (θ + (p : ℝ))) * r ^ α * 2 ^ (-θ) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have hh := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) θ).ne'
        field_simp [hh]
        norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hr₀.le _))
        hlθ (Real.rpow_nonneg (by norm_num) _) (by positivity)

end KPZ.CovarianceExpansion
