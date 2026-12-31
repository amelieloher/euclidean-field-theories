module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.CutoffFacts
import Phi44Eps.Proofs.S1112.CutoffData.Limits
import Phi44Eps.Proofs.S1112.CutoffData.Products
import Phi44Eps.Proofs.S1112.CutoffData.Trees
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment

/-!
# The leading terms of `μ_{2,*}` and `μ_{3,*}`

`fixedShapeLeading_of` proves `FixedShapeLeading.Stmt` (paper `paper/phi44eps.tex`, lines 4235 and 4540): "The bounds (e.flow.weakshape) hold in the limit too." For a test function `f` the bounds of the weak region at the
length `N_k` are bounds of `∫ f dμ_{2,R} - 6g_R ∫ f dΠ_R` and of the corresponding difference for `μ_{3,R}`. The integrals and the numbers `g_R`, `χ̄_R` converge.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open CutoffData

section Tests

variable {m : ℕ} {f : (Fin m → Space) → ℝ}

private theorem test_lip (hf : IsLipschitzTest f) (z z' : Fin m → Space) : |f z - f z'| ≤ m * ‖z - z'‖ := by
  refine (hf.2 z z').trans ((sum_le_sum fun i _ => norm_le_pi_norm (z - z') i).trans_eq ?_)
  simp

private theorem test_continuous (hf : IsLipschitzTest f) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := (m : NNReal)) fun z z' => by simpa [Real.dist_eq, dist_eq_norm] using test_lip hf z z').continuous

private theorem test_growth (hf : IsLipschitzTest f) (z : Fin m → Space) : |f z| ≤ (|f 0| + m) * (1 + ‖z‖) := by
  have h := test_lip hf z 0
  rw [sub_zero] at h
  have h1 := abs_sub_abs_le_abs_sub (f z) (f 0)
  nlinarith [abs_nonneg (f 0), norm_nonneg z, mul_nonneg (abs_nonneg (f 0)) (norm_nonneg z), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

private theorem test_pin [NeZero m] (hf : IsLipschitzTest f) (z : Fin m → Space) : f (pinConfig z) = f z := by
  have h : pinConfig z = fun i => z i + -z 0 := funext fun i => sub_eq_add_neg _ _
  rw [h, hf.1]

private theorem test_neg (hf : IsLipschitzTest f) : IsLipschitzTest fun z => -f z :=
  ⟨fun z c => congrArg Neg.neg (hf.1 z c), fun z z' => by rw [neg_sub_neg, abs_sub_comm]; exact hf.2 z z'⟩

private theorem measurable_pin [NeZero m] : Measurable (pinConfig : (Fin m → Space) → _) := by unfold pinConfig; fun_prop

private theorem integral_star [NeZero m] (hf : IsLipschitzTest f) (P : Measure Space) : ∫ z, f z ∂starConfig (fun _ : Fin m => P) = ∫ z, f z ∂Measure.pi fun _ : Fin m => P := by
  rw [starConfig, integral_map measurable_pin.aemeasurable (test_continuous hf).aestronglyMeasurable]
  simp only [test_pin hf]

/-- A bound of a norm is a bound of the integral, with both signs. -/
private theorem abs_shapeIntegral_le {R b : ℝ} (hb : 0 ≤ b) {w : (Fin m → Site) → ℝ} (h : ENNReal.ofReal (shapeIntegral R w f) ≤ ENNReal.ofReal b)
    (h' : ENNReal.ofReal (shapeIntegral R w fun z => -f z) ≤ ENNReal.ofReal b) : |shapeIntegral R w f| ≤ b := by
  have e : shapeIntegral R w (fun z => -f z) = -shapeIntegral R w f := by simp only [shapeIntegral, mul_neg, tsum_neg]
  rw [e] at h'
  exact abs_le.2 ⟨by linarith [(ENNReal.ofReal_le_ofReal_iff hb).1 h'], (ENNReal.ofReal_le_ofReal_iff hb).1 h⟩

end Tests

variable {Cw ε lam : ℝ}

/-- `μ_{2,R}` against its leading term (e.flow.weakshape), at a length at which the law is weak. -/
private theorem quartic_bound {R : ℝ} (H : ShapeSeriesConverge ε 1 lam R) (hR : 0 < R) (hCw : 0 ≤ Cw) (hw : WeakBounds Cw ε 1 lam R) {f : (Fin 4 → Space) → ℝ} (hf : IsLipschitzTest f)
    (h1 : Integrable f (runningShape ε 1 lam R 2)) (h2 : Integrable f (Measure.pi fun _ : Fin 4 => runningProfile ε 1 lam R)) :
    |∫ z, f z ∂runningShape ε 1 lam R 2 - 6 * runningCoupling ε 1 lam R * ∫ z, f z ∂Measure.pi fun _ : Fin 4 => runningProfile ε 1 lam R| ≤ Cw * runningCoupling ε 1 lam R ^ 2 := by
  have hb : 0 ≤ Cw * runningCoupling ε 1 lam R ^ 2 := by positivity
  have s1 := hasSum_shape H hR (n := 2) (by norm_num) (test_continuous hf) h1
  have s2 := hasSum_star (m := 3) H (test_continuous hf) (by simpa only [test_pin hf] using h2)
  rw [integral_star hf] at s2
  have s3 := (s1.sub (s2.mul_left (6 * runningCoupling ε 1 lam R))).tsum_eq
  have h3 : shapeIntegral R (quarticRemainder ε 1 lam R : (Fin 4 → Site) → ℝ) f = _ := (tsum_congr fun x => by rw [quarticRemainder, quarticTree]; ring).trans s3
  rw [← h3]
  exact abs_shapeIntegral_le hb ((le_iSup₂ (f := fun (f : (Fin 4 → Space) → ℝ) (_ : IsLipschitzTest f) => ENNReal.ofReal (shapeIntegral R (quarticRemainder ε 1 lam R) f)) f hf).trans hw.quarticShape)
    ((le_iSup₂ (f := fun (f : (Fin 4 → Space) → ℝ) (_ : IsLipschitzTest f) => ENNReal.ofReal (shapeIntegral R (quarticRemainder ε 1 lam R) f)) _ (test_neg hf)).trans hw.quarticShape)

/-- `μ_{3,R}` against its leading term (e.flow.weakshape), at a length at which the law is weak. -/
private theorem sextic_bound {R : ℝ} (H : ShapeSeriesConverge ε 1 lam R) (hR : 0 < R) (hCw : 0 ≤ Cw) (hw : WeakBounds Cw ε 1 lam R) {f : (Fin 6 → Space) → ℝ} (hf : IsLipschitzTest f)
    (hf1 : ∀ z, |f z| ≤ 1) (h1 : Integrable f (runningShape ε 1 lam R 3)) :
    |∫ z, f z ∂runningShape ε 1 lam R 3 - 36 * scaledChi ε 1 lam R * runningCoupling ε 1 lam R ^ 2 * ∑ B ∈ tripleSplits, ∫ z, f z ∂pairConfig (runningProfile ε 1 lam R) B| ≤
      Cw * runningCoupling ε 1 lam R ^ 3 := by
  have hb : 0 ≤ Cw * runningCoupling ε 1 lam R ^ 3 := by have := H.coupling_pos; positivity
  have s1 := hasSum_shape H hR (n := 3) (by norm_num) (test_continuous hf) h1
  have s2 := hasSum_sum fun B (_ : B ∈ tripleSplits) => hasSum_pair (m := 5) H B (test_continuous hf) hf1
  have s3 := (s1.sub (s2.mul_left (36 * scaledChi ε 1 lam R * runningCoupling ε 1 lam R ^ 2))).tsum_eq
  have h3 : shapeIntegral R (sexticRemainder ε 1 lam R) f = _ := (tsum_congr fun x => by simp only [sexticRemainder, sexticTree, sub_mul, mul_assoc, sum_mul]).trans s3
  rw [← h3]
  have hn : ∀ z, |-f z| ≤ 1 := fun z => by rw [abs_neg]; exact hf1 z
  let F (f : (Fin 6 → Space) → ℝ) (_ : IsLipschitzTest f ∧ ∀ z, |f z| ≤ 1) : ℝ≥0∞ := ENNReal.ofReal (shapeIntegral R (sexticRemainder ε 1 lam R) f)
  exact abs_shapeIntegral_le hb ((le_iSup₂ (f := F) f ⟨hf, hf1⟩).trans hw.sexticShape) ((le_iSup₂ (f := F) _ ⟨test_neg hf, hn⟩).trans hw.sexticShape)

/-- The numbers `χ̄_{N_k}` converge to `χ̄_*`, as `1/χ̄_R` is the total mass of `μ_{1,R}`. -/
private theorem tendsto_scaledChi (H : CriticalLimits Cw ε lam) (hχ : 0 < fixedScaledChi ε) (hP : IsProbabilityMeasure (fixedProfile ε))
    (h1 : fixedShape ε 1 = ENNReal.ofReal (fixedMass ε / cutMass ε 1)⁻¹ • (fixedProfile ε).map displacementConfig) :
    Tendsto (fun k : ℕ => scaledChi ε 1 lam k) atTop (𝓝 (fixedScaledChi ε)) := by
  have hm : fixedShape ε 1 Set.univ = ENNReal.ofReal (fixedScaledChi ε)⁻¹ := by
    rw [h1, Measure.smul_apply, Measure.map_apply measurable_displacementConfig MeasurableSet.univ, Set.preimage_univ, measure_univ, smul_eq_mul, mul_one]
    rfl
  have h := ((H.shape 1 le_rfl) (fun _ => 1) continuous_const ⟨1, 0, fun z => by simp⟩).2.2
  rw [integral_const, smul_eq_mul, mul_one (Measure.real _ _), measureReal_def, hm, ENNReal.toReal_ofReal (by positivity)] at h
  have h2 := h.inv₀ (by positivity)
  rw [inv_inv] at h2
  refine h2.congr' (pos_eventually.mono fun k hk => ?_)
  have h3 : 0 ≤ scaledChi ε 1 lam k := mul_nonneg (Real.rpow_nonneg hk.le _) ENNReal.toReal_nonneg
  rw [integral_const, smul_eq_mul, mul_one (Measure.real _ _), measureReal_def, runningShape_one_mass H.param hk (H.chi_lt_top _ hk), ENNReal.toReal_ofReal (by positivity), inv_inv]

/-- The law of points on two centres converges. -/
private theorem tendsto_pairConfig (H : CriticalLimits Cw ε lam) (hprob : ∀ᶠ k : ℕ in atTop, IsProbabilityMeasure (runningProfile ε 1 lam k)) (B : Finset (Fin 6)) {f : (Fin 6 → Space) → ℝ}
    (hf : Continuous f) (hf1 : ∀ z, |f z| ≤ 1) :
    Tendsto (fun k : ℕ => ∫ z, f z ∂pairConfig (runningProfile ε 1 lam k) B) atTop (𝓝 (∫ z, f z ∂pairConfig (fixedProfile ε) B)) := by
  have hP := H.prob
  have h (i : Fin 6) : Continuous fun p : (Fin 6 → Space) × Space => p.1 i + if i ∈ B then 0 else p.2 := by split_ifs <;> fun_prop
  have hT : Continuous fun p : (Fin 6 → Space) × Space => (pinConfig fun i => p.1 i + if i ∈ B then 0 else p.2 : Fin 6 → Space) := continuous_pi fun i => (h i).sub (h 0)
  have h1 (P : Measure Space) := integral_map (μ := (Measure.pi fun _ : Fin 6 => P).prod P) hT.measurable.aemeasurable hf.aestronglyMeasurable
  simp only [pairConfig, h1]
  exact tendsto_integral_prod hprob H.profile 6 (hf.comp hT) fun _ => hf1 _

/-- The bound of `μ_{2,*}` in the limit. -/
private theorem quartic_limit (H : CriticalLimits Cw ε lam) (hCw : 0 ≤ Cw) (hgl : Tendsto (fun k : ℕ => runningCoupling ε 1 lam k) atTop (𝓝 (fixedCoupling ε)))
    (hser : ∀ᶠ k : ℕ in atTop, ShapeSeriesConverge ε 1 lam k) (hprob : ∀ᶠ k : ℕ in atTop, IsProbabilityMeasure (runningProfile ε 1 lam k)) {f : (Fin 4 → Space) → ℝ}
    (hf : IsLipschitzTest f) :
    Integrable f (fixedShape ε 2) ∧ Integrable f (starConfig fun _ => fixedProfile ε) ∧
      |∫ z, f z ∂fixedShape ε 2 - 6 * fixedCoupling ε * ∫ z, f z ∂starConfig fun _ => fixedProfile ε| ≤ Cw * fixedCoupling ε ^ 2 := by
  have hP := H.prob
  have hc := test_continuous hf
  obtain ⟨a1, a2, a3⟩ := (H.shape 2 (by norm_num)) f hc ⟨_, 1, fun z => (test_growth hf z).trans_eq (by rw [pow_one])⟩
  obtain ⟨b1, b2, b3⟩ := tendsto_integral_pi hprob H.profile 4 hc (test_growth hf)
  refine ⟨a1, (integrable_map_measure hc.aestronglyMeasurable measurable_pin.aemeasurable).2 (by simpa only [Function.comp_def, test_pin hf] using b1), ?_⟩
  rw [integral_star hf]
  refine le_of_tendsto_of_tendsto (a3.sub ((hgl.const_mul 6).mul b3)).abs ((hgl.pow 2).const_mul Cw) ?_
  filter_upwards [hser, pos_eventually, H.bounds, a2, b2] with k k1 k2 k3 k4 k5
  exact quartic_bound k1 k2 hCw k3 hf k4 k5

/-- The bound of `μ_{3,*}` in the limit. -/
private theorem sextic_limit (H : CriticalLimits Cw ε lam) (hCw : 0 ≤ Cw) (hgl : Tendsto (fun k : ℕ => runningCoupling ε 1 lam k) atTop (𝓝 (fixedCoupling ε)))
    (hχl : Tendsto (fun k : ℕ => scaledChi ε 1 lam k) atTop (𝓝 (fixedScaledChi ε))) (hser : ∀ᶠ k : ℕ in atTop, ShapeSeriesConverge ε 1 lam k)
    (hprob : ∀ᶠ k : ℕ in atTop, IsProbabilityMeasure (runningProfile ε 1 lam k)) {f : (Fin 6 → Space) → ℝ} (hf : IsLipschitzTest f) (hf1 : ∀ z, |f z| ≤ 1) :
    |∫ z, f z ∂fixedShape ε 3 - 36 * fixedScaledChi ε * fixedCoupling ε ^ 2 * ∑ B ∈ tripleSplits, ∫ z, f z ∂pairConfig (fixedProfile ε) B| ≤ Cw * fixedCoupling ε ^ 3 := by
  have hc := test_continuous hf
  obtain ⟨-, a2, a3⟩ := (H.shape 3 (by norm_num)) f hc ⟨1, 0, fun z => by simpa using hf1 z⟩
  have b3 := tendsto_finsetSum tripleSplits fun B _ => tendsto_pairConfig H hprob B hc hf1
  refine le_of_tendsto_of_tendsto (a3.sub (((hχl.const_mul 36).mul (hgl.pow 2)).mul b3)).abs ((hgl.pow 3).const_mul Cw) ?_
  filter_upwards [hser, pos_eventually, H.bounds, a2] with k k1 k2 k3 k4
  exact sextic_bound k1 k2 hCw k3 hf hf1 k4

/-- **The leading terms** (lines 4235 and 4540), from the statements of Section 10. -/
theorem fixedShapeLeading_of (h1 : Phi44Eps.FixedPointData.Stmt) (h2 : Phi44Eps.FixedPointUniqueness.partShapes.Stmt) (_h3 : Phi44Eps.FixedPointLimits.partStationary.Stmt)
    (_h4 : Phi44Eps.FixedPointLimits.partInvariance.Stmt) : Phi44Eps.FixedShapeLeading.Stmt := by
  obtain ⟨ε₁, C₁, hε₁, H1⟩ := h1
  obtain ⟨Cw, ε₂, hCw, hε₂, H2⟩ := exists_criticalLimits h2
  let G : ℝ := 2 * Real.pi ^ 2 / 9 + |C₁|
  have hG : 0 ≤ G := by positivity
  refine ⟨Cw * G ^ 2 + Cw * G ^ 3, min (min ε₁ ε₂) (1 / 5), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < 1 / 5 := by simpa only [lt_min_iff] using hlt
  obtain ⟨⟨hy, -⟩, hg, hg0, hP, -, -, -, hone, hm⟩ := H1 ε h0 e1
  have H := H2 ε h0 e2
  have hgl := H.coupling hg0 hm
  have hχ : 0 < fixedScaledChi ε := div_pos (by linarith) (Cutoff.cutMass_pos h0.le e3.le one_pos)
  have hχl := tendsto_scaledChi H hχ hP hone
  have hser : ∀ᶠ k : ℕ in atTop, ShapeSeriesConverge ε 1 (criticalMass ε 1) k := pos_eventually.mono fun k hk => shapeSeries ε 1 _ _ H.param hk (H.chi_lt_top _ hk)
  have hprob : ∀ᶠ k : ℕ in atTop, IsProbabilityMeasure (runningProfile ε 1 (criticalMass ε 1) k) := hser.mono fun _ hk => runningProfile_prob hk
  have hgε : fixedCoupling ε ≤ G * ε := by
    have h := (abs_le.1 hg).2
    have h3 : C₁ * ε ^ 2 ≤ |C₁| * ε := (mul_le_mul_of_nonneg_right (le_abs_self C₁) (sq_nonneg ε)).trans (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _))
    change _ ≤ (2 * Real.pi ^ 2 / 9 + |C₁|) * ε
    rw [add_mul]
    linarith
  refine ⟨fun f hf => ?_, fun f hf hf1 => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := quartic_limit H hCw hgl hser hprob hf
    refine ⟨a1, a2, a3.trans ?_⟩
    calc Cw * fixedCoupling ε ^ 2 ≤ Cw * (G * ε) ^ 2 := by gcongr
      _ = Cw * G ^ 2 * ε ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · refine (sextic_limit H hCw hgl hχl hser hprob hf hf1).trans ?_
    calc Cw * fixedCoupling ε ^ 3 ≤ Cw * (G * ε) ^ 3 := by gcongr
      _ = Cw * G ^ 3 * ε ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end Phi44Eps.Proofs
