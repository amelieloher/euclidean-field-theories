module

public import Phi44Eps.Proofs.S1112.Covariance.Correlation
public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Defs.S1112.CutoffFixedPoint
import Phi44Eps.Proofs.Main.TheoremA.Main
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Series.Decay
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.CriticalMass.Main

/-!
# The covariance of the fixed point with a cutoff

Paper `paper/phi44eps.tex`, lines 3901–3906. The measure `𝒫_ℓ` is `fixedCutCov ε ℓ`. By (e.fix.cumulants) with `n = 1`, `d²W_*(0)[f^{1/ℓ},q^{1/ℓ}] = ∫∫ f(x)q(x+z) dx d𝒫_ℓ(z)` (`integral_corr_fixedCutCov`).

The statement (e.fix.cumulants) reads `μ_{1,*}`. That `μ_{1,*} = P_*/χ̄_*` (line 3417) follows from Proposition 10.1 for the measures and Theorem A: the total mass of `μ_{1,R} = P_R/χ̄_R` is `1/χ̄_R`, and it converges to that of
`μ_{1,*}`, which is not zero because `y_R` is bounded. So `χ̄_R` converges, and the convergence of `y_R` in Proposition 10.1 is not used.

`exists_limits_shapes` and `runningShape_one_eq` are those of `Phi44Eps/Proofs/S10/Data/Late.lean` and `Measures.lean`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LimitCov

private theorem isLate {K : StaticConstants} {ε : ℝ} (hK : 1 ≤ K.Rstar) (hw : WeakOn K ε 1 (criticalMass ε 1) (Set.Ici K.Rstar)) {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) :
    IsLateSequence K ε (fun _ => 1) (fun _ => criticalMass ε 1) (fun _ => ⊤) N where
  param _ := ⟨one_pos, fun h => by simp at h⟩
  weak _ := hw.mono fun _ hR => hR.1
  late := hN.atTop_div_const (mul_pos (one_pos.trans_le hK) (Real.exp_pos _))
  before := by
    simp only [ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact tendsto_const_nhds

/-- Proposition 10.1 for the measures of the critical field with `g = 1`. -/
theorem exists_limits_shapes (h : FixedPointUniqueness.partShapes.Stmt) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ N : ℕ → ℝ, Tendsto N atTop atTop →
    IsProbabilityMeasure (fixedProfile ε) ∧
    ConvergesPolynomially (fun k => runningProfile ε 1 (criticalMass ε 1) (N k)) (fixedProfile ε) ∧
    ∀ n : ℕ, 1 ≤ n → ConvergesPolynomially (fun k => runningShape ε 1 (criticalMass ε 1) (N k) n) (fixedShape ε n) := by
  obtain ⟨Cw, h1, C, h2⟩ := (h.and criticalMassFlowCritical).exists
  obtain ⟨K, -, ⟨⟨ε₁, hε₁, h1⟩, ε₂, hε₂, h2⟩, -, -, hK⟩ :=
    ((h1.and h2).and (forStaticConstants_bounds Cw one_pos (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).exists
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h0 hlt N hN => ?_⟩
  exact h1 ε h0 (hlt.trans_le (min_le_left _ _)) _ _ _ N (isLate hK (h2 ε h0.le (hlt.trans_le (min_le_right _ _)) 1 one_pos).2.2.1 hN)

/-- `μ_{1,R} = P_R/χ̄_R` (line 3417). -/
private theorem runningShape_one_eq {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    0 < scaledChi ε g lam R ∧ runningShape ε g lam R 1 = ENNReal.ofReal (scaledChi ε g lam R)⁻¹ • (runningProfile ε g lam R).map displacementConfig := by
  have H := shapeSeries ε g lam R hp hR hχ
  refine ⟨mul_pos (Real.rpow_pos_of_pos hR _) H.chi_pos, ?_⟩
  have hb : Function.Bijective FlowSeries.pinnedPair := by
    refine ⟨FlowSeries.pinnedPair_injective, fun x => ⟨x.1 (1 : Fin 2), Subtype.ext (funext fun i => ?_)⟩⟩
    change Fin 2 at i
    fin_cases i
    · exact (x.2 (0 : Fin 2) rfl).symm
    · rfl
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_runningShape, lintegral_smul_measure, lintegral_map hf measurable_displacementConfig, lintegral_runningProfile, smul_eq_mul, ← ENNReal.tsum_mul_left,
    ← (Equiv.ofBijective _ hb).tsum_eq]
  refine tsum_congr fun z => ?_
  have e1 : shapeWeight ε g lam R (FlowSeries.pinnedPair z).1 = (scaledChi ε g lam R)⁻¹ * profileWeight ε g lam R z := by
    have h1 : signedCumulant (cutLaw ε g lam R 0) (FlowSeries.pinnedPair z).1 = twoPoint (cutLaw ε g lam R 0) z :=
      (FlowRunning.cumulant_pair hp hR _).trans rfl
    have h2 := H.chi_pos.ne'
    have h3 := (Real.rpow_pos_of_pos hR (alphaExp ε)).ne'
    have h4 : (((1 : ℕ) : ℝ) * alphaExp ε - 3 * (((1 : ℕ) : ℝ) - 1)) = alphaExp ε := by push_cast; ring
    rw [shapeWeight_fin, h1, h4, profileWeight, scaledChi, Real.rpow_neg hR.le]
    field_simp
    ring
  have e2 : (fun i => scaledSite R ((FlowSeries.pinnedPair z).1 i)) = displacementConfig (scaledSite R z) := by
    funext i
    change Fin 2 at i
    fin_cases i
    · change scaledSite R 0 = 0
      ext k
      simp [scaledSite, siteToSpace]
    · rfl
  have h0 : 0 ≤ (scaledChi ε g lam R)⁻¹ := inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg hR.le _) H.chi_pos.le)
  change ENNReal.ofReal (shapeWeight ε g lam R (FlowSeries.pinnedPair z).1) * f (fun i => scaledSite R ((FlowSeries.pinnedPair z).1 i)) = _
  rw [e1, e2, ENNReal.ofReal_mul h0, mul_assoc]

private theorem continuous_displacementConfig : Continuous displacementConfig := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [displacementConfig] <;> fun_prop

/-- `μ_{1,*} = P_*/χ̄_*` for bounded continuous functions, and `χ̄_* > 0`. -/
theorem exists_fixedShape_one (h : FixedPointUniqueness.partShapes.Stmt) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    IsProbabilityMeasure (fixedProfile ε) ∧ 0 < fixedScaledChi ε ∧
    ∀ (G : (Fin 2 → Space) → ℝ) (M : ℝ), Continuous G → (∀ z, |G z| ≤ M) →
      ∫ z, G z ∂(fixedShape ε 1 : Measure (Fin 2 → Space)) = (fixedScaledChi ε)⁻¹ * ∫ v, G (displacementConfig v) ∂fixedProfile ε := by
  obtain ⟨ε₁, hε₁, H1⟩ := exists_limits_shapes h
  obtain ⟨R₀, hR₀, hA⟩ := criticalPoint
  obtain ⟨c, C, ε₂, -, hC, hε₂, H2⟩ := hA R₀ le_rfl
  refine ⟨min (min ε₁ ε₂) (1 / 10), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ ε < 1 / 10 := by simpa only [lt_min_iff] using hlt
  obtain ⟨hwd, -, -, hbd, -⟩ := H2 ε h0 e2 1 one_pos
  have hp : IsFlowParam ε 1 (criticalMass ε 1) := ⟨h0.le, e3.le, one_pos, fun h => by simp at h⟩
  have hP := (H1 ε h0 e1 (fun k => k) tendsto_natCast_atTop_atTop).1
  have hm : 0 < cutMass ε 1 := div_pos (Real.rpow_pos_of_pos one_pos _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith))
  set χ : ℝ → ℝ := scaledChi ε 1 (criticalMass ε 1)
  have hχ (R : ℝ) (hR : 0 < R) := runningShape_one_eq hp hR (hwd.cutSusceptibility_lt_top R hR)
  -- the integrals along a sequence of lengths
  have key (N : ℕ → ℝ) (hN : Tendsto N atTop atTop) (G : (Fin 2 → Space) → ℝ) (M : ℝ) (hG : Continuous G) (hM : ∀ z, |G z| ≤ M) :
      Tendsto (fun k => (χ (N k))⁻¹ * ∫ v, G (displacementConfig v) ∂runningProfile ε 1 (criticalMass ε 1) (N k)) atTop (𝓝 (∫ z, G z ∂(fixedShape ε 1 : Measure (Fin 2 → Space)))) ∧
      Tendsto (fun k => ∫ v, G (displacementConfig v) ∂runningProfile ε 1 (criticalMass ε 1) (N k)) atTop (𝓝 (∫ v, G (displacementConfig v) ∂fixedProfile ε)) := by
    obtain ⟨-, a1, a2⟩ := H1 ε h0 e1 N hN
    refine ⟨((a2 1 le_rfl) G hG ⟨M, 0, fun z => by simpa using hM z⟩).2.2.congr' ?_, (a1 _ (hG.comp continuous_displacementConfig) ⟨M, 0, fun z => by simpa using hM _⟩).2.2⟩
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    obtain ⟨b1, b2⟩ := hχ _ hk
    rw [b2, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 b1.le), smul_eq_mul]
    congr 1
    exact integral_map measurable_displacementConfig.aemeasurable hG.measurable.aestronglyMeasurable
  -- the total mass
  set m := ∫ _z, (1 : ℝ) ∂(fixedShape ε 1 : Measure (Fin 2 → Space)) with hmdef
  have hinv (N : ℕ → ℝ) (hN : Tendsto N atTop atTop) : Tendsto (fun k => (χ (N k))⁻¹) atTop (𝓝 m) := by
    obtain ⟨a1, a2⟩ := key N hN (fun _ => 1) 1 continuous_const fun _ => by simp
    have e : ∫ _v, (1 : ℝ) ∂fixedProfile ε = 1 := by simp
    rw [e] at a2
    have a3 := a1.div a2 one_ne_zero
    rw [div_one] at a3
    refine a3.congr' ?_
    filter_upwards [a2.eventually_ne one_ne_zero] with k hk
    exact mul_div_cancel_right₀ _ hk
  have hmpos : 0 < m := by
    set B := 1 + C * (C * (ε + 1)) with hB
    have hB0 : 0 < B := by positivity
    have hle : cutMass ε 1 / B ≤ m := by
      refine ge_of_tendsto (hinv _ tendsto_natCast_atTop_atTop) ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop R₀] with k hk
      have hk0 : 0 < (k : ℝ) := hR₀.trans_le hk
      obtain ⟨-, c2, -, -, -, -, c7⟩ := hbd k hk
      have hlog : 0 ≤ Real.log (k / R₀) := Real.log_nonneg ((one_le_div hR₀).2 hk)
      have c8 : (1 + Real.log (k / R₀))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have c9 : runningMass ε 1 (criticalMass ε 1) k ≤ B := by
        have c10 : ε + (1 + Real.log (k / R₀))⁻¹ ≤ ε + 1 := by linarith
        have c11 := mul_le_mul_of_nonneg_left (c7.trans (mul_le_mul_of_nonneg_left c10 hC.le)) hC.le
        linarith
      rw [runningMass_eq_mul_scaledChi] at c9
      have d1 := (hχ k hk0).1
      rw [← one_div, div_le_div_iff₀ hB0 d1, one_mul]
      exact c9
    exact (div_pos hm hB0).trans_le hle
  have hfix : fixedScaledChi ε = m⁻¹ := by
    have h1 : Tendsto (fun R : ℝ => runningMass ε 1 (criticalMass ε 1) R) atTop (𝓝 (cutMass ε 1 * m⁻¹)) := by
      refine tendsto_of_seq_tendsto fun N hN => ?_
      refine (((hinv N hN).inv₀ hmpos.ne').const_mul (cutMass ε 1)).congr fun k => ?_
      rw [inv_inv, ← runningMass_eq_mul_scaledChi]
      rfl
    rw [fixedScaledChi, fixedMass, h1.limUnder_eq, mul_div_cancel_left₀ _ hm.ne']
  refine ⟨hP, hfix ▸ inv_pos.2 hmpos, fun G M hG hM => ?_⟩
  obtain ⟨a1, a2⟩ := key _ tendsto_natCast_atTop_atTop G M hG hM
  rw [hfix, inv_inv]
  exact tendsto_nhds_unique a1 ((hinv _ tendsto_natCast_atTop_atTop).mul a2)

/-! ### The measures `𝒫_ℓ` -/

variable {ε : ℝ} {f q : Space → ℝ}

theorem isCc_dilate (ε : ℝ) (hf : IsCc f) {s : ℝ} (hs : 0 < s) : IsCc (dilateTest ε s f) :=
  ⟨continuous_const.mul (hf.1.comp (continuous_const_smul _)), (hf.2.comp_smul (inv_ne_zero hs.ne')).mul_left⟩

/-- `corr f^{1/ℓ} q^{1/ℓ} (v) = ℓ^α corr f q (ℓv)`. -/
theorem corr_dilate (ε : ℝ) (f q : Space → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (v : Space) :
    corr (dilateTest ε ℓ⁻¹ f) (dilateTest ε ℓ⁻¹ q) v = ℓ ^ alphaExp ε * corr f q (ℓ • v) := by
  have h1 := Measure.integral_comp_smul (volume : Measure Space) (fun a => f a * q (a + ℓ • v)) ℓ
  rw [finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity), smul_eq_mul] at h1
  have hpow : ℓ⁻¹ ^ (-((3 + alphaExp ε) / 2)) * ℓ⁻¹ ^ (-((3 + alphaExp ε) / 2)) * (ℓ ^ 3)⁻¹ = ℓ ^ alphaExp ε := by
    rw [Real.inv_rpow hℓ.le, ← Real.rpow_neg hℓ.le, neg_neg, ← Real.rpow_add hℓ, ← Real.rpow_natCast ℓ 3, ← Real.rpow_neg hℓ.le, ← Real.rpow_add hℓ]
    congr 1
    push_cast
    ring
  rw [← hpow, mul_assoc _ (ℓ ^ 3)⁻¹, show (ℓ ^ 3)⁻¹ * corr f q (ℓ • v) = ∫ a, f (ℓ • a) * q (ℓ • a + ℓ • v) from h1.symm, corr, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [dilateTest, inv_inv, smul_add]
  ring

theorem integral_fixedCutCov (h0 : 0 ≤ fixedScaledChi ε) {ℓ : ℝ} (hℓ : 0 < ℓ) {ψ : Space → ℝ} (hψ : Continuous ψ) :
    ∫ z, ψ z ∂fixedCutCov ε ℓ = fixedScaledChi ε * ℓ ^ alphaExp ε * ∫ z, ψ (ℓ • z) ∂fixedProfile ε := by
  rw [fixedCutCov, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, integral_map (by fun_prop) hψ.aestronglyMeasurable]

/-- `d²W_*(0)[f^{1/ℓ},q^{1/ℓ}] = ∫ corr f q d𝒫_ℓ` (line 3904). -/
theorem exists_integral_corr_fixedCutCov (h : FixedPointUniqueness.partShapes.Stmt) (h' : FixedPointCumulants.Stmt) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    IsProbabilityMeasure (fixedProfile ε) ∧ 0 < fixedScaledChi ε ∧ ∀ f q : Space → ℝ, IsCc f → IsCc q → ∀ ℓ : ℝ, 0 < ℓ →
      ∫ z, corr f q z ∂fixedCutCov ε ℓ = fixedWDeriv ε 0 ![dilateTest ε ℓ⁻¹ f, dilateTest ε ℓ⁻¹ q] := by
  obtain ⟨ε₁, hε₁, H1⟩ := exists_fixedShape_one h
  obtain ⟨ε₂, hε₂, H2⟩ := h'
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h0 hlt => ?_⟩
  obtain ⟨hP, hχ, H1⟩ := H1 ε h0 (hlt.trans_le (min_le_left _ _))
  refine ⟨hP, hχ, fun f q hf hq ℓ hℓ => ?_⟩
  have hF := isCc_dilate ε hf (inv_pos.2 hℓ)
  have hQ := isCc_dilate ε hq (inv_pos.2 hℓ)
  set F := dilateTest ε ℓ⁻¹ f
  set Q := dilateTest ε ℓ⁻¹ q
  have hFQ := isCc_corr hF hQ
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖corr F Q x‖ ≤ M := hFQ.1.bounded_above_of_compact_support hFQ.2
  have e1 : fixedWDeriv ε 0 ![F, Q] = (-1) ^ (1 - 1) * fixedScaledChi ε ^ (2 * 1) * ∫ z, (∫ a : Space, ∏ i, (![F, Q] : Fin 2 → Space → ℝ) i (a + z i)) ∂(fixedShape ε 1 : Measure (Fin 2 → Space)) :=
    (H2 ε h0 (hlt.trans_le (min_le_right _ _)) 1 le_rfl ![F, Q] fun i => by
      change Fin 2 at i
      fin_cases i
      · exact hF
      · exact hQ).2
  have e2 (z : Fin 2 → Space) : ∫ a : Space, ∏ i, (![F, Q] : Fin 2 → Space → ℝ) i (a + z i) = corr F Q (z 1 - z 0) := by
    refine (integral_congr_ae (ae_of_all _ fun a => ?_)).trans (integral_add_right_eq_self (μ := (volume : Measure Space)) (fun a => F a * Q (a + (z 1 - z 0))) (z 0))
    simp [Fin.prod_univ_two, add_assoc]
  simp only [e2] at e1
  rw [H1 (fun z => corr F Q (z 1 - z 0)) M (hFQ.1.comp (by fun_prop)) fun z => hM _] at e1
  have e3 (v : Space) : corr F Q (displacementConfig v 1 - displacementConfig v 0) = ℓ ^ alphaExp ε * corr f q (ℓ • v) := by
    rw [← corr_dilate ε f q hℓ]
    simp [displacementConfig, F, Q]
  simp only [e3] at e1
  rw [e1, integral_fixedCutCov hχ.le hℓ (isCc_corr hf hq).1, integral_const_mul, Nat.sub_self, pow_zero, one_mul, mul_one]
  field_simp

end Phi44Eps.Proofs.LimitCov
