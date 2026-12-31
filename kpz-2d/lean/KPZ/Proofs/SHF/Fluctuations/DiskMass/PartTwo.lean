module

public import KPZ.Defs.SHF.FreeEnergy
public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Foundations.Products
public import KPZ.Statements.SHF.Fluctuations
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Basic
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Sets
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Ball
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Upper
import KPZ.Proofs.SHF.Fluctuations.DiskMass.LowerLp
import KPZ.Proofs.SHF.Fluctuations.DiskMass.PartOne
import KPZ.Proofs.SHF.Fluctuations.DiskMass.Bary
import KPZ.Proofs.SHF.Fluctuations.DiskMass.BaryMeas
import KPZ.Proofs.SHF.Fluctuations.DiskMass.HighLaw
import KPZ.Proofs.SHF.Fluctuations.Removal
import KPZ.Proofs.SHF.Fluctuations.TheoremC.PartC
import KPZ.Proofs.SHF.Transfer.Basic
import KPZ.Proofs.SHF.LimitProps.MeanKernel
import KPZ.Proofs.Closed.MeanAndHighValues
import KPZ.Proofs.Strong.Velocity
import KPZ.Proofs.Strong.Units

/-!
# Lemma 6.2(ii) of the SHF paper

Source: `paper-shf/sections/06-fluctuations.tex:90` and `06:139-148`:
"`D_T(d√T) ≥ G_{1/2,T}(x̄,x̄) - 2 log T - C(d) + log Ξ + log Ξ' + log ζ(B_1)` ... By Markov's
inequality and the bounds on the third negative moments, the sum of the three logarithms in
(e.ball.high) is below `-x` with probability at most `Ce^{-x}`. With `x = C(1+z)²` for a larger
constant this is at most half of the former probability, and we obtain (ii)."

Lean route: the pathwise bound `mass_remSet2_ge_bary`; the law `high_law` of `G_{1/2,T}` at the
measurable version of `x̄` (`exists_bary_version`); the high values of
`KPZ.meanAndHighValues` at `T - 1/2`; and the first negative moments of the removal ratios
(`removalBound`) and of `ζ(B_1)` (`ballMass_negMoment`), with Markov's inequality for each of the
three logarithms (`markov_exp`), instead of the third moments.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF.DiskMassProof

/-- **Markov's inequality for `e^{-Y}`**: `P[Y < -a] ≤ e^{-a} E[e^{-Y}]`. -/
theorem markov_exp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hY : Measurable Y) (a : ℝ) {K : ℝ} (hK : ∫⁻ ω, ENNReal.ofReal (Real.exp (-Y ω)) ∂P ≤
      ENNReal.ofReal K) :
    P {ω | Y ω < -a} ≤ ENNReal.ofReal (Real.exp (-a) * K) := by
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (-Y ω))) P :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hY.neg)).aemeasurable
  have h1 := mul_meas_ge_le_lintegral₀ hf (ENNReal.ofReal (Real.exp a))
  have hsub : {ω | Y ω < -a} ⊆
      {ω | ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (Real.exp (-Y ω))} := fun ω hω =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by simp only [mem_ofPred_eq] at hω; linarith))
  have h2 : ENNReal.ofReal (Real.exp a) * P {ω | Y ω < -a} ≤ ENNReal.ofReal K :=
    (le_trans (by gcongr) h1).trans hK
  calc P {ω | Y ω < -a}
      = ENNReal.ofReal (Real.exp (-a)) * (ENNReal.ofReal (Real.exp a) * P {ω | Y ω < -a}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-a)) * ENNReal.ofReal K := by gcongr
    _ ≤ ENNReal.ofReal (Real.exp (-a) * K) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- **Lemma 6.2(ii).** -/
theorem diskMass_partTwo (η : Mollifier) : ∃ C : ℝ, 0 < C ∧
    ∀ d : ℝ, 0 < d → ∃ T₁ Cd : ℝ, 0 < Cd ∧
    ∀ v : ℝ, 0 < v → v ≤ 1 →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ T : ℝ, T₁ ≤ T → ∀ z : ℝ, 0 ≤ z →
      ENNReal.ofReal (Real.exp (-C * (1 + z) ^ 2) / 2) ≤
        P {ω | velocity η (refCutoff v) v P ξ * T +
          z * twoEndedGrowthSize η (refCutoff v) v P ξ (T - 1 / 2) - 2 * Real.log T -
            C * (1 + z) ^ 2 - Cd ≤
          diskLog (kernelFlow η (refCutoff v) v ξ) T (d * Real.sqrt T) ω} := by
  obtain ⟨C₁, T₀, hC₁, hmh⟩ := KPZ.meanAndHighValues η (max 1 1) (le_max_left _ _)
  obtain ⟨CR, hCR, hrem⟩ := removalBound η 1 le_rfl
  obtain ⟨CB, hCB, hball⟩ := ballMass_negMoment η 1 one_pos
  set K₂ := CR 1 + CR 1 + CB with hK₂
  have hK₂0 : 0 < K₂ := by have := hCR 1; positivity
  set C := 3 * C₁ + 3 * |Real.log (2 * K₂)| with hCdef
  refine ⟨C, by positivity, fun d hd => ⟨max (max 3 (d ^ 2)⁻¹) (T₀ + 1 / 2),
    3 + |Real.log (2 * d ^ 2)|, by positivity, ?_⟩⟩
  intro v hv hv1 Ω _ P _ ξ hξ T hT z hz
  have hwn := hξ.toIsWhiteNoise
  set ε := refCutoff v with hεdef
  have hε : 0 < ε := Real.exp_pos _
  have hW : Window 1 ε v := TheoremCProof.window_one hv hv1
  set γ := velocity η ε v P ξ with hγdef
  set A := twoEndedGrowthSize η ε v P ξ with hAdef
  obtain ⟨Cn, cn, _, _, hneg⟩ := Strong.NegativeVelocity.proof η 1 one_pos
  have hγ : γ ≤ 0 := ((hneg Ω P ξ hwn v hv hv1).2.2).trans (by linarith)
  have hT3 : 3 ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT0 : 0 < T := by linarith
  have hTT₀ : T₀ ≤ T - 1 / 2 := by linarith [(le_max_right _ _).trans hT]
  have hdT : 1 ≤ d ^ 2 * T := by
    have := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
    rw [inv_le_iff_one_le_mul₀ (by positivity)] at this
    linarith
  have h1 : 1 ≤ d * Real.sqrt T := by
    have hs : (d * Real.sqrt T) ^ 2 = d ^ 2 * T := by rw [mul_pow, Real.sq_sqrt hT0.le]
    nlinarith [Real.sqrt_nonneg T, mul_pos hd (Real.sqrt_pos.2 hT0)]
  -- the gains
  set μ := diskLaw 1 (T + 1) with hμdef
  have hμ : IsProbabilityMeasure μ := diskLaw_isProb one_pos (by linarith)
  set G0 := gainOf η ε v ξ (Icc 0 T) 0 (T + 1) μ with hG0
  set G1 := gainOf η ε v ξ (remSet1 T) 0 (T + 1) μ with hG1
  set G2 := gainOf η ε v ξ (remSet2 T) 0 (T + 1) μ with hG2
  have hTp : (0 : ℝ) < T + 1 := by linarith
  have hG0m := measurable_gainOf η hwn hε hv.le (measurableSet_Icc : MeasurableSet (Icc 0 T))
    hTp μ
  have hG1m := measurable_gainOf η hwn hε hv.le (measurableSet_remSet1 T) hTp μ
  have hG2m := measurable_gainOf η hwn hε hv.le (measurableSet_remSet2 T) hTp μ
  obtain ⟨hmid0, -, -⟩ := hrem ε v hW Ω P ξ hξ μ hμ (Icc 0 T) 0 (T + 1) (isActiveSet_Icc 0 T)
    hTp 1 le_rfl
  obtain ⟨hmid1, -, -⟩ := hrem ε v hW Ω P ξ hξ μ hμ (remSet1 T) 0 (T + 1)
    (isActiveSet_remSet1 (by linarith)) hTp 1 le_rfl
  have hX0 : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(G0 ω - G1 ω))) ∂P ≤ ENNReal.ofReal (CR 1) := by
    have := (hmid0 0 2 le_rfl (by norm_num) (by linarith) (by norm_num)).2
    simp only [neg_one_mul] at this
    exact this
  have hX1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(G1 ω - G2 ω))) ∂P ≤ ENNReal.ofReal (CR 1) := by
    have := (hmid1 (T - 3 / 2) (T + 1 / 2) (by linarith) (by linarith) (by linarith)
      (by linarith)).2
    simp only [neg_one_mul] at this
    exact this
  -- the ball mass
  set b : Ω → ℝ := fun ω => (ballMass η ε v ξ ω).toReal with hbdef
  have hbm : Measurable fun ω => ballMass η ε v ξ ω :=
    LimitProps.measurable_lintegral_kernelFlow' η hwn hε hv.le (by norm_num)
      ((measurable_unitDisk.comp measurable_fst).mul (measurable_ballInd.comp measurable_snd))
  have hlbm : Measurable fun ω => Real.log (b ω) :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp hbm)
  have hXb : ∫⁻ ω, ENNReal.ofReal (Real.exp (-Real.log (b ω))) ∂P ≤ ENNReal.ofReal CB := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hball v hv hv1 Ω P ξ hξ)
    filter_upwards [ae_ballMass η hwn hε hv.le] with ω ⟨h0, htop⟩
    have hb0 : 0 < b ω := ENNReal.toReal_pos h0.ne' htop.ne
    rw [Real.exp_neg, Real.exp_log hb0, ENNReal.ofReal_inv_of_pos hb0, hbdef,
      ENNReal.ofReal_toReal htop.ne, ENNReal.rpow_neg_one]
  -- the high values at the barycentre
  obtain ⟨X, hXm, hXae⟩ := exists_bary_version η hξ hε hv.le
  set E1 := {ω | γ * T + z * A (T - 1 / 2) < twoEndedHeight η ε v ξ (1 / 2) T (X ω) (X ω) ω}
    with hE1def
  have hE1 : ENNReal.ofReal (Real.exp (-(C₁ * (1 + z) ^ 2))) ≤ P E1 := by
    rw [hE1def, high_law η hξ hε hv.le hT3 hXm]
    have hmhv := (hmh Ω P ξ hξ ε v (Strong.starWindow 1 v hv hv1).2.1 (T - 1 / 2)
      (by linarith)).2 hTT₀ z hz
    calc ENNReal.ofReal (Real.exp (-(C₁ * (1 + z) ^ 2)))
        ≤ ENNReal.ofReal (P.real {ω | γ * (T - 1 / 2) + z * A (T - 1 / 2) <
            twoEndedHeight η ε v ξ 0 (T - 1 / 2) 0 0 ω}) := ENNReal.ofReal_le_ofReal hmhv
      _ = P {ω | γ * (T - 1 / 2) + z * A (T - 1 / 2) <
            twoEndedHeight η ε v ξ 0 (T - 1 / 2) 0 0 ω} :=
          ENNReal.ofReal_toReal (measure_ne_top _ _)
      _ ≤ _ := measure_mono fun ω hω => by
          simp only [mem_ofPred_eq] at hω ⊢
          nlinarith
  -- the three logarithms
  set xx := 3 * (C₁ * (1 + z) ^ 2 + |Real.log (2 * K₂)|) with hxx
  set Rv : Ω → ℝ := fun ω => (G0 ω - G1 ω) + (G1 ω - G2 ω) + Real.log (b ω) with hRv
  have hE2 : P {ω | Rv ω < -xx} ≤ ENNReal.ofReal (Real.exp (-(C₁ * (1 + z) ^ 2)) / 2) := by
    have hsub : {ω | Rv ω < -xx} ⊆ ({ω | G0 ω - G1 ω < -(xx / 3)} ∪
        {ω | G1 ω - G2 ω < -(xx / 3)}) ∪ {ω | Real.log (b ω) < -(xx / 3)} := by
      intro ω hω
      simp only [mem_ofPred_eq, mem_union] at hω ⊢
      by_contra hc
      simp only [not_or, not_lt] at hc
      simp only [hRv] at hω
      linarith [hc.1.1, hc.1.2, hc.2]
    have m0 := markov_exp (hG0m.sub hG1m) (xx / 3) hX0
    have m1 := markov_exp (hG1m.sub hG2m) (xx / 3) hX1
    have m2 := markov_exp hlbm (xx / 3) hXb
    have hsum : P {ω | Rv ω < -xx} ≤ ENNReal.ofReal (Real.exp (-(xx / 3)) * K₂) := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      refine (add_le_add ((measure_union_le _ _).trans (add_le_add m0 m1)) m2).trans ?_
      rw [← ENNReal.ofReal_add (by have := hCR 1; positivity) (by have := hCR 1; positivity),
        ← ENNReal.ofReal_add (by have := hCR 1; positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [hK₂]
      ring
    refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
    have e : Real.exp (-(xx / 3)) = Real.exp (-(C₁ * (1 + z) ^ 2)) *
        Real.exp (-|Real.log (2 * K₂)|) := by
      rw [← Real.exp_add, hxx]
      congr 1
      ring
    have hk : Real.exp (-|Real.log (2 * K₂)|) * K₂ ≤ 1 / 2 := by
      have h1 : Real.exp (-|Real.log (2 * K₂)|) ≤ Real.exp (-Real.log (2 * K₂)) :=
        Real.exp_le_exp.2 (neg_le_neg (le_abs_self _))
      rw [Real.exp_neg (Real.log (2 * K₂)), Real.exp_log (by positivity)] at h1
      calc Real.exp (-|Real.log (2 * K₂)|) * K₂ ≤ (2 * K₂)⁻¹ * K₂ := by gcongr
        _ = 1 / 2 := by field_simp
    rw [e, mul_assoc]
    have := Real.exp_pos (-(C₁ * (1 + z) ^ 2))
    nlinarith
  -- the pathwise bound on `E1 ∩ {R ≥ -x}`
  have hpath : ∀ᵐ ω ∂P, ω ∈ E1 ∩ {ω | Rv ω < -xx}ᶜ →
      ω ∈ {ω | γ * T + z * A (T - 1 / 2) - 2 * Real.log T - C * (1 + z) ^ 2 -
        (3 + |Real.log (2 * d ^ 2)|) ≤ diskLog (kernelFlow η ε v ξ) T (d * Real.sqrt T) ω} := by
    filter_upwards [diskLog_ge η hwn hε hv.le hd hT0 h1, mass_remSet2_ge_bary η hwn hε hv.le hT3,
      ae_mass_lt_top η hwn hε hv.le (measurableSet_remSet2 T) hTp μ,
      ae_ballMass η hwn hε hv.le, hXae] with ω hdisk hbary hfin ⟨hb0, hbtop⟩ hXω
    rintro ⟨hω1, hω2⟩
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt, hE1def] at hω1 hω2 ⊢
    have hmass := hbary hb0 hbtop
    rw [hXω] at hmass
    set H := twoEndedHeight η ε v ξ (1 / 2) T (X ω) (X ω) ω
    set L := (2 * T)⁻¹ * Real.exp (-3) with hL
    have hLpos : 0 < L := by positivity
    have hb : 0 < b ω := ENNReal.toReal_pos hb0.ne' hbtop.ne
    have hG2low : Real.log (b ω) + Real.log L + H ≤ G2 ω := by
      rw [← Real.log_exp H, ← Real.log_mul hb.ne' hLpos.ne',
        ← Real.log_mul (by positivity) (Real.exp_pos _).ne', hG2, gainOf]
      refine Real.log_le_log (by positivity) ?_
      have := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hbtop.ne ENNReal.ofReal_ne_top)
        hfin.ne).2 hmass
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← mul_assoc] at this
    have hlogL : Real.log L = -Real.log 2 - Real.log T - 3 := by
      rw [hL, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
        Real.log_mul (by norm_num) hT0.ne']
      ring
    have hlogdT : Real.log (d ^ 2 * T) = Real.log (d ^ 2) + Real.log T :=
      Real.log_mul (by positivity) hT0.ne'
    have hlog2d : Real.log (2 * d ^ 2) = Real.log 2 + Real.log (d ^ 2) :=
      Real.log_mul (by norm_num) (by positivity)
    have hD1 : diskLog (kernelFlow η ε v ξ) T 1 ω = G0 ω :=
      diskLog_eq_gain η hwn hε hv.le hT0 1 ω
    have hxxC : xx ≤ C * (1 + z) ^ 2 := by
      have h1z : 1 ≤ (1 + z) ^ 2 := by nlinarith
      have := abs_nonneg (Real.log (2 * K₂))
      rw [hxx, hCdef]
      nlinarith
    have habs := le_abs_self (Real.log (2 * d ^ 2))
    simp only [hRv] at hω2
    linarith
  -- conclusion
  have hC₁C : Real.exp (-C * (1 + z) ^ 2) / 2 ≤ Real.exp (-(C₁ * (1 + z) ^ 2)) / 2 := by
    gcongr
    have h1z : 0 ≤ (1 + z) ^ 2 := by positivity
    have : C₁ ≤ C := by rw [hCdef]; nlinarith [abs_nonneg (Real.log (2 * K₂))]
    nlinarith
  refine (ENNReal.ofReal_le_ofReal hC₁C).trans ?_
  refine le_trans ?_ (measure_mono_ae hpath)
  have hsplit : P E1 ≤ P (E1 ∩ {ω | Rv ω < -xx}ᶜ) + P {ω | Rv ω < -xx} := by
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases h : ω ∈ {ω | Rv ω < -xx}
    · exact Or.inr h
    · exact Or.inl ⟨hω, h⟩
  have h2 : ENNReal.ofReal (Real.exp (-(C₁ * (1 + z) ^ 2))) =
      ENNReal.ofReal (Real.exp (-(C₁ * (1 + z) ^ 2)) / 2) +
        ENNReal.ofReal (Real.exp (-(C₁ * (1 + z) ^ 2)) / 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have h3 := (hE1.trans hsplit).trans (add_le_add le_rfl hE2)
  rw [h2] at h3
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h3

end KPZ.SHF.DiskMassProof
