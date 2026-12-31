module

public import Phi44Eps.Defs.S17.Definitions
import Phi44Eps.Proofs.S15.Fluctuations.Main
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.Tangent.Response
import Phi44Eps.Proofs.S9.Size.Torus
import Phi44Eps.Proofs.S9.Size.Amplitude
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Masses.Main
import Phi44Eps.Proofs.S16.Windows.Size
import Phi44Eps.Proofs.Foundations.Suprema.WeightedField
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# First moment of the logarithmically weighted size

The first moment needed at paper line 7181 follows from the observation amplitudes
(line 3033), the fluctuation bound (line 5608) and the supremum estimate
(lines 6109–6115). Only the first moment at a finite base is needed here.
-/

open MeasureTheory Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Shell


private theorem logWeight_one {d : ℝ} (hd : 0 ≤ d) :
    1 ≤ √(Real.log (Real.exp 1 + d)) := by
  apply Real.one_le_sqrt.mpr
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
    (le_add_of_nonneg_right hd)

private theorem tailMoment {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (v : Ω → ℝ) (hv : Measurable v) (hv0 : ∀ ω, 0 ≤ v ω)
    (htail : ∀ t : ℝ, C ≤ t → P.real {ω | t < v ω} ≤ C * Real.exp (-c * t ^ 2)) :
    ∫⁻ ω, ENNReal.ofReal (v ω) ∂P ≤
      ENNReal.ofReal (max 1 C * Real.exp (c * C ^ 2) *
        ∫ t : ℝ, Real.exp (-c * t ^ 2)) := by
  let A := max 1 C * Real.exp (c * C ^ 2)
  have hA : 0 ≤ A := by positivity
  have hb (t : ℝ) (ht : 0 < t) : P.real {ω | t < v ω} ≤ A * Real.exp (-c * t ^ 2) := by
    by_cases h : C ≤ t
    · refine (htail t h).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      exact (le_max_right _ _).trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (by positivity)))
    · have h' : t ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ ht.le (le_of_not_ge h) 2
      have hB : 1 ≤ A * Real.exp (-c * t ^ 2) := by
        dsimp [A]
        rw [mul_assoc, ← Real.exp_add]
        exact one_le_mul_of_one_le_of_one_le (le_max_left _ _)
          (Real.one_le_exp (by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h')]))
      exact (by have := measureReal_le_one (μ := P) (s := {ω | t < v ω}); exact this.trans hB)
  rw [lintegral_eq_lintegral_meas_lt P (ae_of_all _ hv0) hv.aemeasurable]
  calc
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (A * Real.exp (-c * t ^ 2)) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      rw [← ofReal_measureReal (μ := P) (s := {ω | t < v ω})]
      exact ENNReal.ofReal_le_ofReal (hb t ht)
    _ ≤ ∫⁻ t : ℝ, ENNReal.ofReal (A * Real.exp (-c * t ^ 2)) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hc).const_mul A)
        (ae_of_all _ fun t => mul_nonneg hA (Real.exp_pos _).le), integral_const_mul]

private theorem meanCoord {N : ℕ} [NeZero N] {ε s : ℝ} (hs : 0 < s)
    (μ : Measure (TorusField N)) [IsProbabilityMeasure μ] (z : TorusSite N)
    (B : ℝ) (hi : Integrable (fun k => k z) μ)
    (hm : HasAmplitudeMoment μ (torusSourceAmplitude N ε s z) 1 B) :
    s ^ ((3 + alphaExp ε) / 2) * |∫ k, k z ∂μ| ≤ B := by
  have hpt (k : TorusField N) : s ^ ((3 + alphaExp ε) / 2) * |k z| ≤
      1 + torusSourceAmplitude N ε s z k := by
    have hh := le_ciSup (f := fun y : TorusSite N =>
      s ^ ((3 + alphaExp ε) / 2) * |k y| / (1 + torusNorm (y - z) / s))
      (Set.finite_range _).bddAbove z
    rw [sub_self, FiniteSet.torusNorm_zero, zero_div, add_zero, div_one] at hh
    exact hh.trans (le_add_of_nonneg_left zero_le_one)
  have hm' : Integrable (fun k => 1 + torusSourceAmplitude N ε s z k) μ := by
    simpa only [pow_one] using hm.1
  calc
    _ ≤ s ^ ((3 + alphaExp ε) / 2) * ∫ k, |k z| ∂μ :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.rpow_nonneg hs.le _)
    _ = ∫ k, s ^ ((3 + alphaExp ε) / 2) * |k z| ∂μ := (integral_const_mul _ _).symm
    _ ≤ _ := (integral_mono (hi.abs.const_mul _) hm' hpt).trans (by simpa only [pow_one] using hm.2)

/-- A finite-base first moment with the constants chosen as in Section 16. -/
public theorem sizeFirstMoment :
    ForObsSettings fun _ C M _ Rmax =>
      ∀ (R s : ℝ) (h : M.Fld) (x : TorusSite M.N), 4 * M.s₀ ≤ s → s ≤ R → R ≤ Rmax →
        ∫⁻ k, ENNReal.ofReal (M.size s x k) ∂M.obsLaw s (.ofReal R) h ≤
          ENNReal.ofReal (C * (1 + M.size R x h)) := by
  obtain ⟨A₀, a₀, hA₀, ha₀, Hsup⟩ := weightedFieldSupremum
  obtain ⟨Cw, Hfl⟩ := observationFluctuations.exists
  intro K
  obtain ⟨A, hA, Hfl⟩ := Hfl K
  unfold ForStaticConstants at Hfl
  obtain ⟨δ, Hfl⟩ := Hfl.exists
  obtain ⟨gw, Hfl⟩ := Hfl.exists
  filter_upwards [obsMass K, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with c ⟨Cmass, hCmass, gb0, hgb0, Hmass⟩ hc
  have hc0 : 0 < c := hc.1
  let C₁ := K.C + (1 + (8 * c)⁻¹) * Cmass
  obtain ⟨D, Cm, Hamp⟩ := observationSizeTorus C₁
  let G := max 1 A₀ * Real.exp (a₀ * A₀ ^ 2) * ∫ t : ℝ, Real.exp (-a₀ * t ^ 2)
  have hG : 0 ≤ G := mul_nonneg (by positivity) (integral_nonneg fun t => (Real.exp_pos _).le)
  let B := max 1 (Cm 1)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨1 + B + √A * G, by positivity, gb0, hgb0, ?_⟩
  filter_upwards [Hmass, Hfl, eventually_ge_atTop (1 : ℝ)] with Rs ⟨εm, hεm, Hmass⟩ ⟨εf, hεf, Hfl⟩ hRs
  refine ⟨min (min εm (εf / 2)) (1 / 5), by positivity, ?_⟩
  intro M gb Rmax hgb hM R s h x hs hsr hR
  have he : M.ε ≤ 1 / 5 := hM.ε_le.trans (min_le_right _ _)
  have ha := hM.isAdmissible (min_le_right _ _) (one_pos.trans_le hRs)
  have hMs : M.s₀ ≤ s := by linarith [ha.s₀_pos]
  have hs1 : 1 ≤ s := hRs.trans (hM.Rstar_le.trans hMs)
  have hs0 : 0 < s := one_pos.trans_le hs1
  have hR0 : 0 < R := hs0.trans_le hsr
  let μ := M.obsLaw s (.ofReal R) h
  let instShellMomentProb : IsProbabilityMeasure μ := ObsLaws.isProbabilityMeasure_obsLaw ha.param.1 _ _ _
  by_cases hself : s = R
  · subst s
    rw [ObsModel.obsLaw, ObsLaws.obsLaw_self ha.param.1 hR0]
    rw [lintegral_dirac]
    apply ENNReal.ofReal_le_ofReal
    have hsize : 1 ≤ M.size R x h := one_le_obsSize hR0.le x h
    have h1 : 1 ≤ 1 + B + √A * G := by linarith [mul_nonneg (Real.sqrt_nonneg A) hG]
    exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (by linarith) h1)
  have hsR : s < R := lt_of_le_of_ne hsr hself
  have hεf' : M.ε < εf := (hM.ε_le.trans ((min_le_left _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hεf)
  obtain ⟨hi, hmgf, hinc⟩ := Hfl M.ε hM.ε_pos hεf' M.g ha.param.1 M.lam M.N Rmax hM.good s (.ofReal R) h
    (hM.Rstar_le.trans hMs) (hsr.trans hR) (Or.inl ⟨ENNReal.ofReal_le_ofReal hsr, ENNReal.ofReal_le_ofReal hR⟩)
  have Hm := Hmass M gb Rmax hgb { hM with ε_le := hM.ε_le.trans ((min_le_left _ _).trans (min_le_left _ _)) }
  obtain ⟨-, hG0, hGmass⟩ := Hm R (hMs.trans hsr) hR
  have hball := Fluctuations.hasBallMass_of_good (⟨ha.ε_nonneg, he⟩ : M.ε ∈ Set.Icc (0 : ℝ) (1 / 5)) hM.good (C₁ := C₁) (by dsimp [C₁]; exact le_add_of_nonneg_right (by positivity))
  have eqCov (z : TorusSite M.N) : M.cov (.ofReal R) z 0 = twoPoint (torusCutLaw M.N M.ε M.g M.lam R 0) z := by
    rw [ObsModel.cov, ObsModel.covAt, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal hR0, SourceTangent.fieldCov_zero_eq_twoPoint ha.param]
  have hw := Fluctuations.hasWeightedMass_of_row (c := 8 * c) (C := Cmass) (C₁ := C₁) (by positivity) hR0
    (by dsimp [C₁]; exact le_add_of_nonneg_left K.C_pos.le) (fun z => eqCov z ▸ hG0 z)
    (by simpa only [eqCov, mul_comm, ObsModel.α] using hGmass)
  have hb : IsChainBase (ENNReal.ofReal R) h :=
    ⟨ENNReal.ofReal_pos.2 hR0, fun htop => absurd htop ENNReal.ofReal_ne_top⟩
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 M.N M.ε M.g M.lam _ h ha.ε_nonneg he ha.param hb
  have hcs := (mem_chainLengths_ofReal hR0).2 ⟨hs0, hsr⟩
  have hmap : P.map (H s) = μ := Fluctuations.chain_map_obs ha.ε_nonneg he ha.param hb hch hcs
  obtain ⟨-, hamps⟩ := (Hamp M.N M.ε M.g M.lam ha.ε_nonneg he ha.param hM.good.criticalMass_lt hball).1
    s R h hs1 hsR (hR.trans hM.good.le_side) hw Ω P φ H hch
  let q := s ^ ((3 + alphaExp M.ε) / 2)
  have hq : 0 < q := Real.rpow_pos_of_pos hs0 _
  let mean : M.Fld := fun z => ∫ k, k z ∂μ
  let w : M.Fld → M.Fld := fun k z => q * (k z - mean z)
  have hmz (z : TorusSite M.N) : q * |mean z| ≤ B * (1 + M.size R z h) := by
    have hmf : Measurable (fun k : M.Fld => 1 + torusSourceAmplitude M.N M.ε s z k) :=
      ObsSize.measurable_amplitudeFrom.const_add 1
    obtain ⟨hint, hbound⟩ := (hamps z 1 le_rfl).1
    simp only [pow_one] at hint hbound
    have hm : HasAmplitudeMoment μ (torusSourceAmplitude M.N M.ε s z) 1
        (Cm 1 * (1 + (s / R) ^ ((3 - M.α) / 2) * torusSourceAmplitude M.N M.ε R z h)) := by
      simp only [HasAmplitudeMoment, pow_one]
      rw [← hmap]
      exact ⟨(integrable_map_measure hmf.aestronglyMeasurable (hch.measurable_obs s hcs).aemeasurable).2 hint,
        (integral_map (hch.measurable_obs s hcs).aemeasurable hmf.aestronglyMeasurable).trans_le hbound⟩
    apply (meanCoord hs0 μ z _ (hi z) hm).trans
    have hpow : (s / R) ^ ((3 - M.α) / 2) ≤ 1 := Real.rpow_le_one
      (div_nonneg hs0.le hR0.le) ((div_le_one hR0).2 hsr) (by unfold ObsModel.α alphaExp; linarith)
    have hamp0 : 0 ≤ torusSourceAmplitude M.N M.ε R z h :=
      amplitudeFrom_nonneg hR0 fun _ => norm_nonneg _
    have hamp1 : torusSourceAmplitude M.N M.ε R z h ≤ M.size R z h := by
      have hz := (obsSizeShift M.N M.ε R h z z hR0).2
      change 1 + torusSourceAmplitude M.N M.ε R z h ≤ M.size R z h at hz
      linarith
    have h1 := mul_le_mul_of_nonneg_right hpow hamp0
    rw [one_mul] at h1
    exact mul_le_mul (le_max_right _ _) (add_le_add_right (h1.trans hamp1) _) (by positivity) (by positivity)
  let L : TorusSite M.N → ℝ := fun z => √(Real.log (Real.exp 1 + torusNorm (z - x) / s))
  have hL (z : TorusSite M.N) : 1 ≤ L z := logWeight_one (div_nonneg (norm_nonneg _) hs0.le)
  have hmean (z : TorusSite M.N) : q * |mean z| / L z ≤ B * (1 + M.size R x h) := by
    have hsh := (obsSizeShift M.N M.ε R h z x hR0).1
    change M.size R z h ≤ _ * M.size R x h at hsh
    have hL' : √(Real.log (Real.exp 1 + torusNorm (z - x) / R)) ≤ L z := by
      apply Real.sqrt_le_sqrt
      apply Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos _) (div_nonneg (norm_nonneg _) hR0.le))
      exact add_le_add_right (div_le_div_of_nonneg_left (show 0 ≤ torusNorm (z - x) from norm_nonneg _) hs0 hsr) _
    have hsize : 0 ≤ M.size R x h := zero_le_one.trans (one_le_obsSize hR0.le x h)
    apply (div_le_div_of_nonneg_right (hmz z) (zero_le_one.trans (hL z))).trans
    apply (div_le_iff₀ (one_pos.trans_le (hL z))).2
    have h2 := hsh.trans (mul_le_mul_of_nonneg_right hL' hsize)
    have h3 := add_le_add (hL z) h2
    calc
      _ ≤ B * (L z + L z * M.size R x h) := mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hB)
      _ = _ := by ring
  let V : M.Fld → ℝ := fun k => (⨆ z, |w k z| / L z) / √A
  have hV0 (k : M.Fld) : 0 ≤ V k := div_nonneg
    (Real.iSup_nonneg fun z => div_nonneg (abs_nonneg _) (zero_le_one.trans (hL z))) (Real.sqrt_nonneg _)
  have hwmeas : Measurable w := Measurable.of_eval fun z => by dsimp [w]; fun_prop
  have hVmeas : Measurable V := by
    apply Measurable.div_const
    apply Measurable.iSup
    intro z
    have hz : Measurable (fun k : M.Fld => w k z) := (measurable_pi_apply z).comp hwmeas
    exact (continuous_abs.measurable.comp hz).div_const _
  have htail (t : ℝ) (ht : A₀ ≤ t) : μ.real {k | t < V k} ≤ A₀ * Real.exp (-a₀ * t ^ 2) := by
    have htail := Hsup M.N s A hs1 hA M.Fld μ w hwmeas hmgf hinc x t ht
    simpa only [V, lt_div_iff₀ (Real.sqrt_pos.2 hA), L] using htail
  have hV := tailMoment μ hA₀ ha₀ V hVmeas hV0 htail
  have hsizepoint (k : M.Fld) : M.size s x k ≤ 1 + B * (1 + M.size R x h) + √A * V k := by
    change 1 + (⨆ z, q * |k z| / L z) ≤ _
    rw [add_assoc]
    apply add_le_add_right
    apply ciSup_le
    intro z
    have hh : q * |k z| / L z ≤ |w k z| / L z + q * |mean z| / L z := by
      rw [← add_div]
      change _ ≤ (|q * (k z - mean z)| + q * |mean z|) / L z
      rw [abs_mul, abs_of_pos hq, ← mul_add]
      apply div_le_div_of_nonneg_right _ (zero_le_one.trans (hL z))
      apply mul_le_mul_of_nonneg_left _ hq.le
      simpa only [sub_add_cancel] using abs_add_le (k z - mean z) (mean z)
    have hvz : |w k z| / L z ≤ √A * V k := by
      dsimp [V]
      rw [mul_div_cancel₀ _ (Real.sqrt_pos.2 hA).ne']
      exact le_ciSup (f := fun y => |w k y| / L y) (Set.finite_range _).bddAbove z
    exact hh.trans (by linarith [hmean z])
  have hsize0 : 0 ≤ M.size R x h := zero_le_one.trans (one_le_obsSize hR0.le x h)
  have hd : 0 ≤ 1 + B * (1 + M.size R x h) := by positivity
  calc
    _ ≤ ∫⁻ k, ENNReal.ofReal (1 + B * (1 + M.size R x h) + √A * V k) ∂μ :=
      lintegral_mono fun k => ENNReal.ofReal_le_ofReal (hsizepoint k)
    _ = ENNReal.ofReal (1 + B * (1 + M.size R x h)) + ENNReal.ofReal (√A) *
        ∫⁻ k, ENNReal.ofReal (V k) ∂μ := by
      simp_rw [ENNReal.ofReal_add hd (mul_nonneg (Real.sqrt_nonneg _) (hV0 _)),
        ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul _ hVmeas.ennreal_ofReal]
    _ ≤ ENNReal.ofReal (1 + B * (1 + M.size R x h)) + ENNReal.ofReal (√A) * ENNReal.ofReal G := by gcongr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_add hd (mul_nonneg (Real.sqrt_nonneg _) hG)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_nonneg (Real.sqrt_nonneg A) (mul_nonneg hG hsize0)]

end Phi44Eps.Proofs.Shell
