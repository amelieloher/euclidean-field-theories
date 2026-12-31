module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Statements.S1112.ScalingStatements
public import Phi44Eps.Proofs.S1112.Shifted.Weights
import Phi44Eps.Proofs.S1112.Shifted.Compact
import Phi44Eps.Proofs.S1112.Shifted.Monotone
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# The pointwise bound of `𝒫_r`

`cutoffFixedPointDataDensity_of` proves `CutoffFixedPointData.partDensity.Stmt` (paper `paper/phi44eps.tex`, lines 4278–4282 and 4303). `𝒫_r` increases with `r`, and by (e.scal.cov) its limit is `𝒜(ε)𝒢(x)dx` with `𝒜(ε) ≤ 1`. The
constant in `𝒢(x) ≤ C|x|^{α-3}` is `Γ(1/2)`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Shifted

theorem one_le_gamma {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) : 1 ≤ Real.Gamma s :=
  Real.Gamma_one.symm.le.trans (Real.Gamma_strictAntiOn_Ioc.antitoneOn ⟨hs, hs1⟩ ⟨one_pos, le_rfl⟩ hs1)

variable {ε : ℝ}

theorem rieszKernel_bounds (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 5) (x : Space) : 0 ≤ rieszKernel ε x ∧ rieszKernel ε x ≤ Real.Gamma (1 / 2) * ‖x‖ ^ (alphaExp ε - 3) := by
  have hα : alphaExp ε = (3 + ε) / 2 := rfl
  have a1 : 0 < Real.Gamma ((3 - alphaExp ε) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have a2 : Real.Gamma ((3 - alphaExp ε) / 2) ≤ Real.Gamma (1 / 2) :=
    Real.Gamma_strictAntiOn_Ioc.antitoneOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have a3 : 1 ≤ Real.Gamma (alphaExp ε / 2) := one_le_gamma (by linarith) (by linarith)
  have a4 : (1 : ℝ) ≤ 2 ^ alphaExp ε := Real.one_le_rpow (by norm_num) (by linarith)
  have a5 : (1 : ℝ) ≤ Real.pi ^ (3 / 2 : ℝ) := Real.one_le_rpow (by linarith [Real.two_le_pi]) (by norm_num)
  have a6 : 1 ≤ 2 ^ alphaExp ε * Real.pi ^ (3 / 2 : ℝ) * Real.Gamma (alphaExp ε / 2) := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a4 a5) a3
  refine ⟨mul_nonneg (div_nonneg a1.le (by linarith)) (Real.rpow_nonneg (norm_nonneg _) _), mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)⟩
  exact (div_le_self a1.le a6).trans a2

theorem ofReal_rieszKernel_le (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 5) (x : Space) :
    ENNReal.ofReal (rieszKernel ε x) ≤ ENNReal.ofReal (Real.Gamma (1 / 2)) * power (3 - alphaExp ε) x := by
  have hg : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  refine (ENNReal.ofReal_le_ofReal (rieszKernel_bounds h0 h1 x).2).trans ?_
  rw [ENNReal.ofReal_mul hg.le, power, neg_sub]
  refine mul_le_mul_right ?_ _
  rcases eq_or_ne x 0 with rfl | hx
  · rw [enorm_zero, ENNReal.zero_rpow_of_neg (by unfold alphaExp; linarith)]
    exact le_top
  · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hx)]

theorem measurable_rieszKernel (ε : ℝ) : Measurable (rieszKernel ε) := by unfold rieszKernel; fun_prop

/-- The measure `𝒢(x)dx`. -/
@[expose] noncomputable def rieszMeasure (ε : ℝ) : Measure Space := volume.withDensity fun x => ENNReal.ofReal (rieszKernel ε x)

private theorem isLocallyFinite_rieszMeasure (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 5) : IsLocallyFiniteMeasure (rieszMeasure ε) := by
  refine ⟨fun x => ⟨{z : Space | ‖z‖ < ‖x‖ + 1}, (isOpen_lt continuous_norm continuous_const).mem_nhds (lt_add_one ‖x‖), ?_⟩⟩
  rw [rieszMeasure, withDensity_apply _ (isOpen_lt continuous_norm continuous_const).measurableSet]
  refine (lintegral_mono fun z => ofReal_rieszKernel_le h0 h1 z).trans_lt ?_
  rw [lintegral_const_mul _ (measurable_power _)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((inner_le (by unfold alphaExp; linarith) (by positivity)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top innerConst_lt_top))

end Shifted

open Shifted

/-- **The pointwise bound of `𝒫_r`** (e.ampl.density, lines 4278–4303). -/
theorem cutoffFixedPointDataDensity_of (h1 : Phi44Eps.FixedPointUniqueness.partShapes.Stmt) (h2 : Phi44Eps.CutoffFixedPointData.partMass.Stmt)
    (_h3 : Phi44Eps.CutoffFixedPointData.partMoments.Stmt) (_h4 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt) (_h5 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt)
    (h6 : Phi44Eps.LimitCovariance.Stmt) : Phi44Eps.CutoffFixedPointData.partDensity.Stmt := by
  obtain ⟨ε₁, hε₁, H1⟩ := exists_fixedCutCov_mono h1
  obtain ⟨C, ε₂, hε₂, H2⟩ := h2
  obtain ⟨_, ε₃, hε₃, H6⟩ := h6
  refine ⟨max 4 (Real.Gamma (1 / 2)), min (min ε₁ (min ε₂ ε₃)) (min (1 / 5) (1 / (|C| + 1))), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨e1, e2, e3⟩, e4, e5⟩ : (ε < ε₁ ∧ ε < ε₂ ∧ ε < ε₃) ∧ ε < 1 / 5 ∧ ε < 1 / (|C| + 1) := by simpa only [lt_min_iff] using hlt
  obtain ⟨hχ, Hm⟩ := H1 ε h0 e1
  obtain ⟨y1, y2, -, hP, -, Hr⟩ := H2 ε h0 e2
  obtain ⟨-, -, hA, -, Hl⟩ := H6 ε h0 e3
  have hα : alphaExp ε = (3 + ε) / 2 := rfl
  have hfin (r : ℝ) (hr : 0 < r) : IsFiniteMeasure (fixedCutCov ε r) := ⟨by rw [(Hr r hr).1]; exact ENNReal.ofReal_lt_top⟩
  have hmono (r r' : ℝ) (hr : 0 < r) (hrr : r ≤ r') : fixedCutCov ε r ≤ fixedCutCov ε r' := Hm r r' hr hrr (hfin r hr) (hfin r' (hr.trans_le hrr))
  refine ⟨hmono, fun r hr => ?_, fun x => ⟨(rieszKernel_bounds h0.le e4.le x).1, (rieszKernel_bounds h0.le e4.le x).2.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))⟩, fun r hr x => ?_⟩
  · have := hfin r hr
    have := isLocallyFinite_rieszMeasure h0.le e4.le
    change fixedCutCov ε r ≤ rieszMeasure ε
    refine le_of_forall_isCc fun ψ hψ hψ0 => ?_
    obtain ⟨b1, b2⟩ := Hl ψ hψ
    obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖ψ x‖ ≤ M := hψ.1.bounded_above_of_compact_support hψ.2
    have hpos : ∀ x, 0 ≤ ψ x * rieszKernel ε x := fun x => mul_nonneg (hψ0 x) (rieszKernel_bounds h0.le e4.le x).1
    have hlim : ∫⁻ x, ENNReal.ofReal (ψ x) ∂rieszMeasure ε = ENNReal.ofReal (∫ x, ψ x * rieszKernel ε x) := by
      rw [ofReal_integral_eq_lintegral_ofReal b1 (.of_forall hpos), rieszMeasure,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_rieszKernel ε).ennreal_ofReal hψ.1.measurable.ennreal_ofReal]
      refine lintegral_congr fun x => ?_
      rw [Pi.mul_apply, mul_comm, ENNReal.ofReal_mul (hψ0 x)]
    have hform (l : ℝ) (hl : 0 < l) : ∫⁻ x, ENNReal.ofReal (ψ x) ∂fixedCutCov ε l = ENNReal.ofReal (fixedScaledChi ε * l ^ alphaExp ε * ∫ z, ψ (l • z) ∂fixedProfile ε) := by
      have hi : Integrable (fun z => ψ (l • z)) (fixedProfile ε) := .of_bound (hψ.1.comp (continuous_const_smul l)).aestronglyMeasurable M (.of_forall fun z => hM _)
      rw [lintegral_fixedCutCov ε l hψ.1.measurable.ennreal_ofReal, ENNReal.ofReal_mul (mul_nonneg hχ.le (Real.rpow_nonneg hl.le _)),
        ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z => hψ0 _)]
    have h7 : ∫⁻ x, ENNReal.ofReal (ψ x) ∂fixedCutCov ε r ≤ ENNReal.ofReal (amplitude ε * ∫ x, ψ x * rieszKernel ε x) := by
      refine ge_of_tendsto (ENNReal.tendsto_ofReal b2) ?_
      filter_upwards [eventually_ge_atTop r] with l hl
      rw [← hform l (hr.trans_le hl)]
      exact lintegral_mono' (hmono r l hr hl) le_rfl
    rw [hlim]
    exact h7.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (integral_nonneg hpos) hA))
  · have := hfin r hr
    set y := fixedMass ε
    have hd : 0 < cutMass ε r := div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos (by linarith))
    have hy : y ≤ 2 := by
      rw [lt_div_iff₀ (by positivity)] at e5
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) h0.le]
    have hm : (fixedCutCov ε r).real Set.univ = y / cutMass ε r := by rw [measureReal_def, (Hr r hr).1, ENNReal.toReal_ofReal (by positivity)]
    have hk (z : Space) : spaceHeatKernel r z ≤ r ^ (-3 : ℝ) := by
      have k1 : (4 * Real.pi * r ^ 2) ^ (-(3 / 2) : ℝ) ≤ (r ^ 2) ^ (-(3 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (le_mul_of_one_le_left (by positivity) (by linarith [Real.two_le_pi])) (by norm_num)
      have k2 : (r ^ 2) ^ (-(3 / 2) : ℝ) = r ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        norm_num
      have k3 : Real.exp (-(‖z‖ ^ 2 / (4 * r ^ 2))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
      exact (mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) k3).trans (k1.trans_eq k2)
    have hb (z : Space) : ‖cutDensity ε r (x - z)‖ ≤ 2 * cutMass ε r * r ^ (-3 : ℝ) := by
      rw [cutDensity, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by linarith) hd.le) (spaceHeatKernel_nonneg _ _))]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hd.le) (hk _) (spaceHeatKernel_nonneg _ _) (by positivity)
    refine (le_abs_self _).trans ((norm_integral_le_of_norm_le_const (.of_forall hb)).trans ?_)
    rw [hm]
    have hr3 : 0 ≤ r ^ (-3 : ℝ) := Real.rpow_nonneg hr.le _
    calc 2 * cutMass ε r * r ^ (-3 : ℝ) * (y / cutMass ε r) = 2 * y * r ^ (-3 : ℝ) := by field_simp
      _ ≤ max 4 (Real.Gamma (1 / 2)) * r ^ (-3 : ℝ) := mul_le_mul_of_nonneg_right ((by linarith : 2 * y ≤ 4).trans (le_max_left _ _)) hr3

end Phi44Eps.Proofs
