module

public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Statements.S1112.ScalingFacts
public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S1112.Rate.LaplacePair
import Phi44Eps.Proofs.S1112.Rate.Uniform
import Phi44Eps.Proofs.S1112.Moments.Weighted
import Phi44Eps.Proofs.S5.Threshold.Divergence

/-!
# Proposition 11.5, the Laplace transform

Paper lines 3944–3946 and 4058–4072. The coupling comparison gives the
estimate between two finite lengths. Letting the second length tend to
infinity gives the rate to the scaling-limit law.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

open AverageRates ScalingMoments

theorem averageRateLaplace_of (h1 : Phi44Eps.ObservationCoupling.Stmt)
    (h2 : Phi44Eps.FixedPointRate.Stmt) (h3 : Phi44Eps.RescaledSecondMoment.Stmt)
    (h4 : Phi44Eps.ScalingLimitExists.Stmt) (_h5 : Phi44Eps.FixedPointLimits.partLipschitz.Stmt)
    (_h6 : Phi44Eps.CutoffFixedPointData.partMass.Stmt) : Phi44Eps.AverageRate.partLaplace.Stmt := by
  obtain ⟨Cobs, co, Ro, hco, hRo, Hobs⟩ := h1
  obtain ⟨Rr, hRr, Hr⟩ := h2
  obtain ⟨Cχ, Rχ, εχ, hCχ, hRχ, hεχ, Hχ⟩ := exists_cutSusceptibility_le
  obtain ⟨Cm, εm, hεm, Hm⟩ := h3
  obtain ⟨εl, hεl, Hl⟩ := h4
  let Rb := max (max Ro Rr) Rχ
  have hRb1 : 1 ≤ Rb := hRχ.trans (le_max_right _ _)
  have hRb := one_pos.trans_le hRb1
  obtain ⟨cr, hcr, Hr⟩ := Hr Rb ((le_max_right _ _).trans (le_max_left _ _))
  let cb := max co cr
  have hcb : 0 < cb := hco.trans_le (le_max_left _ _)
  obtain ⟨εr, Cr, Ca, hεr, Hr⟩ := Hr cb (le_max_right _ _)
  obtain ⟨εo, hεo, Hobs⟩ := Hobs cb (le_max_left _ _) Rb ((le_max_left _ _).trans (le_max_left _ _))
  let εb := min (1 / 5) (min εχ (min εo (min εr (min εm εl))))
  have hεb : 0 < εb := by dsimp [εb]; positivity
  let W (a : ℝ) := 27 * a ^ 3 * a * Cχ
  let K (a : ℝ) := Real.exp (2 * (Cm a * a ^ 2))
  let C₀ (a : ℝ) := (4 * (max (Cobs 2) 0 * W a ^ 2) +
    2 * ((a * max (Ca a) 0) ^ 2 * ((2 + a) ^ 160 * (1 + max (Cobs 160) 0))) + 4 * K a) / 2
  refine ⟨fun a => C₀ (max a 1), cb, Rb, hcb, hRb, fun c₁ hc₁ Rstar hRs => ⟨εb, hεb, ?_⟩⟩
  intro ε hε0 hεb' g hg a₀ f hf₀ R hRg
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε0.le, hεb'.le.trans (min_le_left _ _)⟩
  have heχ : ε < εχ := hεb'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have heo : ε < εo := hεb'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have her : ε < εr := hεb'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hem : ε < εm := hεb'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hel : ε < εl := hεb'.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  obtain ⟨hrate, Hr⟩ := Hr ε hε0 her
  obtain ⟨hw, Hr⟩ := Hr g hg
  have hgb : IsFerroParam g (-criticalMass ε g) := (susceptibilityThresholdDivergence ε hε g hg).1
  obtain ⟨Ω, m, P, η, hP, hηm, hη, hAmp, Hcouple⟩ := Hobs ε hε0 heo
  let a := max a₀ 1
  have ha : 1 ≤ a := le_max_right _ _
  have ha0 := zero_le_one.trans ha
  have hf : IsC2Test a f :=
    ⟨hf₀.1, fun x hx => hf₀.2.1 x ((le_max_left _ _).trans_lt hx),
      fun i hi x => (hf₀.2.2 i hi x).trans (le_max_left _ _)⟩
  have hcc : IsCc f := ⟨hf.1.continuous, hf.isC2c.2⟩
  have hcube := cube_of_test hf
  have hM := abs_le_of_jet hf.2.2
  have hccabs : IsCc (fun x => |f x|) := cc_of_cube hf.1.continuous.abs (fun x hx => by
    rw [hcube x hx, abs_zero])
  have hcubeabs : SupportedInCube a (fun x => |f x|) := fun x hx => by
    change |f x| = 0
    rw [hcube x hx, abs_zero]
  have hMabs (x : Space) : abs (abs (f x)) ≤ a := by rw [abs_abs]; exact hM x
  have hmom := (Hm ε hε0 hem a a (fun x => |f x|) hccabs hcubeabs hMabs).1 g hg
  let A := lateLength Rb ε g
  let D := lateError cb Rb ε g
  have hApos : 0 < A := length_pos hRb
  have hRBA : Rb ≤ A := by
    have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((le_div_iff₀ hε0).2 (by linarith [hε.2]))
    have hpl : 0 ≤ Real.posLog (ε / (min g 1).toReal) := Real.posLog_nonneg
    change Rb ≤ Rb * Real.exp (3 / ε * (Real.log (1 / ε) + Real.posLog (ε / (min g 1).toReal)))
    exact le_mul_of_one_le_right hRb.le (Real.one_le_exp (by positivity))
  have hRbase : A ≤ R := (length_mono hRs).trans hRg
  have h1r (r : ℝ) (hr : A ≤ r) : 1 ≤ r := hRb1.trans (hRBA.trans hr)
  have hDpos (r : ℝ) (hr : A ≤ r) : 0 < D r := by
    change 0 < ε ^ 2 * (r / A) ^ (-rateExp cb ε)
    exact mul_pos (pow_pos hε0 2) (Real.rpow_pos_of_pos (div_pos (hApos.trans_le hr) hApos) _)
  have hEB (r : ℝ) (hr : A ≤ r) (s : ℝ) :=
    critical_exp_bound hε hgb (h1r r hr) hcube s (hmom r (h1r r hr)).2
  have hE2 (r : ℝ) (hr : A ≤ r) :
      Integrable (fun φ => Real.exp (rescaledField ε r f φ) ^ 2) (criticalLaw ε g) ∧
        ∫ φ, Real.exp (rescaledField ε r f φ) ^ 2 ∂criticalLaw ε g ≤ K a := by
    have h := hEB r hr 2
    have he (φ : Field) : Real.exp (rescaledField ε r f φ) ^ 2 = Real.exp (2 * rescaledField ε r f φ) := by
      rw [pow_two, ← Real.exp_add, two_mul]
    simp only [he]
    refine ⟨h.1, h.2.trans_eq ?_⟩
    congr 1
    ring
  have hweight (r : ℝ) (hr : A ≤ r) :
      ∑' z, influenceWeight ε g r a f z ≤ ENNReal.ofReal (W a) := by
    have hu := weight_mass_le hε hgb (h1r r hr) hM hCχ (Hχ ε hε0 heχ g hg r ((le_max_right (max Ro Rr) Rχ).trans (hRBA.trans hr))) (a := a)
    simpa only [W, max_eq_left ha] using hu
  let q := a⁻¹ • f
  have hq : IsLocalTest a 0 q := local_test_of_ball hf ha
  have hrbound (r : ℝ) (hr : A ≤ r) (h : Space → ℝ) (hh : IsC2Source h) :
      |runningWDeriv ε g (criticalMass ε g) r h ![q] - fixedWDeriv ε h ![q]| ≤
        max (Ca a) 0 * D r * (1 + c2Amplitude h 0) ^ 80 := by
    have h := ((Hr r hr).2 h hh).2 a 0 q q ha hq hq
    refine ((le_add_of_nonneg_right (abs_nonneg _)).trans h).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (hDpos r hr).le) (by positivity)
  let L (r : ℝ) := Real.log (∫ φ, Real.exp (rescaledField ε r f φ) ∂criticalLaw ε g)
  have hpair (r s : ℝ) (hr : A ≤ r) (hs : A ≤ s) : |L r - L s| ≤ C₀ a * (D r + D s) := by
    obtain ⟨k, hkm, hkl, hk⟩ := Hcouple g hg r hr
    obtain ⟨k', hkm', hkl', hk'⟩ := Hcouple g hg s hs
    have hAmp' := (hAmp 160 (by norm_num) 0).trans (ENNReal.ofReal_le_ofReal (le_max_left (Cobs 160) 0))
    have hkr (z : Site) := (hk 2 (by norm_num) z).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left (Cobs 2) 0) (Real.rpow_nonneg (hDpos r hr).le _)))
    have hks (z : Site) := (hk' 2 (by norm_num) z).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left (Cobs 2) 0) (Real.rpow_nonneg (hDpos s hs).le _)))
    exact compare_laplace_on_coupling hηm hη hkm hkm' hε hgb (h1r r hr) (h1r s hs) hw hf ha
      (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (by dsimp [W]; positivity)
      (hDpos r hr) (hDpos s hs) hAmp' hkr hks (hweight r hr) (hweight s hs)
      (hrbound r hr) (hrbound s hs) hkl hkl' (by simpa only [one_mul] using (hEB r hr 1).1)
      (by simpa only [one_mul] using (hEB s hs 1).1) (hE2 r hr).1 (hE2 s hs).1 (hE2 r hr).2 (hE2 s hs).2
  have hlimit := (Hl ε hε0 hel).2.1 g hg 1 (fun _ : Fin 1 => f) (fun _ => hcc)
  obtain ⟨hlimI, hlim⟩ := laplace_converges hcube hlimit
  have hlimge : 1 ≤ ∫ y, Real.exp y ∂scalingLaw₁ ε f :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim ((eventually_ge_atTop A).mono fun r hr => critical_exp_ge_one hε hgb (h1r r hr) hcube)
  have hlimL : Tendsto L atTop (𝓝 (Real.log (∫ y, Real.exp y ∂scalingLaw₁ ε f))) := hlim.log (one_pos.trans_le hlimge).ne'
  have hFin := limit_of_pair_bound hlimL (error_tendsto hRb hrate) hpair R hRbase
  refine ⟨by simpa only [one_mul] using (hEB R hRbase 1).1, hlimI, hFin.trans ?_⟩
  apply mul_le_mul_of_nonneg_left (error_mono hRb hRs hc₁ hrate.le hRg)
  dsimp [C₀, K]
  positivity

end Phi44Eps.Proofs
