module

public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.S1011.Covariance
public import Phi44.Statements.S9.CriticalPoint
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Statements.Foundations.P1b.Gradient
import Phi44.Proofs.S1314.Ratio.Cancellation
import Phi44.Proofs.S1314.Ratio.Momentum
import Phi44.Proofs.S1314.Ratio.Symbol
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# The finite-length stiffness

The momentum comparison and the uniform analytic bound prove (e.ratio2nu)
of Theorem 14.1, paper lines 5101–5121.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs.Ratio

private theorem real_part_cast {z : ℂ} (hz : z.im = 0) : (z.re : ℂ) = z := by
  apply Complex.ext <;> simp [hz]

private theorem ratio_error {v : ℂ} {ν νInf g e : ℝ} (hνInf : 0 < νInf)
    (hv : ‖v - (ν : ℂ)‖ ≤ (e / 2) * νInf * g)
    (hflow : |(νInf - ν) / νInf - g / (48 * Real.pi ^ 2)| ≤ (e / 2) * g) :
    ‖1 - v / (νInf : ℂ) - ((g / (48 * Real.pi ^ 2) : ℝ) : ℂ)‖ ≤ e * g := by
  have hn : (νInf : ℂ) ≠ 0 := by exact_mod_cast hνInf.ne'
  rw [show 1 - v / (νInf : ℂ) - ((g / (48 * Real.pi ^ 2) : ℝ) : ℂ) =
    -(v - ν) / (νInf : ℂ) + ((((νInf - ν) / νInf - g / (48 * Real.pi ^ 2)) : ℝ) : ℂ) by
      push_cast
      field_simp
      ring]
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_div, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hνInf]
  have hdiv : ‖v - (ν : ℂ)‖ / νInf ≤ e / 2 * g := (div_le_iff₀ hνInf).2 (by linarith only [hv])
  linarith only [hdiv, hflow]

private theorem upper_from_flow {g C : ℝ} (hg : 0 < g) (hC : 0 ≤ C) (m : ℕ) :
    C / (g⁻¹ + m) ≤ C * g := by
  calc
    _ ≤ C / g⁻¹ := div_le_div_of_nonneg_left hC (inv_pos.mpr hg) (le_add_of_nonneg_right (Nat.cast_nonneg _))
    _ = _ := by rw [div_inv_eq_mul]

/-- The uniform stiffness estimate in Theorem 14.1. -/
public theorem stiffness_bands (h1 : Analyticity.Stmt)
    (h2 : InfiniteVolume.partLimits.Stmt) (h3 : InfiniteVolume.partBounds.Stmt)
    (h4 : SmallMomenta.Stmt) (h5 : CriticalCovariance.Stmt) (h6 : CriticalPoint.Stmt)
    (h7 : CriticalFlow.Stmt) (h9 : FlowStiffnessEq.Stmt) (h10 : CriticalSymbolExpansion.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ T : TunedFlow D g,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ e > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ R ∈ Icc (D.ell m) (D.ell (m + 1)),
        ‖1 - dynStiffnessAt φ P R / (stiffness g : ℂ) -
          ((T.critG m / (48 * Real.pi ^ 2) : ℝ) : ℂ)‖ ≤ e * T.critG m := by
  obtain ⟨c, hc, hAnalytic⟩ := h1
  obtain ⟨g₀, hg₀, _, _, clo, hclo, hCritical⟩ := h6
  obtain ⟨g₁, hg₁, hExpansion⟩ := h10
  open MobilityAux in
  refine tunedEventually_mono ?_ (tunedEventually_and h2
    (tunedEventually_and h3 (tunedEventually_and h4 (tunedEventually_and h5
      (tunedEventually_and h7 (tunedEventually_and h9 tunedEventually_three_le_b))))))
  rintro D ⟨hLim, ⟨C₃, hC₃, hBound⟩, ⟨Cα, _, hSmall⟩, ⟨Ccv, hCcv, hCov⟩,
    ⟨cF, hcF, CF, hCF, hFlow⟩, hInf, hb₃⟩
  have hb : 2 ≤ D.b := by omega
  have hb₁ : (1 : ℝ) ≤ D.b := by exact_mod_cast (by omega : 1 ≤ D.b)
  have hβ : 0 ≤ betaStar D.b := by
    unfold betaStar
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hb₁)) (by positivity)
  have hSmall3 : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1 / C₃ := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / C₃ by positivity)] with _ h
    exact h.2
  have hSmallF : ∀ᶠ g : ℝ in 𝓝[>] 0, g < 1 / CF := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / CF by positivity)] with _ h
    exact h.2
  filter_upwards [hLim, hBound, hSmall, hCov, hFlow, hInf, hAnalytic,
    Ioo_mem_nhdsGT hg₀, Ioo_mem_nhdsGT hg₁, hSmall3, hSmallF] with
    g hLim hBound hSmall hCov hFlow hInf hAnalytic hg₀' hg₁' hg₃ hgF
  intro T Ω _ P _ ξ φ hφ ε hε
  obtain ⟨_, _, hSize, hStep, _, _, _, νInf, hνLim, hνDef, _⟩ := hFlow.2 T
  have hνInf : νInf = stiffness g := tendsto_nhds_unique hνLim (hInf.2.2 T)
  subst νInf
  have hstiff := hInf.2.1.1
  have hs₀ : 0 < stiffness g := hstiff
  obtain ⟨_, hpR, _, hcont, _, hInv, hZero⟩ := hLim T Ω P ξ φ hφ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, G, hG, hGlo⟩ := hCritical g hg₀'.1 hg₀'.2.le
  let a := T.critG
  let ν := T.critNu
  let ρ := CF / cF
  obtain ⟨ha, haComp⟩ := positive_compare hg₀'.1 hcF hCF.le
    (fun n => ⟨(hSize n).1, (hSize n).2.1⟩)
  have haLim := critical_coupling_tendsto_zero ha (fun n => (hSize n).2.1)
  have ha₁ (n : ℕ) : a n ≤ 1 := by
    have hu := upper_from_flow hg₀'.1 hCF.le n
    have hh := (lt_div_iff₀ hCF).mp hgF
    linarith only [(hSize n).2.1, hu, hh]
  have hνSize (n : ℕ) : 0 < ν n ∧ ν n ≤ 2 := by
    have h := abs_le.mp (hSize n).2.2
    dsimp only [ν]
    constructor <;> linarith only [h.1, h.2]
  let K := 2 * CF + 2 * betaStar D.b / (48 * Real.pi ^ 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hνStep (n : ℕ) : |ν (n + 1) - ν n| ≤ K * a n ^ 2 := by
    apply stiffness_step (hνSize n).1.le (hνSize n).2 (ha n).le (ha₁ n) hβ _ hCF.le (hStep n).2
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hb₁) (by linarith only [hcF])
  let E := (2 * Ccv / clo + (D.b : ℝ) * K) * ρ ^ 2 + Cα
  let Kt := 640 * (32 / c) ^ 6
  have hKt : 0 ≤ Kt := by dsimp [Kt]; positivity
  let B := (Kt + 640 + 17 * E) / 12
  let x (m : ℕ) := a m ^ (1 / 3 : ℝ)
  obtain ⟨hx, hxLim, hxLog⟩ := cube_root_scales (g := a) ha haLim
  have hlimBand : Tendsto (fun m => B * (x m * (1 + |Real.log (a m)|))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hxLog.const_mul B
  have hlimFlow : Tendsto (fun m => CF * a m) atTop (𝓝 0) := by
    simpa only [mul_zero] using haLim.const_mul CF
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    ((hxLim.eventually_lt_const (div_pos hc.1 (by norm_num : (0 : ℝ) < 128))).and
      ((hlimBand.eventually_lt_const (show 0 < ε / 2 * stiffness g by positivity)).and
        (hlimFlow.eventually_lt_const (show 0 < ε / 2 by positivity))))
  refine ⟨m₀, fun m hm R hR => ?_⟩
  obtain ⟨hxm, herr, hflowErr⟩ := hm₀ m hm
  change x m < c / 128 at hxm
  have hR₁ : 1 ≤ R := (one_le_pow₀ hb₁).trans hR.1
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  let t := x m / R
  have ht : 0 < t := div_pos (hx m).1 hR₀
  have ht_id : R * t = x m := by dsimp only [t]; field_simp
  have ht' : t ≤ 1 / 4 := by
    have h := le_mul_of_one_le_left ht.le hR₁
    rw [ht_id] at h
    linarith only [h, hxm, hc.2]
  have hBz0 : (0 : Fin 4 → ℝ) ∈ brillouinZone := by
    refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp [Real.pi_pos.le]
  have hω0 : latticeSymbol 0 = 0 := by simp [latticeSymbol]
  have hUpper := ((hBound T Ω P ξ φ hφ 0 hBz0).2.1 m R hR).2
    (by rw [hω0]; positivity)
  have hzn : R ^ 2 * (dynSymbol φ P R 0).re ≤ 2 := by
    rw [alphaSymbol, hZero, sub_zero] at hUpper
    have h := (lt_div_iff₀ hC₃).mp hg₃
    linarith only [hUpper, h]
  have heven (p : Fin 4 → ℝ) : dynSymbol φ P R (-p) = dynSymbol φ P R p := by
    simpa only [Equiv.Perm.one_apply, neg_one_mul, Pi.neg_def] using
      (hAnalytic Ω P ξ φ hφ R hR₀).2.2.2 1 (fun _ => -1) (fun _ => Or.inr rfl) p
  have hTaylor := symbol_two_momenta hc.1 hR₁ (hAnalytic Ω P ξ φ hφ R hR₀).2.1 heven
    (hpR 0 R hR₀).2.2.2.1 (hpR 0 R hR₀).2.2.2.2.1 hzn
    (hExpansion g hg₁' Ω P ξ φ hφ R hR₀).2 (t := t) (by rw [abs_of_pos ht, ht_id]; exact hxm.le)
  rw [abs_of_pos ht] at hTaylor
  have hMom := real_momentum_estimate hb (m := m) hR
    ((Complex.continuous_re).comp (hcont R hR₀).1) hZero hK hCcv.le hclo ha hνSize
    (haComp m) hνStep (hInv G hG) (hGlo.mono fun _ h => h.1) ((hCov.2 T).1 G hG)
    (fun p hp => hSmall T Ω P ξ φ hφ m R hR p hp)
  have hAxis (u : ℝ) (hu : 0 < u) (hu' : R * u < 1) :
      ‖(R : ℂ) ^ 2 * (dynSymbol φ P R (axis u) - dynSymbol φ P R 0 -
        ((ν m * latticeSymbol (axis u) : ℝ) : ℂ))‖ ≤ E * a m ^ 2 * (1 + |Real.log (a m)|) := by
    have he := hMom (axis u) (by rwa [euclidNorm_axis, abs_of_pos hu])
      (by rwa [euclidNorm_axis, abs_of_pos hu])
    rw [← real_part_cast (hpR (axis u) R hR₀).2.2.2.1,
      ← real_part_cast (hpR 0 R hR₀).2.2.2.1, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₀,
      Complex.norm_real, Real.norm_eq_abs]
    exact he
  have hclose := stiffness_from_two_momenta (A := fun u => dynSymbol φ P R (axis u))
    (ν := ν m) (g := a m) hR₁ ht ht' (ht_id ▸ (hx m).2)
    (abs_le.mpr ⟨by linarith only [(hνSize m).1], (hνSize m).2⟩) hKt hTaylor
    (fun u hu => by
      rcases (show u = t ∨ u = 2 * t by simpa only [mem_insert_iff, mem_singleton_iff] using hu) with rfl | rfl
      · exact hAxis t ht (by rw [ht_id]; linarith only [hxm, hc.2])
      · exact hAxis (2 * t) (by positivity) (by
          rw [mul_left_comm, ht_id]
          linarith only [hxm, hc.2]))
  apply ratio_error hs₀
  · rw [ht_id] at hclose
    exact hclose.trans (mul_le_mul_of_nonneg_right herr.le (ha m).le)
  · exact (hνDef m).trans (by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hflowErr.le (ha m).le)

end Phi44.Proofs.Ratio
