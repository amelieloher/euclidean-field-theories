module

public import Phi44Eps.Proofs.S1112.CutoffData.Critical
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Phi44Eps.Proofs.S1112.CutoffData.Lattice
import Phi44Eps.Proofs.S7.Series.Shape

/-!
# Symmetries and bounds pass to the limit

Paper `paper/phi44eps.tex`, lines 4261–4277. The measures `P_R`, `μ_{n,R}` of the critical field converge to `P_*`, `μ_{n,*}` against continuous functions of polynomial growth. So the symmetries and the bounds of integrals
of nonnegative functions pass to the limit.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.CutoffData

section General

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {μ : ℕ → Measure E} {ν : Measure E}

/-- An invariance under a continuous map passes to the limit. -/
theorem map_eq_of_limit [IsFiniteMeasure ν] (h : ConvergesPolynomially μ ν) {T : E → E} (hT : Continuous T) (hμ : ∀ᶠ k in atTop, (μ k).map T = μ k) : ν.map T = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  have h1 := (h F F.continuous ⟨‖F‖, 0, fun z => by simpa using F.norm_coe_le_norm z⟩).2.2
  have h2 := (h (fun z => F (T z)) (F.continuous.comp hT) ⟨‖F‖, 0, fun z => by simpa using F.norm_coe_le_norm (T z)⟩).2.2
  have hi (ρ : Measure E) : ∫ z, F z ∂ρ.map T = ∫ z, F (T z) ∂ρ := integral_map hT.measurable.aemeasurable F.continuous.measurable.aestronglyMeasurable
  rw [hi]
  exact tendsto_nhds_unique h2 (h1.congr' (hμ.mono fun k hk => by simpa only [hk] using hi (μ k)))

omit [BorelSpace E] in
/-- A bound of the integral of a nonnegative function passes to the limit. -/
theorem lintegral_le_of_limit (h : ConvergesPolynomially μ ν) {F : E → ℝ} (hF : Continuous F) (h0 : ∀ z, 0 ≤ F z) (hg : ∃ (A : ℝ) (p : ℕ), ∀ z, |F z| ≤ A * (1 + ‖z‖) ^ p) {c : ℕ → ℝ}
    {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) (hb : ∀ᶠ k in atTop, 0 ≤ c k ∧ ∫⁻ z, ENNReal.ofReal (F z) ∂μ k ≤ ENNReal.ofReal (c k)) :
    ∫⁻ z, ENNReal.ofReal (F z) ∂ν ≤ ENNReal.ofReal c₀ := by
  obtain ⟨h1, h2, h3⟩ := h F hF hg
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall h0)]
  refine ENNReal.ofReal_le_ofReal (le_of_tendsto_of_tendsto h3 hc ?_)
  filter_upwards [h2, hb] with k hk hb
  rw [← ofReal_integral_eq_lintegral_ofReal hk (Eventually.of_forall h0)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff hb.1).1 hb.2

end General

variable {Cw ε lam : ℝ}

theorem pos_eventually : ∀ᶠ k : ℕ in atTop, (0 : ℝ) < k := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0

theorem CriticalLimits.coupling_pos (H : CriticalLimits Cw ε lam) {R : ℝ} (hR : 0 < R) : 0 < runningCoupling ε 1 lam R :=
  (shapeSeries ε 1 lam _ H.param hR (H.chi_lt_top _ hR)).coupling_pos

theorem CriticalLimits.mass_two (H : CriticalLimits Cw ε lam) {R : ℝ} (hR : 0 < R) : runningShape ε 1 lam R 2 Set.univ = ENNReal.ofReal (6 * runningCoupling ε 1 lam R) :=
  runningShape_two_mass H.param hR (H.chi_lt_top _ hR)

/-- The couplings `g_{N_k}` converge to `g_*`, as `6g_R` is the total mass of `μ_{2,R}`. -/
theorem CriticalLimits.coupling (H : CriticalLimits Cw ε lam) (hg : 0 < fixedCoupling ε) (hm : fixedShape ε 2 Set.univ = ENNReal.ofReal (6 * fixedCoupling ε)) :
    Tendsto (fun k : ℕ => runningCoupling ε 1 lam k) atTop (𝓝 (fixedCoupling ε)) := by
  have h := ((H.shape 2 (by norm_num)) (fun _ => 1) continuous_const ⟨1, 0, fun z => by simp⟩).2.2
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def, hm, ENNReal.toReal_ofReal (by positivity)] at h
  have h1 := h.const_mul (1 / 6)
  rw [show 1 / 6 * (6 * fixedCoupling ε) = fixedCoupling ε by ring] at h1
  refine h1.congr' (pos_eventually.mono fun k hk => ?_)
  have h2 := H.coupling_pos hk
  rw [integral_const, smul_eq_mul, mul_one, measureReal_def, runningShape_two_mass H.param hk (H.chi_lt_top _ hk), ENNReal.toReal_ofReal (by positivity)]
  ring

theorem CriticalLimits.profile_even (H : CriticalLimits Cw ε lam) : (fixedProfile ε).map (fun x => -x) = fixedProfile ε :=
  map_eq_of_limit H.profile continuous_neg (pos_eventually.mono fun _ hk => runningProfile_even H.param hk)

theorem CriticalLimits.shape_even (H : CriticalLimits Cw ε lam) {n : ℕ} (hn : 1 ≤ n) : (fixedShape ε n).map (fun x => -x) = fixedShape ε n :=
  map_eq_of_limit (H.shape n hn) continuous_neg (pos_eventually.mono fun _ hk => runningShape_even H.param hk n)

theorem CriticalLimits.shape_perm (H : CriticalLimits Cw ε lam) {n : ℕ} [NeZero (2 * n)] (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (2 * n))) :
    (fixedShape ε n).map (fun z => pinConfig fun i => z (σ i)) = fixedShape ε n :=
  map_eq_of_limit (H.shape n hn) (by unfold pinConfig; fun_prop) (pos_eventually.mono fun _ hk => runningShape_perm H.param hk n σ)

end Phi44Eps.Proofs.CutoffData
