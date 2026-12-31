module

public import Phi44Eps.Defs.S1112.ContinuumKernels
public import Phi44Eps.Defs.P1a.Scaling
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S1112.Shifted.Density

/-!
# The free quantities as `ε ↓ 0`

Paper `paper/phi44eps.tex`, lines 4520–4545. At a fixed cutoff and a fixed frequency, `α`, `d_r`, `Q̂_r`, `𝒢̂_r` and the kernel `𝒢` depend continuously on `ε` at `ε = 0`.
-/

public section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.SmallEps

theorem tendsto_id : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id

theorem tendsto_of_continuousAt {f : ℝ → ℝ} (h : ContinuousAt f 0) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := h.tendsto.mono_left nhdsWithin_le_nhds

theorem eventually_range {a : ℝ} (ha : 0 < a) : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < a := Ioo_mem_nhdsGT ha

theorem alphaExp_eq (ε : ℝ) : alphaExp ε = (3 + ε) / 2 := rfl

theorem alphaExp_zero : alphaExp 0 = 3 / 2 := by rw [alphaExp_eq]; norm_num

theorem continuous_alphaExp : Continuous alphaExp := by unfold alphaExp; fun_prop

/-- A power with an exponent between `a` and `c` is at most the sum of the two powers. -/
theorem rpow_le_add {t a b c : ℝ} (ht : 0 < t) (hab : a ≤ b) (hbc : b ≤ c) : t ^ b ≤ t ^ a + t ^ c := by
  rcases le_total t 1 with h | h
  · exact (Real.rpow_le_rpow_of_exponent_ge ht h hab).trans (le_add_of_nonneg_right (by positivity))
  · exact (Real.rpow_le_rpow_of_exponent_le h hbc).trans (le_add_of_nonneg_left (by positivity))

private theorem differentiableAt_gamma {s : ℝ} (hs : 0 < s) : DifferentiableAt ℝ Real.Gamma s :=
  Real.differentiableAt_Gamma fun m => by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith

theorem continuousAt_gamma : ContinuousAt (fun ε => Real.Gamma (1 - alphaExp ε / 2)) 0 := by
  have h1 : ContinuousAt Real.Gamma (1 - alphaExp 0 / 2) := (differentiableAt_gamma (by rw [alphaExp_zero]; norm_num)).continuousAt
  exact h1.comp (f := fun ε => 1 - alphaExp ε / 2) (by unfold alphaExp; fun_prop)

theorem gamma_zero_pos : 0 < Real.Gamma (1 - alphaExp 0 / 2) := FreeField.gamma_pos zero_lt_one

theorem continuousAt_cutMass {r : ℝ} (hr : 0 < r) : ContinuousAt (fun ε => cutMass ε r) 0 := by
  unfold cutMass
  exact ((Real.continuousAt_const_rpow hr.ne').comp (f := fun ε => -alphaExp ε) (by unfold alphaExp; fun_prop)).div continuousAt_gamma gamma_zero_pos.ne'

theorem tendsto_cutMass {r : ℝ} (hr : 0 < r) : Tendsto (fun ε => cutMass ε r) (𝓝[>] 0) (𝓝 (cutMass 0 r)) := tendsto_of_continuousAt (continuousAt_cutMass hr)

theorem tendsto_cutDensityFourier {r : ℝ} (hr : 0 < r) (q : Space) : Tendsto (fun ε => cutDensityFourier ε r q) (𝓝[>] 0) (𝓝 (cutDensityFourier 0 r q)) := by
  unfold cutDensityFourier
  exact ((tendsto_of_continuousAt continuous_alphaExp.continuousAt).mul (tendsto_cutMass hr)).mul_const _

private theorem tendsto_multiplier {r : ℝ} (hr : 0 < r) {σ : ℝ} (hσ : 0 ≤ σ) : Tendsto (fun ε => cutMultiplier ε r σ) (𝓝[>] 0) (𝓝 (cutMultiplier 0 r σ)) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hc : ContinuousAt subordConst 0 := by
    unfold subordConst
    exact ContinuousAt.div (by unfold alphaExp; fun_prop) continuousAt_gamma gamma_zero_pos.ne'
  refine (tendsto_of_continuousAt hc).mul ?_
  have hi (a : ℝ) (ha : a < -1) : IntegrableOn (fun t : ℝ => t ^ a) (Ioi (r ^ 2)) := integrableOn_Ioi_rpow_of_lt ha hr2
  refine tendsto_integral_filter_of_dominated_convergence (fun t => t ^ (-2 : ℝ) + t ^ (-7 / 4 : ℝ)) (.of_forall fun ε => Measurable.aestronglyMeasurable (by fun_prop)) ?_
    ((hi _ (by norm_num)).add (hi _ (by norm_num))) ?_
  · filter_upwards [eventually_range (show (0 : ℝ) < 1 by norm_num)] with ε hε
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
    have ht0 : 0 < t := hr2.trans ht
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 ?_)).trans (rpow_le_add ht0 ?_ ?_)
    · nlinarith [mul_nonneg ht0.le hσ]
    · rw [alphaExp_eq]; linarith [hε.2]
    · rw [alphaExp_eq]; linarith [hε.1]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
    have ht0 : 0 < t := hr2.trans ht
    exact (tendsto_of_continuousAt ((Real.continuousAt_const_rpow ht0.ne').comp (f := fun ε => -1 - alphaExp ε / 2) (by unfold alphaExp; fun_prop))).const_mul _

theorem tendsto_freeCutFourier {r : ℝ} (hr : 0 < r) (q : Space) : Tendsto (fun ε => freeCutFourier ε r q) (𝓝[>] 0) (𝓝 (freeCutFourier 0 r q)) := by
  have h0 := FreeField.freeCutFourier_pos le_rfl zero_lt_one hr q
  have h1 : Tendsto (fun ε => ‖q‖ ^ alphaExp ε) (𝓝[>] 0) (𝓝 (‖q‖ ^ alphaExp 0)) := by
    rcases eq_or_ne ‖q‖ 0 with h | h
    · rw [h, Real.zero_rpow (by rw [alphaExp_zero]; norm_num)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_range one_pos] with ε hε
      rw [Real.zero_rpow (by rw [alphaExp_eq]; linarith [hε.1])]
    · exact tendsto_of_continuousAt ((Real.continuousAt_const_rpow h).comp continuous_alphaExp.continuousAt)
  exact (h1.add (tendsto_multiplier hr (sq_nonneg _))).inv₀ (inv_pos.1 h0).ne'

theorem tendsto_rieszKernel {x : Space} (hx : x ≠ 0) : Tendsto (fun ε => rieszKernel ε x) (𝓝[>] 0) (𝓝 (rieszKernel 0 x)) := by
  have hp := Real.pi_pos
  have g1 : ContinuousAt (fun ε => Real.Gamma ((3 - alphaExp ε) / 2)) 0 :=
    (differentiableAt_gamma (s := (3 - alphaExp 0) / 2) (by rw [alphaExp_zero]; norm_num)).continuousAt.comp (f := fun ε => (3 - alphaExp ε) / 2) (by unfold alphaExp; fun_prop)
  have g2 : ContinuousAt (fun ε => Real.Gamma (alphaExp ε / 2)) 0 :=
    (differentiableAt_gamma (s := alphaExp 0 / 2) (by rw [alphaExp_zero]; norm_num)).continuousAt.comp (f := fun ε => alphaExp ε / 2) (by unfold alphaExp; fun_prop)
  have g3 : 0 < Real.Gamma (alphaExp 0 / 2) := Real.Gamma_pos_of_pos (by rw [alphaExp_zero]; norm_num)
  have g4 : ContinuousAt (fun ε => (2 : ℝ) ^ alphaExp ε) 0 := (Real.continuousAt_const_rpow two_ne_zero).comp continuous_alphaExp.continuousAt
  refine tendsto_of_continuousAt (f := fun ε => rieszKernel ε x) ?_
  unfold rieszKernel
  refine (g1.div ((g4.mul continuousAt_const).mul g2) (mul_pos (mul_pos (by positivity) (by positivity)) g3).ne').mul ?_
  exact (Real.continuousAt_const_rpow (norm_ne_zero_iff.2 hx)).comp (f := fun ε => alphaExp ε - 3) (by unfold alphaExp; fun_prop)

/-- For small `ε` the kernels `𝒢` have a common bound. -/
theorem rieszKernel_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 5) {x : Space} (hx : x ≠ 0) :
    |rieszKernel ε x| ≤ Real.Gamma (1 / 2) * (‖x‖ ^ (-3 / 2 : ℝ) + ‖x‖ ^ (-1 : ℝ)) := by
  obtain ⟨b1, b2⟩ := Shifted.rieszKernel_bounds h0 h1 x
  rw [abs_of_nonneg b1]
  refine b2.trans (mul_le_mul_of_nonneg_left (rpow_le_add (norm_pos_iff.2 hx) ?_ ?_) (Real.Gamma_pos_of_pos (by norm_num)).le) <;> rw [alphaExp_eq] <;> linarith

end Phi44Eps.Proofs.SmallEps
