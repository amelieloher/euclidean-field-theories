module

public import KPZ.Proofs.Sec08.RemovalRatio.Interaction
public import KPZ.Proofs.Sec08.RemovalRatio.MidpointLaw
import KPZ.Proofs.Sec08.RemovalRatio.MidpointPair
import KPZ.Proofs.Sec08.RemovalRatio.Midpoint
import KPZ.Proofs.Sec08.RemovalRatio.Segment
import KPZ.Proofs.Sec08.RemovalRatio.Kernels
import KPZ.Proofs.Foundations.FeynmanKac.Shift
import KPZ.Proofs.Sec08.Resolvent.HeatKernel
import KPZ.Proofs.Sec08.MomentKernels.Potential

/-!
# Theorem 3.1 of the SHF paper, Case 1: the two bridges as two kernels

Case 1 of the proof of Theorem 3.1 (`paper-shf/sections/03-junction.tex`, Section 3.3): two
independent bridges on `[s, s + 2h]` from `x, x'` to `y, y'`; given their midpoints, the
difference `X - X'` consists of two bridges of the motion with generator `Δ`, and the mean of
`exp(∫ w(X - X'))` is
`8πh ∫ k(u) k'(u) du`, with `k = k^α_h(z, ·)`, `k' = k^{α'}_h(z', ·)` the kernels of the plane
(not summed over the periods), `z = x - x'`, `z' = y - y'`, `ū = (z + z')/2`,
`α = (ū - z)/h`, `α' = (ū - z')/h`. This is the identity behind
"the mean of the integrand of (e.second) over the two bridges and over `u` is
`8πa ∫ k k' du`" (with the paper's `a = h`), and uses `p_h(u - ū) = 8πh k⁰(u)²`.

The computation follows `ratio_middle_pair_test` (Lemma 8.5 of the original paper, Step 4), where only an
upper bound with `12πh` was needed.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.SHF

open Removal

private theorem measurable_sub_path' : Measurable (fun p : Path × Path => p.1 - p.2) :=
  ContinuousMap.measurable_iff_eval.2 fun u =>
    ((ContinuousMap.measurable_eval u).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval u).comp measurable_snd)

private theorem interaction_clamp' (w : Plane → ℝ) {a b : ℝ}
    (hab : a ≤ b) (X Y : Path) :
    interaction w a b (Path.clamp a b X - Path.clamp a b Y) = interaction w a b (X - Y) := by
  unfold interaction
  congr 2
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  exact congrArg w (congrArg₂ (· - ·)
    (Foundations.FeynmanKac.clamp_apply_of_mem X ht.1 ht.2)
    (Foundations.FeynmanKac.clamp_apply_of_mem Y ht.1 ht.2))

/-- `p_h(z) = 8πh p_{2h}(z)²`. -/
public theorem heatKernel_half_eq {h : ℝ} (hh : 0 < h) (z : Plane) :
    heatKernel h z = 8 * Real.pi * h * heatKernel (2 * h) z ^ 2 := by
  unfold heatKernel
  rw [mul_pow, ← Real.exp_nat_mul]
  have hπ := Real.pi_pos
  have e : ((2 : ℕ) : ℝ) * (-‖z‖ ^ 2 / (2 * (2 * h))) = -‖z‖ ^ 2 / (2 * h) := by
    field_simp; ring
  rw [e]
  field_simp
  ring

/-- **The pair of bridges as two kernels** (Case 1 of the proof of Theorem 3.1). -/
public theorem junction_pair_exact (η : Mollifier) {d v : ℝ} {l : ℝ≥0∞} (hd : 0 < d)
    (hl0 : 0 < l) {s h : ℝ} (hh : 0 < h) (x x' y y' : Plane) :
    let ū := (1 / 2 : ℝ) • (x + y) - (1 / 2 : ℝ) • (x' + y')
    (∫⁻ p : Path × Path,
        interaction (periodize l (pairPotential η d v)) s (s + h) (p.1 - p.2) *
        interaction (periodize l (pairPotential η d v)) (s + h) (s + 2 * h) (p.1 - p.2)
        ∂((bridge s (s + 2 * h) x y).prod (bridge s (s + 2 * h) x' y'))) =
      ENNReal.ofReal (8 * Real.pi * h) * ∫⁻ u,
        relativeKernel η d v l (h⁻¹ • (ū - (x - x'))) h (x - x') u *
        relativeKernel η d v l (h⁻¹ • (ū - (y - y'))) h (y - y') u := by
  intro ū
  let w := periodize l (pairPotential η d v)
  have hwM : Measurable w := (moments_continuous_periodized_pairPotential η hd hl0).measurable
  let T (a b : ℝ) (p : Path × Path) := interaction w a b (p.1 - p.2)
  have hT (a b : ℝ) : Measurable (T a b) :=
    (measurable_interaction hwM a b).comp measurable_sub_path'
  have hleft (p : Path × Path) :
      T s (s + h) (Path.clamp s (s + h) p.1, Path.clamp s (s + h) p.2) = T s (s + h) p :=
    interaction_clamp' w (by linarith) p.1 p.2
  have hright (p : Path × Path) :
      T (s + h) (s + 2 * h) (Path.clamp (s + h) (s + 2 * h) p.1,
        Path.clamp (s + h) (s + 2 * h) p.2) = T (s + h) (s + 2 * h) p :=
    interaction_clamp' w (by linarith) p.1 p.2
  have he := ratio_midpoint_pair (s := s) hh none x x' y y' (hT s (s + h))
    (hT (s + h) (s + 2 * h))
  simp only [midpointInsertion, midpointNormalizer, one_mul, hleft, hright] at he
  change (∫⁻ p, T s (s + h) p * T (s + h) (s + 2 * h) p ∂_) = _
  rw [he]
  let z := x - x'
  let z' := y - y'
  let α := h⁻¹ • (ū - z)
  let α' := h⁻¹ • (ū - z')
  let p (u : Plane) := ENNReal.ofReal (heatKernel (2 * h) (u - ū))
  let k := relativeKernel η d v l α h z
  let k' := relativeKernel η d v l α' h z'
  let f (u : Plane) := (k u * k' u) / (p u ^ 2)
  have hp (u : Plane) : p u ≠ 0 ∧ p u ≠ ⊤ := by
    refine ⟨ENNReal.ofReal_ne_zero_iff.mpr ?_, ENNReal.ofReal_ne_top⟩
    unfold heatKernel
    positivity
  have hk (α z : Plane) : Measurable (relativeKernel η d v l α h z) := by
    let e (u : Plane) : Plane × Plane × Plane := (α, z, u)
    have he : Measurable e := measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hh := (ratio_measurable_relativeKernel (r := h) (v := v) η hd hl0).comp he
    simpa only [e, Function.comp_def] using hh
  have hpM : Measurable p := ENNReal.measurable_ofReal.comp
    (resolvent_measurable_heatKernel.comp (measurable_const.prodMk (measurable_id.sub_const _)))
  have hf : Measurable f := ((hk α z).mul (hk α' z')).div (hpM.pow_const 2)
  have hshift (X X' Y Y' : Plane) :
      (∫⁻ p, T s (s + h) p ∂((bridge s (s + h) X Y).prod (bridge s (s + h) X' Y'))) =
        ∫⁻ p : Path × Path, interaction w 0 h (p.1 - p.2)
          ∂((bridge 0 h X Y).prod (bridge 0 h X' Y')) := by
    have H := ratio_interaction_translate hwM s (s + h) h X X' Y Y'
      (F := 1) measurable_const
    have hs : s + h - s = h := by ring
    simpa only [Pi.one_apply, mul_one, hs, T] using H
  have hrev (X X' Y Y' : Plane) :
      (∫⁻ p, T (s + h) (s + 2 * h) p ∂((bridge (s + h) (s + 2 * h) X Y).prod
        (bridge (s + h) (s + 2 * h) X' Y'))) =
        ∫⁻ p : Path × Path, interaction w 0 h (p.1 - p.2)
          ∂((bridge 0 h Y X).prod (bridge 0 h Y' X')) := by
    have H := ratio_interaction_reverse hwM (by linarith : s + h < s + 2 * h) h X X' Y Y'
      (F := 1) measurable_const
    have hs : s + 2 * h - (s + h) = h := by ring
    have hs' : s + 2 * h - h = s + h := by ring
    simpa only [Pi.one_apply, mul_one, hs, hs', T] using H
  simp_rw [hshift, hrev]
  have hfactor (u u' : Plane) :
      (∫⁻ p : Path × Path, interaction w 0 h (p.1 - p.2)
        ∂((bridge 0 h x u).prod (bridge 0 h x' u'))) *
      (∫⁻ p : Path × Path, interaction w 0 h (p.1 - p.2)
        ∂((bridge 0 h y u).prod (bridge 0 h y' u'))) = f (u - u') := by
    have ha (z : Plane) : (u - u') - z - h • (h⁻¹ • (ū - z)) = u - u' - ū := by
      rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
      abel
    have h₁ := ratio_relative_full η d v l hwM hh x x' u u' α
    have h₂ := ratio_relative_full η d v l hwM hh y y' u u' α'
    change ENNReal.ofReal (heatKernel (2 * h) (u - u' - z - h • α)) * _ = k (u - u') at h₁
    change ENNReal.ofReal (heatKernel (2 * h) (u - u' - z' - h • α')) * _ = k' (u - u') at h₂
    dsimp only [α, α'] at h₁ h₂
    rw [ha] at h₁ h₂
    change p (u - u') * _ = _ at h₁ h₂
    unfold f
    rw [← h₁, ← h₂, mul_mul_mul_comm, ← pow_two, mul_comm (p _ ^ 2),
      ENNReal.mul_div_cancel_right (pow_ne_zero _ (hp _).1) (ENNReal.pow_ne_top (hp _).2)]
  simp_rw [hfactor]
  let b := midpointVariance h none
  have hb : 0 < b := midpointVariance_pos hh none
  have hb2 : 2 * b = h := by
    simp only [b, midpointVariance, Option.isSome_none, Bool.false_eq_true, ite_false]; ring
  have hdens (a : Plane) : Measurable (fun u => ENNReal.ofReal (heatKernel b (u - a))) :=
    ENNReal.measurable_ofReal.comp (resolvent_measurable_heatKernel.comp
      (measurable_const.prodMk (measurable_id.sub_const _)))
  let _ := midpointMeasure_probability hh none x' y'
  have hM : Measurable (fun u => ∫⁻ u', f (u - u') ∂midpointMeasure h none x' y') :=
    (hf.comp (measurable_fst.sub measurable_snd)).lintegral_prod_right'
  rw [midpointMeasure, lintegral_withDensity_eq_lintegral_mul _ (hdens _) hM]
  have hinner (u : Plane) : (∫⁻ u', f (u - u') ∂midpointMeasure h none x' y') =
      ∫⁻ u', ENNReal.ofReal (heatKernel b (u' - midpointMean h none x' y')) * f (u - u') :=
    lintegral_withDensity_eq_lintegral_mul _ (hdens _)
      (hf.comp (measurable_const.sub measurable_id))
  simp_rw [hinner]
  have hfun (u : Plane) : Measurable (fun u' =>
      ENNReal.ofReal (heatKernel b (u' - midpointMean h none x' y')) * f (u - u')) :=
    (hdens _).mul (hf.comp (measurable_const.sub measurable_id))
  have hmove (u : Plane) : ENNReal.ofReal (heatKernel b (u - midpointMean h none x y)) *
      (∫⁻ u', ENNReal.ofReal (heatKernel b (u' - midpointMean h none x' y')) * f (u - u')) =
      ∫⁻ u', ENNReal.ofReal (heatKernel b (u - midpointMean h none x y)) *
        ENNReal.ofReal (heatKernel b (u' - midpointMean h none x' y')) * f (u - u') := by
    rw [← lintegral_const_mul _ (hfun u)]
    exact lintegral_congr fun _ => (mul_assoc _ _ _).symm
  simp_rw [Pi.mul_apply, hmove]
  rw [ratio_midpoint_difference hb _ _ hf, hb2]
  have hmean : midpointMean h none x y - midpointMean h none x' y' = ū := rfl
  rw [hmean, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  change ENNReal.ofReal (heatKernel h (u - ū)) * ((k u * k' u) / p u ^ 2) =
    ENNReal.ofReal (8 * Real.pi * h) * (k u * k' u)
  have hpk :
      ENNReal.ofReal (heatKernel h (u - ū)) = ENNReal.ofReal (8 * Real.pi * h) * p u ^ 2 := by
    rw [heatKernel_half_eq hh, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (resolvent_heatKernel_nonneg (by positivity) _)]
  rw [hpk, mul_assoc, ENNReal.mul_div_cancel (pow_ne_zero _ (hp u).1) (ENNReal.pow_ne_top (hp u).2)]

end KPZ.SHF
