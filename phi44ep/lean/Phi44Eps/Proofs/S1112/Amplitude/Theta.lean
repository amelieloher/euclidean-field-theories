module

public import Phi44Eps.Proofs.S1112.Amplitude.Bubble
public import Phi44Eps.Proofs.S1112.Amplitude.Transforms
import Phi44Eps.Proofs.S1112.Amplitude.Continuity
import Phi44Eps.Proofs.S1112.Amplitude.Decay
import Phi44Eps.Proofs.S1112.Amplitude.Fixed
import Phi44Eps.Proofs.S1112.Amplitude.Limits
import Phi44Eps.Proofs.S1112.Amplitude.Response
import Phi44Eps.Proofs.S1112.CovarianceFlow.Equation
import Phi44Eps.Proofs.S1112.Free.Symbol

/-!
# The leading term of `θ_r`

Paper `paper/phi44eps.tex`, lines 4566–4575: the transform of `θ_r` in terms of the trace of `ℛ̂_r`; the number `w_r` is found from the zero total mass of `θ_r`. The leading term is `-36 𝒢̂_r(q)² ∫ 𝒢_r² J_r (cos(q·x) - 1) dx`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.SmallEps

open CovFlow

variable {C ε r : ℝ}

/-- The transform of `tr_r ℛ_r`, as a trace of the transform of `ℛ_r`. -/
@[expose] noncomputable def defectTrace (ε r : ℝ) (q : Space) : ℝ := (2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier ε r k * signedConfigFourier (vertexDefect ε r) (closeLine ![q, -q] k)

private theorem closed_line (q k : Space) : ∑ i, closeLine ![q, -q] k i = 0 := by simp [sum_closeLine]

private theorem defectTrace_eq (H : Small C ε) (hr : 0 < r) : ∃ c : ℝ, ∀ q, defectTrace ε r q = trace₂ ε r q - c * measureFourier (fixedCutCov ε r) q ^ 2 := by
  have hP := H.flow.finP r hr
  have hV := H.finV 2 (by norm_num) r
  have hQ := integrable_cutDensityFourier ε hr
  refine ⟨6 * fixedCoupling ε * r ^ (-ε) * ((2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier ε r k * measureFourier (fixedCutCov ε r) k ^ 2), fun q => ?_⟩
  have e (k : Space) : cutDensityFourier ε r k * signedConfigFourier (vertexDefect ε r) (closeLine ![q, -q] k) = cutDensityFourier ε r k * configFourier (fixedCutShape ε 2 r) (closeLine ![q, -q] k) -
      6 * fixedCoupling ε * r ^ (-ε) * measureFourier (fixedCutCov ε r) q ^ 2 * (cutDensityFourier ε r k * measureFourier (fixedCutCov ε r) k ^ 2) := by
    rw [H.R_eq hr _ (closed_line q k), Fin.prod_univ_four]
    have e0 : closeLine ![q, -q] k 0 = q := rfl
    have e1 : closeLine ![q, -q] k 1 = -q := rfl
    have e2 : closeLine ![q, -q] k 2 = k := rfl
    have e3 : closeLine ![q, -q] k 3 = -k := rfl
    rw [e0, e1, e2, e3, measureFourier_neg, measureFourier_neg]
    ring
  have i1 : Integrable fun k : Space => cutDensityFourier ε r k * configFourier (fixedCutShape ε 2 r) (closeLine ![q, -q] k) :=
    hQ.mul_bdd ((continuous_configFourier _).comp (continuous_closeLine _)).aestronglyMeasurable (.of_forall fun k => abs_configFourier_le _ _)
  have i2 : Integrable fun k : Space => cutDensityFourier ε r k * measureFourier (fixedCutCov ε r) k ^ 2 := by
    refine hQ.mul_bdd (c := ((fixedCutCov ε r).real univ) ^ 2) ((continuous_measureFourier _).pow 2).aestronglyMeasurable (.of_forall fun k => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_measureFourier_le _ _) 2
  rw [defectTrace]
  simp only [e]
  rw [integral_sub i1 (i2.const_mul _), integral_const_mul, trace₂, measureFourier_pairTrace (H.flow.density_nonneg hr) hr]
  ring

/-- The transform of `θ_r`, with the constant `w_r` eliminated. -/
theorem Small.theta_eq (H : Small C ε) (hr : 0 < r) (q : Space) :
    signedFourier (covForcing ε r) q = (1 + massShift ε r * signedFourier (shiftedCov ε r) q) ^ 2 * defectTrace ε r q -
      (1 + massShift ε r * signedFourier (shiftedCov ε r) 0) ^ 2 * defectTrace ε r 0 * (signedFourier (shiftedCov ε r) q / signedFourier (shiftedCov ε r) 0) ^ 2 := by
  obtain ⟨c, hc⟩ := defectTrace_eq H hr
  have hS := H.flow.sineFree_shiftedCov hr
  have hA := H.flow.sineFree_shiftFactor hr
  obtain ⟨t1, -, t3⟩ := H.flow.trace hr
  have key (q : Space) : signedFourier (covForcing ε r) q = (1 + massShift ε r * signedFourier (shiftedCov ε r) q) ^ 2 * defectTrace ε r q +
      (c - traceFactor ε r - massFactor ε r) * signedFourier (shiftedCov ε r) q ^ 2 := by
    have hF : signedFourier (shiftFactor ε r) q = 1 + massShift ε r * signedFourier (shiftedCov ε r) q := by rw [shiftFactor, fourier_add, fourier_dirac, fourier_smul]
    obtain ⟨p1, p2⟩ := H.flow.fourierS r hr q
    have h1 : (1 + massShift ε r * signedFourier (shiftedCov ε r) q) * measureFourier (fixedCutCov ε r) q = signedFourier (shiftedCov ε r) q := by
      have := p1.ne'
      rw [p2]
      field_simp
      ring
    rw [covForcing, fourier_sub, fourier_smul, vertexTrace_eq, fourier_conv _ t1, fourier_conv _ hA, fourier_conv _ hS, hF, t3, hc]
    change (_ * _) * (trace₂ ε r q - _) - _ = _
    linear_combination (c - traceFactor ε r) * ((1 + massShift ε r * signedFourier (shiftedCov ε r) q) * measureFourier (fixedCutCov ε r) q + signedFourier (shiftedCov ε r) q) * h1
  have h0 : signedFourier (covForcing ε r) 0 = 0 := by simpa using H.forcing r hr 0
  have hS0 : signedFourier (shiftedCov ε r) 0 ≠ 0 := by
    rw [fourier_zero, H.flow.massS r hr]
    exact inv_ne_zero (H.d_pos hr).ne'
  have h2 := key 0
  rw [h0] at h2
  rw [key q]
  field_simp
  linear_combination -signedFourier (shiftedCov ε r) q ^ 2 * h2

private theorem tendsto_factor (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hr : 0 < r) (q : Space) : Tendsto (fun ε => 1 + massShift ε r * signedFourier (shiftedCov ε r) q) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun ε => massShift ε r) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hS.mono fun ε H => H.shift r hr) (by simpa using (tendsto_id.const_mul C).mul (tendsto_cutMass hr))
  simpa using (h.mul (tendsto_shifted hS hr q)).const_add 1

/-- The limit of the trace of `ℛ̂_r`. -/
private theorem tendsto_defectTrace (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hr : 0 < r) (q : Space) :
    Integrable (fun k : Space => cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * (bubbleWave r (q + k) + bubbleWave r (q - k))) ∧
      Tendsto (fun ε => defectTrace ε r q / fixedCoupling ε ^ 2) (𝓝[>] 0)
        (𝓝 (-18 * freeCutFourier 0 r q ^ 2 * ((2 * Real.pi)⁻¹ ^ 3 * ∫ k : Space, cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * (bubbleWave r (q + k) + bubbleWave r (q - k))))) := by
  have ht : Tendsto (fun ε => r ^ (4 * alphaExp ε - ε)) (𝓝[>] 0) (𝓝 (r ^ (4 * alphaExp 0 - 0))) := tendsto_rpow hr (a := fun ε => 4 * alphaExp ε - ε) (by have := continuous_alphaExp; fun_prop)
  obtain ⟨h1, h2⟩ := tendsto_trace hr (f := fun ε k => signedConfigFourier (vertexDefect ε r) (closeLine ![q, -q] k) / fixedCoupling ε ^ 2) (B := (r ^ (4 * alphaExp 0 - 0) + 1) * C)
    (fun k => tendsto_R hS hr (closed_line q k)) (.of_forall fun ε => (((continuous_signedConfigFourier _).comp (continuous_closeLine _)).div_const _).aestronglyMeasurable) (by
      filter_upwards [hS, ht.eventually_le_const (lt_add_one _)] with ε H h3 k
      have hg := H.coupling_pos
      have hC : 0 < C := one_pos.trans_le H.one_le
      rw [abs_div, abs_of_pos (pow_pos hg 2), div_le_iff₀ (pow_pos hg 2), mul_assoc]
      refine (H.abs_R_le hr (closed_line q k)).trans (mul_le_mul h3 ?_ (by positivity) (by positivity))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ H.pos.le H.coupling_bounds.1 2) hC.le)
  have e (k : Space) : cutDensityFourier 0 r k * (-18 * legs r (closeLine ![q, -q] k) *
      (bubbleWave r (closeLine ![q, -q] k 0 + closeLine ![q, -q] k 1) + bubbleWave r (closeLine ![q, -q] k 0 + closeLine ![q, -q] k 2) + bubbleWave r (closeLine ![q, -q] k 0 + closeLine ![q, -q] k 3))) =
      -18 * freeCutFourier 0 r q ^ 2 * (cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * (bubbleWave r (q + k) + bubbleWave r (q - k))) := by
    have e0 : closeLine ![q, -q] k 0 = q := rfl
    have e1 : closeLine ![q, -q] k 1 = -q := rfl
    have e2 : closeLine ![q, -q] k 2 = k := rfl
    have e3 : closeLine ![q, -q] k 3 = -k := rfl
    rw [legs, e0, e1, e2, e3, freeCutFourier_neg, freeCutFourier_neg, add_neg_cancel, bubbleWave_zero, ← sub_eq_add_neg]
    ring
  simp only [e] at h1 h2
  have hF := FreeField.freeCutFourier_pos le_rfl zero_lt_one hr q
  constructor
  · refine (h1.const_mul (-18 * freeCutFourier 0 r q ^ 2)⁻¹).congr (.of_forall fun k => ?_)
    field_simp
  · rw [integral_const_mul] at h2
    refine limit_eq (h2.congr fun ε => ?_) (by ring)
    simp only [defectTrace, ← mul_div_assoc, integral_div]

private theorem bubbleWave_neg (r : ℝ) (p : Space) : bubbleWave r (-p) = bubbleWave r p := by simp only [bubbleWave, inner_neg_left, Real.cos_neg]

/-- **The leading term of `θ̂_r`.** -/
theorem tendsto_theta (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε) (hr : 0 < r) (q : Space) :
    Tendsto (fun ε => signedFourier (covForcing ε r) q / fixedCoupling ε ^ 2) (𝓝[>] 0) (𝓝 (-36 * freeCutFourier 0 r q ^ 2 * sunsetRate r q)) := by
  obtain ⟨i1, h1⟩ := tendsto_defectTrace hS hr q
  obtain ⟨i0, h0⟩ := tendsto_defectTrace hS hr 0
  have p0 := (FreeField.freeCutFourier_pos le_rfl zero_lt_one hr (0 : Space)).ne'
  have h := (((tendsto_factor hS hr q).pow 2).mul h1).sub ((((tendsto_factor hS hr 0).pow 2).mul h0).mul (((tendsto_shifted hS hr q).div (tendsto_shifted hS hr 0) p0).pow 2))
  refine limit_eq (h.congr' (hS.mono fun ε H => ?_)) ?_
  · simp only [Pi.div_apply]
    rw [H.theta_eq hr q]
    ring
  · have e := average_bubbleWave hr q
    have e1 (k : Space) : cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * (bubbleWave r (q + k) + bubbleWave r (q - k) - 2 * bubbleWave r k) =
        cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * (bubbleWave r (q + k) + bubbleWave r (q - k)) -
          cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * (bubbleWave r (0 + k) + bubbleWave r (0 - k)) := by
      rw [zero_add, zero_sub, bubbleWave_neg]
      ring
    simp only [e1] at e
    rw [integral_sub i1 i0] at e
    generalize ∫ k : Space, cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * (bubbleWave r (q + k) + bubbleWave r (q - k)) = X at e ⊢
    generalize ∫ k : Space, cutDensityFourier 0 r k * freeCutFourier 0 r k ^ 2 * (bubbleWave r (0 + k) + bubbleWave r (0 - k)) = Y at e ⊢
    have k : freeCutFourier 0 r 0 ^ 2 * (freeCutFourier 0 r q / freeCutFourier 0 r 0) ^ 2 = freeCutFourier 0 r q ^ 2 := by field_simp
    linear_combination (-18 * freeCutFourier 0 r q ^ 2) * e + 18 * (2 * Real.pi)⁻¹ ^ 3 * Y * k

end Phi44Eps.Proofs.SmallEps
