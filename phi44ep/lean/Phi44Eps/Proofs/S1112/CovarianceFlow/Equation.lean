module

public import Phi44Eps.Proofs.S1112.CovarianceFlow.Data
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Phi44Eps.Proofs.S1112.Free.Symbol

/-!
# The equation of `𝒟_r` for the Fourier transforms

Paper `paper/phi44eps.tex`, lines 4349–4364 (proof of e.ampl.D). The number `w_r` is computed at `q = 0`: with the factor `f_r` of the trace of `𝒫_r^{⊗4}`, `w_r + f_r = -2α u_r`. Then
`r ∂_r 𝒫̂_r° = Q̂_r (𝒫̂_r°)² - ½ θ̂_r`, and e.ampl.freeflow is subtracted.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Phi44Eps.Proofs.CovFlow

variable {ε K r : ℝ}

private theorem hasDerivAt_cutMass (ε : ℝ) (hr : 0 < r) : HasDerivAt (cutMass ε) (r⁻¹ * (-alphaExp ε * cutMass ε r)) r := by
  refine ((Real.hasDerivAt_rpow_const (p := -alphaExp ε) (Or.inl hr.ne')).div_const (Real.Gamma (1 - alphaExp ε / 2))).congr_deriv ?_
  rw [Real.rpow_sub_one hr.ne', cutMass]
  ring

/-- `δ₀ + u_r 𝒫_r°`. -/
@[expose] noncomputable def shiftFactor (ε r : ℝ) : SignedMeasure Space := VectorMeasure.dirac 0 1 + massShift ε r • shiftedCov ε r

theorem vertexTrace_eq (ε r : ℝ) : vertexTrace ε r = signedConv (signedConv (shiftFactor ε r) (shiftFactor ε r)) (signedPairTrace ε r (vertexDefect ε r)) := rfl

theorem FlowData.sineFree_shiftFactor (H : FlowData ε K) (hr : 0 < r) : SineFree (shiftFactor ε r) := sineFree_dirac.add ((H.sineFree_shiftedCov hr).smul _)

theorem FlowData.conv_univ (H : FlowData ε K) (hr : 0 < r) : signedConv (shiftedCov ε r) (shiftedCov ε r) Set.univ = (cutMass ε r)⁻¹ ^ 2 := by
  have hS := H.sineFree_shiftedCov hr
  rw [← fourier_zero, fourier_conv _ hS, fourier_zero, H.massS r hr, sq]

theorem FlowData.conv_univ_ne (H : FlowData ε K) (hr : 0 < r) : signedConv (shiftedCov ε r) (shiftedCov ε r) Set.univ ≠ 0 := by
  rw [H.conv_univ hr]
  exact pow_ne_zero 2 (inv_ne_zero (H.cutMass_pos hr).ne')

theorem FlowData.sineFree_forcing (H : FlowData ε K) (hr : 0 < r) : SineFree (covForcing ε r) := by
  have hS := H.sineFree_shiftedCov hr
  have hA := H.sineFree_shiftFactor hr
  exact ((hA.conv hA).conv (H.trace hr).1).sub ((hS.conv hS).smul _)

private theorem FlowData.fourier_forcing (H : FlowData ε K) (hr : 0 < r) (q : Space) :
    signedFourier (covForcing ε r) q = (1 + massShift ε r * signedFourier (shiftedCov ε r) q) ^ 2 *
      (measureFourier (pairTrace ε r (fixedCutShape ε 2 r)) q - traceFactor ε r * measureFourier (fixedCutCov ε r) q ^ 2) - massFactor ε r * signedFourier (shiftedCov ε r) q ^ 2 := by
  have hS := H.sineFree_shiftedCov hr
  have hA := H.sineFree_shiftFactor hr
  obtain ⟨t1, -, t3⟩ := H.trace hr
  have hF : signedFourier (shiftFactor ε r) q = 1 + massShift ε r * signedFourier (shiftedCov ε r) q := by rw [shiftFactor, fourier_add, fourier_dirac, fourier_smul]
  rw [covForcing, fourier_sub, fourier_smul, vertexTrace_eq, fourier_conv _ t1, fourier_conv _ hA, fourier_conv _ hS, hF, t3]
  ring

private theorem measureFourier_zero (μ : Measure Space) : measureFourier μ 0 = μ.real Set.univ := by simp [measureFourier]

/-- The number `w_r` (line 4362): `w_r + f_r = -2α u_r`. -/
private theorem FlowData.factor_eq (H : FlowData ε K) (hr : 0 < r) : massFactor ε r + traceFactor ε r = -(2 * alphaExp ε * massShift ε r) := by
  have hd := H.cutMass_pos hr
  have hy : 0 < fixedMass ε := zero_lt_one.trans_le H.one_le
  have hm := H.massP r hr
  -- the equation of `𝒫̂_r` at `q = 0`
  have h1 : HasDerivAt (fun s => measureFourier (fixedCutCov ε s) 0) (r⁻¹ * (alphaExp ε * (fixedMass ε / cutMass ε r))) r := by
    have h2 := (hasDerivAt_cutMass ε hr).fun_inv hd.ne' |>.const_mul (fixedMass ε)
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq ((eventually_gt_nhds hr).mono fun s hs => ?_)
    · field_simp
    · simp only [measureFourier_zero, H.massP s hs, div_eq_mul_inv]
  have h2 := h1.unique (H.flow r hr 0)
  have h3 := mul_left_cancel₀ (inv_ne_zero hr.ne') h2
  -- the total mass of `θ_r`
  have h4 := H.fourier_forcing hr 0
  obtain ⟨p1, p2⟩ := H.fourierS r hr 0
  rw [fourier_zero, covForcing_univ (H.conv_univ_ne hr), p2] at h4
  rw [measureFourier_zero (fixedCutCov ε r), hm] at h3 h4 p1
  rw [cutDensityFourier, norm_zero] at h3
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, Real.exp_zero, mul_one] at h3
  have hu : massShift ε r = cutMass ε r / fixedMass ε - cutMass ε r := rfl
  generalize measureFourier (pairTrace ε r (fixedCutShape ε 2 r)) 0 = T at *
  generalize massFactor ε r = w at *
  generalize traceFactor ε r = f at *
  generalize massShift ε r = u at *
  generalize cutMass ε r = d at *
  generalize fixedMass ε = y at *
  have h5 : 1 + u * (y / d / (1 - u * (y / d))) = 1 / (1 - u * (y / d)) := by
    have := p1.ne'
    rw [eq_div_iff this, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ this]
    ring
  have h6 : T - f * (y / d) ^ 2 - w * (y / d) ^ 2 = 0 := by
    rw [h5] at h4
    generalize 1 - u * (y / d) = D at h4 p1
    have h6 : (T - f * (y / d) ^ 2 - w * (y / d) ^ 2) / D ^ 2 = 0 := by
      rw [h4]
      ring
    exact (div_eq_zero_iff.1 h6).resolve_right (pow_ne_zero 2 p1.ne')
  have hT : T = 2 * alphaExp ε * (y / d) * (y - 1) := by
    have : alphaExp ε * d * (y / d) ^ 2 = alphaExp ε * (y / d) * y := by field_simp
    rw [this] at h3
    linarith
  have h7 : (w + f) * (y / d) ^ 2 = -(2 * alphaExp ε * u) * (y / d) ^ 2 := by
    have h8 : u * (y / d) = 1 - y := by rw [hu]; field_simp
    calc (w + f) * (y / d) ^ 2 = T := by linarith
      _ = -(2 * alphaExp ε * (u * (y / d))) * (y / d) := by rw [hT, h8]; ring
      _ = _ := by ring
  exact mul_right_cancel₀ (pow_ne_zero 2 (div_pos hy hd).ne') h7

/-- `r ∂_r 𝒫̂_r° = Q̂_r (𝒫̂_r°)² - ½ θ̂_r` (line 4362). -/
private theorem FlowData.hasDerivAt_shifted (H : FlowData ε K) (hr : 0 < r) (q : Space) : HasDerivAt (fun s => signedFourier (shiftedCov ε s) q)
    (r⁻¹ * (cutDensityFourier ε r q * signedFourier (shiftedCov ε r) q ^ 2 - 1 / 2 * signedFourier (covForcing ε r) q)) r := by
  have hu : HasDerivAt (massShift ε) (r⁻¹ * (-alphaExp ε * massShift ε r)) r := by
    refine (((hasDerivAt_cutMass ε hr).div_const (fixedMass ε)).sub (hasDerivAt_cutMass ε hr)).congr_deriv ?_
    rw [massShift]
    ring
  have hP := H.flow r hr q
  obtain ⟨p1, p2⟩ := H.fourierS r hr q
  have h1 := hP.fun_div ((hu.fun_mul hP).const_sub 1) p1.ne'
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq ((eventually_gt_nhds hr).mono fun s hs => (H.fourierS s hs q).2)
  have hw := H.factor_eq hr
  rw [H.fourier_forcing hr q, p2]
  generalize measureFourier (pairTrace ε r (fixedCutShape ε 2 r)) q = T at *
  generalize measureFourier (fixedCutCov ε r) q = P at *
  generalize cutDensityFourier ε r q = Q at *
  have hw' : massFactor ε r = -(2 * alphaExp ε * massShift ε r) - traceFactor ε r := by linarith
  rw [hw']
  generalize traceFactor ε r = f at *
  generalize massShift ε r = u at *
  have h2 : 1 + u * (P / (1 - u * P)) = 1 / (1 - u * P) := by
    have := p1.ne'
    rw [eq_div_iff this, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ this]
    ring
  rw [h2, div_pow, div_pow]
  have := p1.ne'
  field_simp
  ring

/-- **The equation of `𝒟_r`** (e.ampl.D) for the Fourier transforms. -/
theorem FlowData.hasDerivAt_defect (H : FlowData ε K) (hr : 0 < r) (q : Space) : HasDerivAt (fun s => signedFourier (covDefect ε s) q)
    (r⁻¹ * (cutDensityFourier ε r q * (signedFourier (shiftedCov ε r) q + freeCutFourier ε r q) * signedFourier (covDefect ε r) q - 1 / 2 * signedFourier (covForcing ε r) q)) r := by
  refine (((H.hasDerivAt_shifted hr q).sub (FreeField.hasDerivAt_freeCutFourier H.pos.le H.lt_one hr q)).congr_deriv ?_).congr_of_eventuallyEq
    ((eventually_gt_nhds hr).mono fun s hs => (H.defect hs).2.2 q)
  rw [(H.defect hr).2.2 q]
  ring

end Phi44Eps.Proofs.CovFlow
