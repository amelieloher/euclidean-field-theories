module

public import Phi44Eps.Proofs.S8.Response.Attach
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The linearised flow

Paper `paper/phi44eps.tex`, lines 2327–2355: the derivatives in `R` of the sums of the primed cumulants. With `p = α d_R`, `m = p σ_R`, where `σ_R` is the second moment of `K_R`, and with the sums `X`, `V₂`,
`V₃`, `M`, `D` of `Closed.lean`, a prime denotes the derivative of the insertion. The terms with `V_{n+1}'` are `-l/2`, `l ≥ 0`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.InsertionResponse

variable {ε : ℝ} {g : ℝ≥0∞} {lam R σ : ℝ} {Q : Site → ℝ}

theorem eventually_converge (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hd : DecaysExponentially Q) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∀ᶠ s in 𝓝[≥] (0 : ℝ), IsGood (insertedLaw ε g lam R s Q) ∧ Converge (insertedLaw ε g lam R s Q) := by
  filter_upwards [self_mem_nhdsWithin, eventually_summable hp hQ hd hR hχ le_rfl (isSlow_one 1), eventually_summable hp hQ hd hR hχ one_le_two (isSlow_one 2),
    eventually_summable hp hQ hd hR hχ (n := 3) (by norm_num) (isSlow_one 3), eventually_summable hp hQ hd hR hχ le_rfl isSlow_dist₁,
    eventually_summable hp hQ hd hR hχ one_le_two isSlow_dist₂] with s hs h1 h2 h3 h4 h5
  exact ⟨isGood_inserted hp hQ hR hs, h1, h2, h3, h4, h5⟩

theorem converge_cut (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : IsGood (cutLaw ε g lam R 0) ∧ Converge (cutLaw ε g lam R 0) := by
  have h := (eventually_converge hp (isInsertion_flowKernel hp hR) (decays_flowKernel hp hR) hR hχ).self_of_nhdsWithin self_mem_Ici
  rwa [insertedLaw_zero] at h

private theorem hasSum_moment (h : HasSum (fun z => smoothingKernel R z * siteNorm z ^ 2) σ) :
    HasSum (fun z => flowKernel ε R z * siteNorm z ^ 2) (alphaExp ε * cutMass ε R * σ) :=
  (h.mul_left (alphaExp ε * cutMass ε R)).congr_fun fun z => by rw [flowKernel, mul_assoc]

section Flow

variable (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hd : DecaysExponentially Q) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
include hp hQ hd hR hχ

/-- `R ∂_R X' = 2p X X' - ½ p ∑ K_R V₂'`. -/
theorem flow_chi : HasDerivAt (fun r => dSum ε g lam r Q 1 (wOne 1))
    (R⁻¹ * (1 / 2 * (4 * (alphaExp ε * cutMass ε R * rSum (cutLaw ε g lam R 0) 1 (wOne 1) * dSum ε g lam R Q 1 (wOne 1)) -
      alphaExp ε * cutMass ε R * dSum ε g lam R Q 2 (wKer R)))) R := by
  have hX := (hasDerivWithinAt_rSum hp hQ hd hR hχ le_rfl (isSlow_one 1)).2
  have hj := ((hX.pow 2).const_mul (alphaExp ε * cutMass ε R)).const_mul 2
  have e : (fun s => rPairs (insertedLaw ε g lam R s Q) 1 (flowKernel ε R) (wOne 1)) =ᶠ[𝓝[≥] 0]
      fun s => 2 * (alphaExp ε * cutMass ε R * rSum (insertedLaw ε g lam R s Q) 1 (wOne 1) ^ 2) := by
    filter_upwards [eventually_converge hp hQ hd hR hχ] with s hs
    exact rPairs_one hs.1 (flowKernel_nonneg' hp hR) (flowKernel_total ε R)
  obtain ⟨l, -, h1, h2⟩ := insertion_flow hp hQ hd hR hχ le_rfl (isSlow_one 1) (hj.congr_of_eventuallyEq e (e.self_of_nhdsWithin self_mem_Ici))
  have h3 := (hasDerivWithinAt_rSum hp hQ hd hR hχ one_le_two (isSlow_wKer R)).2.const_mul (alphaExp ε * cutMass ε R)
  simp only [rLoop_one] at h1
  have h4 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 h3
  refine h2.congr_deriv ?_
  rw [h4, insertedLaw_zero]
  push_cast
  ring

/-- `R ∂_R V₂' = 4p (X' V₂ + X V₂') - l/2`. -/
theorem flow_two : ∃ l ≥ 0, HasDerivAt (fun r => dSum ε g lam r Q 2 (wOne 2))
    (R⁻¹ * (1 / 2 * (8 * (alphaExp ε * cutMass ε R * (dSum ε g lam R Q 1 (wOne 1) * rSum (cutLaw ε g lam R 0) 2 (wOne 2) +
      rSum (cutLaw ε g lam R 0) 1 (wOne 1) * dSum ε g lam R Q 2 (wOne 2))) - l))) R := by
  have hX := (hasDerivWithinAt_rSum hp hQ hd hR hχ le_rfl (isSlow_one 1)).2
  have hV := (hasDerivWithinAt_rSum hp hQ hd hR hχ one_le_two (isSlow_one 2)).2
  have hj := ((hX.const_mul (alphaExp ε * cutMass ε R)).mul hV).const_mul 8
  have e : (fun s => rPairs (insertedLaw ε g lam R s Q) 2 (flowKernel ε R) (wOne 2)) =ᶠ[𝓝[≥] 0]
      fun s => 8 * (alphaExp ε * cutMass ε R * rSum (insertedLaw ε g lam R s Q) 1 (wOne 1) * rSum (insertedLaw ε g lam R s Q) 2 (wOne 2)) := by
    filter_upwards [eventually_converge hp hQ hd hR hχ] with s hs
    exact rPairs_two hs.1 (flowKernel_nonneg' hp hR) (flowKernel_neg ε R) (flowKernel_total ε R)
  obtain ⟨l, h0, -, h2⟩ := insertion_flow hp hQ hd hR hχ one_le_two (isSlow_one 2) (hj.congr_of_eventuallyEq e (e.self_of_nhdsWithin self_mem_Ici))
  refine ⟨l, h0, h2.congr_deriv ?_⟩
  rw [insertedLaw_zero]
  ring

/-- `R ∂_R V₃' = 6p (X' V₃ + X V₃') + 20p V₂ V₂' - l/2`. -/
theorem flow_three : ∃ l ≥ 0, HasDerivAt (fun r => dSum ε g lam r Q 3 (wOne 3))
    (R⁻¹ * (1 / 2 * (12 * (alphaExp ε * cutMass ε R * (dSum ε g lam R Q 1 (wOne 1) * rSum (cutLaw ε g lam R 0) 3 (wOne 3) +
      rSum (cutLaw ε g lam R 0) 1 (wOne 1) * dSum ε g lam R Q 3 (wOne 3))) +
      40 * (alphaExp ε * cutMass ε R * (rSum (cutLaw ε g lam R 0) 2 (wOne 2) * dSum ε g lam R Q 2 (wOne 2))) - l))) R := by
  have h3 : 1 ≤ 3 := by norm_num
  have hX := (hasDerivWithinAt_rSum hp hQ hd hR hχ le_rfl (isSlow_one 1)).2
  have hV := (hasDerivWithinAt_rSum hp hQ hd hR hχ one_le_two (isSlow_one 2)).2
  have hW := (hasDerivWithinAt_rSum hp hQ hd hR hχ h3 (isSlow_one 3)).2
  have hj := (((hX.const_mul (alphaExp ε * cutMass ε R)).mul hW).const_mul 12).add (((hV.pow 2).const_mul (alphaExp ε * cutMass ε R)).const_mul 20)
  have e : (fun s => rPairs (insertedLaw ε g lam R s Q) 3 (flowKernel ε R) (wOne 3)) =ᶠ[𝓝[≥] 0]
      fun s => 12 * (alphaExp ε * cutMass ε R * rSum (insertedLaw ε g lam R s Q) 1 (wOne 1) * rSum (insertedLaw ε g lam R s Q) 3 (wOne 3)) +
        20 * (alphaExp ε * cutMass ε R * rSum (insertedLaw ε g lam R s Q) 2 (wOne 2) ^ 2) := by
    filter_upwards [eventually_converge hp hQ hd hR hχ] with s hs
    exact rPairs_three hs.2 hs.1 (flowKernel_nonneg' hp hR) (flowKernel_neg ε R) (flowKernel_total ε R)
  obtain ⟨l, h0, -, h2⟩ := insertion_flow hp hQ hd hR hχ h3 (isSlow_one 3) (hj.congr_of_eventuallyEq e (e.self_of_nhdsWithin self_mem_Ici))
  refine ⟨l, h0, h2.congr_deriv ?_⟩
  rw [insertedLaw_zero]
  push_cast
  ring

/-- `R ∂_R M' = 2p (X' M + X M') + 2pσ X X' - l/2`. -/
theorem flow_dist₁ (hσ : HasSum (fun z => smoothingKernel R z * siteNorm z ^ 2) σ) : ∃ l ≥ 0, HasDerivAt (fun r => dSum ε g lam r Q 1 wDist₁)
    (R⁻¹ * (1 / 2 * (4 * (alphaExp ε * cutMass ε R * (dSum ε g lam R Q 1 (wOne 1) * rSum (cutLaw ε g lam R 0) 1 wDist₁ +
      rSum (cutLaw ε g lam R 0) 1 (wOne 1) * dSum ε g lam R Q 1 wDist₁)) +
      4 * (alphaExp ε * cutMass ε R * σ * (rSum (cutLaw ε g lam R 0) 1 (wOne 1) * dSum ε g lam R Q 1 (wOne 1))) - l))) R := by
  have hX := (hasDerivWithinAt_rSum hp hQ hd hR hχ le_rfl (isSlow_one 1)).2
  have hM := (hasDerivWithinAt_rSum hp hQ hd hR hχ le_rfl isSlow_dist₁).2
  have hj := (((hX.const_mul (alphaExp ε * cutMass ε R)).mul hM).const_mul 4).add (((hX.pow 2).const_mul (alphaExp ε * cutMass ε R * σ)).const_mul 2)
  have e : (fun s => rPairs (insertedLaw ε g lam R s Q) 1 (flowKernel ε R) wDist₁) =ᶠ[𝓝[≥] 0]
      fun s => 4 * (alphaExp ε * cutMass ε R * rSum (insertedLaw ε g lam R s Q) 1 (wOne 1) * rSum (insertedLaw ε g lam R s Q) 1 wDist₁) +
        2 * (alphaExp ε * cutMass ε R * σ * rSum (insertedLaw ε g lam R s Q) 1 (wOne 1) ^ 2) := by
    filter_upwards [eventually_converge hp hQ hd hR hχ] with s hs
    exact rPairs_dist₁ hs.2 hs.1 (flowKernel_nonneg' hp hR) (flowKernel_neg ε R) (flowKernel_total ε R) (hasSum_moment hσ)
  obtain ⟨l, h0, -, h2⟩ := insertion_flow hp hQ hd hR hχ le_rfl isSlow_dist₁ (hj.congr_of_eventuallyEq e (e.self_of_nhdsWithin self_mem_Ici))
  refine ⟨l, h0, h2.congr_deriv ?_⟩
  rw [insertedLaw_zero]
  push_cast
  ring

/-- `R ∂_R D' = 4p (X' D + X D') + 2p ((M + σX) V₂' + (M' + σX') V₂) - l/2`. -/
theorem flow_dist₂ (hσ : HasSum (fun z => smoothingKernel R z * siteNorm z ^ 2) σ) : ∃ l ≥ 0, HasDerivAt (fun r => dSum ε g lam r Q 2 wDist₂)
    (R⁻¹ * (1 / 2 * (8 * (alphaExp ε * cutMass ε R * (dSum ε g lam R Q 1 (wOne 1) * rSum (cutLaw ε g lam R 0) 2 wDist₂ +
      rSum (cutLaw ε g lam R 0) 1 (wOne 1) * dSum ε g lam R Q 2 wDist₂)) +
      4 * (alphaExp ε * cutMass ε R * ((rSum (cutLaw ε g lam R 0) 1 wDist₁ + σ * rSum (cutLaw ε g lam R 0) 1 (wOne 1)) * dSum ε g lam R Q 2 (wOne 2) +
        (dSum ε g lam R Q 1 wDist₁ + σ * dSum ε g lam R Q 1 (wOne 1)) * rSum (cutLaw ε g lam R 0) 2 (wOne 2))) - l))) R := by
  have hX := (hasDerivWithinAt_rSum hp hQ hd hR hχ le_rfl (isSlow_one 1)).2
  have hM := (hasDerivWithinAt_rSum hp hQ hd hR hχ le_rfl isSlow_dist₁).2
  have hV := (hasDerivWithinAt_rSum hp hQ hd hR hχ one_le_two (isSlow_one 2)).2
  have hD := (hasDerivWithinAt_rSum hp hQ hd hR hχ one_le_two isSlow_dist₂).2
  have hj := (((hX.const_mul (alphaExp ε * cutMass ε R)).mul hD).const_mul 8).add
    ((((hM.const_mul (alphaExp ε * cutMass ε R)).add (hX.const_mul (alphaExp ε * cutMass ε R * σ))).mul hV).const_mul 4)
  have e : (fun s => rPairs (insertedLaw ε g lam R s Q) 2 (flowKernel ε R) wDist₂) =ᶠ[𝓝[≥] 0]
      fun s => 8 * (alphaExp ε * cutMass ε R * rSum (insertedLaw ε g lam R s Q) 1 (wOne 1) * rSum (insertedLaw ε g lam R s Q) 2 wDist₂) +
        4 * ((alphaExp ε * cutMass ε R * rSum (insertedLaw ε g lam R s Q) 1 wDist₁ +
          alphaExp ε * cutMass ε R * σ * rSum (insertedLaw ε g lam R s Q) 1 (wOne 1)) * rSum (insertedLaw ε g lam R s Q) 2 (wOne 2)) := by
    filter_upwards [eventually_converge hp hQ hd hR hχ] with s hs
    exact rPairs_dist₂ hs.2 hs.1 (flowKernel_nonneg' hp hR) (flowKernel_neg ε R) (flowKernel_total ε R) (hasSum_moment hσ)
  obtain ⟨l, h0, -, h2⟩ := insertion_flow hp hQ hd hR hχ one_le_two isSlow_dist₂ (hj.congr_of_eventuallyEq e (e.self_of_nhdsWithin self_mem_Ici))
  refine ⟨l, h0, h2.congr_deriv ?_⟩
  simp only [Pi.add_apply, insertedLaw_zero]
  ring

end Flow

/-! ### At `R = r` -/

section Start

variable (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
include hp hR hχ

private theorem dSum_le {n : ℕ} (hn : 1 ≤ n) {W : (Fin (2 * n) → Site) → ℝ} (hW : IsSlow W) :
    dSum ε g lam R (flowKernel ε R) n W ≤ 1 / 2 * rPairs (cutLaw ε g lam R 0) n (flowKernel ε R) W := by
  rw [(dSum_eq hp (isInsertion_flowKernel hp hR) (decays_flowKernel hp hR) hR hχ hn).2 hW]
  have h : 0 ≤ rLoop (cutLaw ε g lam R 0) n (flowKernel ε R) W := tsum_nonneg fun t => mul_nonneg (hW.1 _) (mul_nonneg (flowKernel_nonneg' hp hR _)
    ((converge_cut hp hR hχ).1.nonneg _ (by simp [Nat.even_add_one]) (by simp) _))
  linarith

theorem start_chi : dSum ε g lam R (flowKernel ε R) 1 (wOne 1) =
    1 / 2 * (2 * (alphaExp ε * cutMass ε R * rSum (cutLaw ε g lam R 0) 1 (wOne 1) ^ 2) - alphaExp ε * cutMass ε R * rSum (cutLaw ε g lam R 0) 2 (wKer R)) := by
  rw [(dSum_eq hp (isInsertion_flowKernel hp hR) (decays_flowKernel hp hR) hR hχ le_rfl).2 (isSlow_one 1), rLoop_one,
    rPairs_one (converge_cut hp hR hχ).1 (flowKernel_nonneg' hp hR) (flowKernel_total ε R)]

theorem start_two : dSum ε g lam R (flowKernel ε R) 2 (wOne 2) ≤
    4 * (alphaExp ε * cutMass ε R * rSum (cutLaw ε g lam R 0) 1 (wOne 1) * rSum (cutLaw ε g lam R 0) 2 (wOne 2)) := by
  have h := dSum_le hp hR hχ one_le_two (isSlow_one 2)
  rw [rPairs_two (converge_cut hp hR hχ).1 (flowKernel_nonneg' hp hR) (flowKernel_neg ε R) (flowKernel_total ε R)] at h
  linarith

theorem start_three : dSum ε g lam R (flowKernel ε R) 3 (wOne 3) ≤
    6 * (alphaExp ε * cutMass ε R * rSum (cutLaw ε g lam R 0) 1 (wOne 1) * rSum (cutLaw ε g lam R 0) 3 (wOne 3)) +
      10 * (alphaExp ε * cutMass ε R * rSum (cutLaw ε g lam R 0) 2 (wOne 2) ^ 2) := by
  have h := dSum_le hp hR hχ (n := 3) (by norm_num) (isSlow_one 3)
  rw [rPairs_three (converge_cut hp hR hχ).2 (converge_cut hp hR hχ).1 (flowKernel_nonneg' hp hR) (flowKernel_neg ε R) (flowKernel_total ε R)] at h
  linarith

theorem start_dist₁ (hσ : HasSum (fun z => smoothingKernel R z * siteNorm z ^ 2) σ) : dSum ε g lam R (flowKernel ε R) 1 wDist₁ ≤
    2 * (alphaExp ε * cutMass ε R * rSum (cutLaw ε g lam R 0) 1 (wOne 1) * rSum (cutLaw ε g lam R 0) 1 wDist₁) +
      alphaExp ε * cutMass ε R * σ * rSum (cutLaw ε g lam R 0) 1 (wOne 1) ^ 2 := by
  have h := dSum_le hp hR hχ le_rfl isSlow_dist₁
  rw [rPairs_dist₁ (converge_cut hp hR hχ).2 (converge_cut hp hR hχ).1 (flowKernel_nonneg' hp hR) (flowKernel_neg ε R) (flowKernel_total ε R) (hasSum_moment hσ)] at h
  linarith

theorem start_dist₂ (hσ : HasSum (fun z => smoothingKernel R z * siteNorm z ^ 2) σ) : dSum ε g lam R (flowKernel ε R) 2 wDist₂ ≤
    4 * (alphaExp ε * cutMass ε R * rSum (cutLaw ε g lam R 0) 1 (wOne 1) * rSum (cutLaw ε g lam R 0) 2 wDist₂) +
      2 * ((alphaExp ε * cutMass ε R * rSum (cutLaw ε g lam R 0) 1 wDist₁ + alphaExp ε * cutMass ε R * σ * rSum (cutLaw ε g lam R 0) 1 (wOne 1)) *
        rSum (cutLaw ε g lam R 0) 2 (wOne 2)) := by
  have h := dSum_le hp hR hχ one_le_two isSlow_dist₂
  rw [rPairs_dist₂ (converge_cut hp hR hχ).2 (converge_cut hp hR hχ).1 (flowKernel_nonneg' hp hR) (flowKernel_neg ε R) (flowKernel_total ε R) (hasSum_moment hσ)] at h
  linarith

end Start

end Phi44Eps.Proofs.InsertionResponse
