module

public import Phi44Eps.Proofs.S1314.ResponseCoefficient.Flow
public import Phi44Eps.Proofs.S1314.ResponseCoefficient.Pairs
public import Phi44Eps.Proofs.S1314.ResponseCoefficient.Symbol
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S8.Response.Primes
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The equations of the transforms

Paper `paper/phi44eps.tex`, (e.therm.fourier), line 5081, and (e.therm.da), line 5088. With `q = α d_R` and `Q̂(p) = q K̂_R(p)`, the sums `Ĝ`, `Ĝ'` and `a'` with the wave of the momentum `p` satisfy
`R ∂_R Ĝ = Q̂ Ĝ² - ½ s`, `R ∂_R Ĝ' = 2 Q̂ Ĝ Ĝ' - ½ s'` and `R ∂_R a' = 2 (q χ + Q̂ Ĝ) a' + 2 (q χ' + Q̂ Ĝ') a - ½ t'`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.ResponseWave

open InsertionResponse

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} {Q : Site → ℝ}

theorem isTame_wave {m : ℕ} (j k : Fin m) (p : Space) : IsTame (wave j k p) := ⟨1, zero_le_one, abs_wave_le j k p⟩

/-- The transform of `Q_R = α d_R K_R`. -/
private theorem hasSum_flowKernel (ε R : ℝ) (p : Space) : HasSum (fun z => flowKernel ε R z * Real.cos (momentumDot p z)) (alphaExp ε * cutMass ε R * symbol R p) :=
  ((hasSum_symbol R p).mul_left (alphaExp ε * cutMass ε R)).congr_fun fun z => by rw [flowKernel, mul_assoc]

/-- `R ∂_R Ĝ = Q̂ Ĝ² - ½ s`. -/
theorem flow_G (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (p : Space) :
    HasDerivAt (fun S => rSum (cutLaw ε g lam S 0) 1 (wave (0 : Fin 2) (1 : Fin 2) p))
      (R⁻¹ * (alphaExp ε * cutMass ε R * symbol R p * rSum (cutLaw ε g lam R 0) 1 (wave (0 : Fin 2) (1 : Fin 2) p) ^ 2 -
        1 / 2 * (alphaExp ε * cutMass ε R * rSum (cutLaw ε g lam R 0) 2 (lift 1 R (wave (0 : Fin 2) (1 : Fin 2) p))))) R := by
  obtain ⟨hμ, hc⟩ := converge_cut hp hR hχ
  refine (flow_rSum hp hR hχ le_rfl (isTame_wave _ _ p)).congr_deriv ?_
  rw [rPairs_one_wave hc hμ (flowKernel_total ε R).summable (flowKernel_neg ε R) (hasSum_flowKernel ε R p)]
  ring

section Flow

variable (hp : IsFlowParam ε g lam) (hQ : IsInsertion Q) (hd : DecaysExponentially Q) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
include hp hQ hd hR hχ

/-- `R ∂_R Ĝ' = 2 Q̂ Ĝ Ĝ' - ½ s'`. -/
theorem flow_H (p : Space) : HasDerivAt (fun S => dSum ε g lam S Q 1 (wave (0 : Fin 2) (1 : Fin 2) p))
    (R⁻¹ * (2 * (alphaExp ε * cutMass ε R * symbol R p * rSum (cutLaw ε g lam R 0) 1 (wave (0 : Fin 2) (1 : Fin 2) p) * dSum ε g lam R Q 1 (wave (0 : Fin 2) (1 : Fin 2) p)) -
      1 / 2 * (alphaExp ε * cutMass ε R * dSum ε g lam R Q 2 (lift 1 R (wave (0 : Fin 2) (1 : Fin 2) p))))) R := by
  have hG := (hasDerivWithinAt_tame hp hQ hd hR hχ le_rfl (isTame_wave (0 : Fin 2) (1 : Fin 2) p)).2
  have hj := ((hG.pow 2).const_mul (alphaExp ε * cutMass ε R * symbol R p)).const_mul 2
  have e : (fun s => rPairs (insertedLaw ε g lam R s Q) 1 (flowKernel ε R) (wave (0 : Fin 2) (1 : Fin 2) p)) =ᶠ[𝓝[≥] 0]
      fun s => 2 * (alphaExp ε * cutMass ε R * symbol R p * rSum (insertedLaw ε g lam R s Q) 1 (wave (0 : Fin 2) (1 : Fin 2) p) ^ 2) := by
    filter_upwards [eventually_converge hp hQ hd hR hχ] with s hs
    exact rPairs_one_wave hs.2 hs.1 (flowKernel_total ε R).summable (flowKernel_neg ε R) (hasSum_flowKernel ε R p)
  refine (flow_dSum hp hQ hd hR hχ le_rfl (isTame_wave _ _ p) (hj.congr_of_eventuallyEq e (e.self_of_nhdsWithin self_mem_Ici))).congr_deriv ?_
  rw [insertedLaw_zero]
  push_cast
  ring

/-- `R ∂_R a' = 2 (q χ + Q̂ Ĝ) a' + 2 (q χ' + Q̂ Ĝ') a - ½ t'`. -/
theorem flow_b (p : Space) : HasDerivAt (fun S => dSum ε g lam S Q 2 (wave (2 : Fin 4) (3 : Fin 4) p))
    (R⁻¹ * (2 * (alphaExp ε * cutMass ε R * rSum (cutLaw ε g lam R 0) 1 (wOne 1) +
          alphaExp ε * cutMass ε R * symbol R p * rSum (cutLaw ε g lam R 0) 1 (wave (0 : Fin 2) (1 : Fin 2) p)) * dSum ε g lam R Q 2 (wave (2 : Fin 4) (3 : Fin 4) p) +
        2 * (alphaExp ε * cutMass ε R * dSum ε g lam R Q 1 (wOne 1) + alphaExp ε * cutMass ε R * symbol R p * dSum ε g lam R Q 1 (wave (0 : Fin 2) (1 : Fin 2) p)) *
          rSum (cutLaw ε g lam R 0) 2 (wave (2 : Fin 4) (3 : Fin 4) p) -
      1 / 2 * (alphaExp ε * cutMass ε R * dSum ε g lam R Q 3 (lift 2 R (wave (2 : Fin 4) (3 : Fin 4) p))))) R := by
  have hX := (hasDerivWithinAt_rSum hp hQ hd hR hχ le_rfl (isSlow_one 1)).2
  have hG := (hasDerivWithinAt_tame hp hQ hd hR hχ le_rfl (isTame_wave (0 : Fin 2) (1 : Fin 2) p)).2
  have ha := (hasDerivWithinAt_tame hp hQ hd hR hχ one_le_two (isTame_wave (2 : Fin 4) (3 : Fin 4) p)).2
  have hj := (((hG.const_mul (alphaExp ε * cutMass ε R * symbol R p)).add (hX.const_mul (alphaExp ε * cutMass ε R))).mul ha).const_mul 4
  have e : (fun s => rPairs (insertedLaw ε g lam R s Q) 2 (flowKernel ε R) (wave (2 : Fin 4) (3 : Fin 4) p)) =ᶠ[𝓝[≥] 0]
      fun s => 4 * ((alphaExp ε * cutMass ε R * symbol R p * rSum (insertedLaw ε g lam R s Q) 1 (wave (0 : Fin 2) (1 : Fin 2) p) +
        alphaExp ε * cutMass ε R * rSum (insertedLaw ε g lam R s Q) 1 (wOne 1)) * rSum (insertedLaw ε g lam R s Q) 2 (wave (2 : Fin 4) (3 : Fin 4) p)) := by
    filter_upwards [eventually_converge hp hQ hd hR hχ] with s hs
    rw [rPairs_two_wave hs.2 hs.1 (flowKernel_total ε R).summable (flowKernel_neg ε R) (hasSum_flowKernel ε R p), (flowKernel_total ε R).tsum_eq]
  refine (flow_dSum hp hQ hd hR hχ one_le_two (isTame_wave _ _ p) (hj.congr_of_eventuallyEq e (e.self_of_nhdsWithin self_mem_Ici))).congr_deriv ?_
  simp only [Pi.add_apply, insertedLaw_zero]
  ring

end Flow

end Phi44Eps.Proofs.ResponseWave
