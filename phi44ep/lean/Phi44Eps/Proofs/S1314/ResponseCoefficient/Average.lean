module

public import Phi44Eps.Statements.S8.Insertion
public import Phi44Eps.Proofs.S1314.ResponseCoefficient.Pairs
public import Phi44Eps.Proofs.S1314.ResponseCoefficient.Symbol
public import Phi44Eps.Proofs.S8.Response.Attach
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Inputs
import Phi44Eps.Proofs.S7.Coupling.Convolution
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.Response.Derivatives
import Phi44Eps.Proofs.S8.Response.Primes
import Phi44Eps.Proofs.S8.Response.Weak

/-!
# The loops as averages over the momenta

Paper `paper/phi44eps.tex`, lines 5139–5152 (Step 3 of the proof of Proposition 14.1): `ρ_R`, `ι_R` and `β_R g_R` are integrals over `[-π,π]³` of `K̂_R(p)` times `a(p)`, `a'(p)` and `Ĝ(p)³`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.ResponseWave

open InsertionResponse

/-- `(2π)⁻³ ∫ K̂_R(p) f(p) dp` over `[-π,π]³`. -/
@[expose] noncomputable def average (R : ℝ) (f : Space → ℝ) : ℝ := (2 * Real.pi)⁻¹ ^ 3 * ∫ p in brillouinZone, symbol R p * f p

private theorem integrable_mul {f : Space → ℝ} (R : ℝ) (hf : Continuous f) : IntegrableOn (fun p => symbol R p * f p) brillouinZone :=
  ((continuous_symbol R).mul hf).continuousOn.integrableOn_compact Fourier.isCompact_brillouinZone

theorem average_add {f h : Space → ℝ} (R : ℝ) (hf : Continuous f) (hh : Continuous h) : average R (fun p => f p + h p) = average R f + average R h := by
  simp only [average, mul_add]
  rw [integral_add (integrable_mul R hf) (integrable_mul R hh), mul_add]

theorem average_const_mul (R c : ℝ) (f : Space → ℝ) : average R (fun p => c * f p) = c * average R f := by
  simp only [average, mul_left_comm (symbol R _) c]
  rw [integral_const_mul]
  ring

private theorem average_three {f₁ f₂ f₃ : Space → ℝ} (R c₁ c₂ c₃ : ℝ) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    average R (fun p => c₁ * f₁ p + (c₂ * f₂ p + c₃ * f₃ p)) = c₁ * average R f₁ + (c₂ * average R f₂ + c₃ * average R f₃) := by
  rw [average_add (f := fun p => c₁ * f₁ p) (h := fun p => c₂ * f₂ p + c₃ * f₃ p) R (by fun_prop) (by fun_prop),
    average_add (f := fun p => c₂ * f₂ p) (h := fun p => c₃ * f₃ p) R (by fun_prop) (by fun_prop), average_const_mul, average_const_mul, average_const_mul]

theorem abs_average_le {f h : Space → ℝ} (R : ℝ) (hh : Continuous h) (hfh : ∀ p ∈ brillouinZone, |f p| ≤ h p) : |average R f| ≤ average R h := by
  rw [average, average, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine norm_integral_le_of_norm_le (f := fun p => symbol R p * f p) (integrable_mul R hh) ?_
  filter_upwards [ae_restrict_mem Fourier.measurableSet_brillouinZone] with p hp
  rw [norm_mul, Real.norm_of_nonneg (symbol_pos R p).le]
  exact mul_le_mul_of_nonneg_left (hfh p hp) (symbol_pos R p).le

/-! ### Sums with a wave -/

section Sums

variable {c : (Fin (2 * 2) → Site) → ℝ}

private theorem wave_comm (p : Space) : (∑' x : PinnedFamily Site (2 * 2), wave (2 : Fin 4) (3 : Fin 4) p x.1 * c x.1) =
    ∑' x : PinnedFamily Site (2 * 2), c x.1 * Real.cos (momentumDot p (x.1 (2 : Fin 4) - x.1 (3 : Fin 4))) := tsum_congr fun _ => mul_comm _ _

private theorem continuous_sum (hc : Summable fun x : PinnedFamily Site (2 * 2) => c x.1) :
    Continuous fun p => ∑' x : PinnedFamily Site (2 * 2), wave (2 : Fin 4) (3 : Fin 4) p x.1 * c x.1 := by
  simp only [wave_comm]
  exact continuous_wave hc fun x => x.1 (2 : Fin 4) - x.1 (3 : Fin 4)

private theorem average_sum (hc : Summable fun x : PinnedFamily Site (2 * 2) => c x.1) (R : ℝ) :
    average R (fun p => ∑' x : PinnedFamily Site (2 * 2), wave (2 : Fin 4) (3 : Fin 4) p x.1 * c x.1) = ∑' x : PinnedFamily Site (2 * 2), wKer R x.1 * c x.1 := by
  have hcount : Countable (PinnedFamily Site (2 * 2)) := inferInstanceAs (Countable {x : Fin (2 * 2) → Site // _})
  simp only [wave_comm]
  exact (integral_symbol_wave hc (fun x => x.1 (2 : Fin 4) - x.1 (3 : Fin 4)) R).trans (tsum_congr fun x => mul_comm _ _)

end Sums

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r : ℝ}

section Law

variable (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
include hp hR hχ

theorem continuous_G : Continuous fun p => rSum (cutLaw ε g lam R 0) 1 (wave (0 : Fin 2) (1 : Fin 2) p) := by
  obtain ⟨hμ, hc⟩ := converge_cut hp hR hχ
  obtain ⟨g1, -, g3⟩ := hasSum_twoPoint hc hμ
  simp only [← fun p => (g3 p).tsum_eq]
  exact continuous_wave g1.summable fun z => z

theorem continuous_a : Continuous fun p => rSum (cutLaw ε g lam R 0) 2 (wave (2 : Fin 4) (3 : Fin 4) p) :=
  continuous_sum (by simpa only [wOne, one_mul] using (converge_cut hp hR hχ).2.two)

theorem average_a : average R (fun p => rSum (cutLaw ε g lam R 0) 2 (wave (2 : Fin 4) (3 : Fin 4) p)) = rSum (cutLaw ε g lam R 0) 2 (wKer R) :=
  average_sum (by simpa only [wOne, one_mul] using (converge_cut hp hR hχ).2.two) R

/-- `(2π)⁻³ ∫ K̂_R Ĝ³ = ∑ K_R (G * G * G)`. -/
theorem average_cube : average R (fun p => rSum (cutLaw ε g lam R 0) 1 (wave (0 : Fin 2) (1 : Fin 2) p) ^ 3) = ∑' x : Site × Site × Site, smoothingKernel R x.1 *
    (twoPoint (cutLaw ε g lam R 0) x.2.1 * twoPoint (cutLaw ε g lam R 0) x.2.2 * twoPoint (cutLaw ε g lam R 0) (x.1 - x.2.1 - x.2.2)) := by
  obtain ⟨hμ, hc⟩ := converge_cut hp hR hχ
  obtain ⟨g1, g2, g3⟩ := hasSum_twoPoint hc hμ
  simp only [← fun p => (hasSum_three_sites g1.summable g2 (g3 p)).tsum_eq]
  refine (integral_symbol_wave (Coupling.hasSum_mul_pair g1 (Coupling.hasSum_mul_pair g1 g1)).summable (fun t : Site × Site × Site => t.1 + (t.2.1 + t.2.2)) R).trans ?_
  rw [← Coupling.sumTriple.tsum_eq fun x : Site × Site × Site => smoothingKernel R x.1 *
    (twoPoint (cutLaw ε g lam R 0) x.2.1 * twoPoint (cutLaw ε g lam R 0) x.2.2 * twoPoint (cutLaw ε g lam R 0) (x.1 - x.2.1 - x.2.2))]
  refine tsum_congr fun t => ?_
  change _ = smoothingKernel R (t.1 + t.2.1 + t.2.2) * (twoPoint (cutLaw ε g lam R 0) t.1 * twoPoint (cutLaw ε g lam R 0) t.2.1 *
    twoPoint (cutLaw ε g lam R 0) (t.1 + t.2.1 + t.2.2 - t.1 - t.2.1))
  rw [show t.1 + t.2.1 + t.2.2 - t.1 - t.2.1 = t.2.2 by abel, add_assoc]
  ring

end Law

section Primed

variable (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hr : 0 < r)
include hp hR hχ hr

private theorem summable_primed : Summable fun x : PinnedFamily Site (2 * 2) => insertedCumulant ε g lam R (flowKernel ε r) x.1 := by
  simpa only [wOne, one_mul] using (hasDerivWithinAt_rSum hp (isInsertion_flowKernel hp hr) (decays_flowKernel hp hr) hR hχ one_le_two (isSlow_one 2)).1

theorem continuous_b : Continuous fun p => dSum ε g lam R (flowKernel ε r) 2 (wave (2 : Fin 4) (3 : Fin 4) p) := continuous_sum (summable_primed hp hR hχ hr)

theorem average_b : average R (fun p => dSum ε g lam R (flowKernel ε r) 2 (wave (2 : Fin 4) (3 : Fin 4) p)) = dSum ε g lam R (flowKernel ε r) 2 (wKer R) :=
  average_sum (summable_primed hp hR hχ hr) R

/-- **The rate of `θ/χ` as an average**: `2ρ_R - ι_R + β_R g_R/3` is the average of `q (a/χ - a'/(2χ') + u Ĝ³/χ⁴)`. -/
theorem rate_eq : 2 * massLoop ε g lam R - insertedMassLoop ε g lam R r + 1 / 3 * runningBeta ε g lam R * runningCoupling ε g lam R =
    alphaExp ε * cutMass ε R * average R fun p =>
      (cutChi ε g lam R)⁻¹ * rSum (cutLaw ε g lam R 0) 2 (wave (2 : Fin 4) (3 : Fin 4) p) +
        (-(2 * dSum ε g lam R (flowKernel ε r) 1 (wOne 1))⁻¹ * dSum ε g lam R (flowKernel ε r) 2 (wave (2 : Fin 4) (3 : Fin 4) p) +
          rSum (cutLaw ε g lam R 0) 2 (wOne 2) / cutChi ε g lam R ^ 4 * rSum (cutLaw ε g lam R 0) 1 (wave (0 : Fin 2) (1 : Fin 2) p) ^ 3) := by
  have hX := (shapeSeries ε g lam R hp hR hχ).chi_pos
  have hY := insertedChi_pos hp hR hχ hr
  have e1 := massLoop_eq hX
  have e2 := iota_eq hY
  rw [insertedChi_eq hp (isInsertion_flowKernel hp hr) (decays_flowKernel hp hr) hR hχ] at hY e2
  have cG : Continuous fun p => rSum (cutLaw ε g lam R 0) 1 (wave (0 : Fin 2) (1 : Fin 2) p) ^ 3 := (continuous_G hp hR hχ).pow 3
  rw [average_three R _ _ _ (continuous_a hp hR hχ) (continuous_b hp hR hχ hr) cG, average_a hp hR hχ, average_b hp hR hχ hr, average_cube hp hR hχ, runningBeta, coupling_eq' hR,
    ← rpow_eps hR,
    Real.rpow_neg hR.le]
  have hε : 0 < R ^ ε := Real.rpow_pos_of_pos hR _
  have e3 : 2 * massLoop ε g lam R = alphaExp ε * cutMass ε R * ((cutChi ε g lam R)⁻¹ * rSum (cutLaw ε g lam R 0) 2 (wKer R)) := by
    field_simp
    linarith
  have e4 : insertedMassLoop ε g lam R r = alphaExp ε * cutMass ε R * ((2 * dSum ε g lam R (flowKernel ε r) 1 (wOne 1))⁻¹ * dSum ε g lam R (flowKernel ε r) 2 (wKer R)) := by
    field_simp
    linarith
  rw [e3, e4]
  field_simp
  ring

end Primed

end Phi44Eps.Proofs.ResponseWave
