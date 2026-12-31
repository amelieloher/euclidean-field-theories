module

public import Phi44.Proofs.P1.OU.SampledAnnulus
public import Phi44.Proofs.P1.OU.InitialHeatDecay
public import Phi44.Proofs.P1.OU.SlowHeatGenerator
import Phi44.Proofs.P1.OU.HeatObservableErrors

/-!
# Initial observable on the sampled heat orbit

The initial real response observable is controlled by its error from
the spin-wave test and the exponential annular bound for that test.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- At fixed coefficients of the initial heat piece, the exponential
initial bound transfers from the spin-wave sum to its smooth response
representative. -/
public theorem ou_sampled_initial_heat_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (μ : Measure (TorusField L)) [IsProbabilityMeasure μ]
    {X : Ω → TorusField L} (hX : HasLaw X μ P)
    (hShift : ∀ a : TorusSite L, μ.map (torusShiftField a) = μ)
    (R : ℝ) (J : Finset (TorusSite L)) (K : ℕ) (t : ℕ → ℝ) (ht : Monotone t)
    (d : TorusSite L → ℝ) (c : ℕ → TorusSite L → ℂ)
    (F Z : TorusSite L → TorusField L → ℂ)
    (hF : ∀ j ∈ J, F j =ᵐ[μ] fun z => Z j z / (responseCoeff μ (wave j) (Z j) : ℂ))
    (hZ : ∀ j ∈ J, MemLp (Z j) 2 μ) (hWave : ∀ j ∈ J, MemLp (wave j) 2 μ)
    {dmin B Q δ : ℝ} (hd : ∀ j ∈ J, dmin ≤ d j) (hB : 0 ≤ B)
    (hVar : ∀ j ∈ J, (sqNorm μ (wave j)).toReal ≤ B ^ 2 * R ^ 2)
    (hQ₀ : 0 ≤ Q)
    (hQ : R ^ 2 * ∑ j ∈ J, ‖ouHeatPiece t K (d j) (fun l => c l j) 0 (t 1)‖ ^ 2 ≤ Q ^ 2)
    (hZero : ∀ j ∉ J, ouHeatPiece t K (d j) (fun l => c l j) 0 (t 0) = 0) :
    let a := fun j => ouHeatPiece t K (d j) (fun l => c l j) 0 (t 0)
    let W := fun z => ∑ j ∈ J, a j * wave j z
    let V := fun z => ∑ j ∈ J, a j / (responseCoeff μ (wave j) (Z j) : ℂ) * Z j z
    lpNorm (V - W) 2 μ ≤ δ →
    let Ini := fun w => (ouTorusHeatObservable Finset.univ K t d c F 0 (t 0, X w)).re
    Integrable Ini P ∧
      (∫ w, |Ini w| ∂P) ≤ δ + B * (Real.exp (-dmin * (t 1 - t 0)) * Q) := by
  intro a W V hVW Ini
  let S := fun z => ouTorusHeatObservable Finset.univ K t d c F 0 (t 0, z)
  have he (z : TorusField L) : S z = ∑ j ∈ J, a j * F j z := by
    refine (Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => ?_)).symm
    rw [hZero j hj, zero_mul]
  have hSae : S =ᵐ[μ] fun z => ∑ j ∈ J, a j * F j z := Eventually.of_forall he
  have hae : S =ᵐ[μ] V :=
    hSae.trans (ou_normalized_smooth_sum_ae μ J a F Z hF)
  have hV : MemLp V 2 μ := memLp_finsetSum _ fun j hj => (hZ j hj).const_mul _
  have hW : MemLp W 2 μ := memLp_finsetSum _ fun j hj => (hWave j hj).const_mul _
  have hS : MemLp S 2 μ := hV.ae_eq hae.symm
  have hWave' := ou_annular_wave_norm_le μ hShift J a hWave hB hVar
    (ou_initial_heat_budget J K t ht d hd c hQ) (mul_nonneg (Real.exp_pos _).le hQ₀)
  obtain ⟨hi, hI⟩ := ou_observation_abs_re_le hX hS
  have hL : lpNorm S 2 μ ≤ lpNorm (V - W) 2 μ + lpNorm W 2 μ := by
    rw [← toReal_eLpNorm, eLpNorm_congr_ae hae, toReal_eLpNorm]
    have h := lpNorm_add_le (hV.sub hW) (g := W) (by norm_num)
    simpa only [sub_add_cancel] using h
  exact ⟨hi, hI.trans (hL.trans (add_le_add hVW hWave'))⟩

end Phi44.Proofs
