module

public import Phi44.Proofs.P1.OU.WhiteNoiseIsometry
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Finite sums and almost sure subsequences for white-noise tests
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace Phi44.Proofs

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω] {ν : Measure T} {P : Measure Ω}
  {ξ : (T → ℝ) → Ω → ℝ}

/-- Linearity on a finite family of square-integrable tests holds on one
full-measure event. -/
public theorem ou_white_noise_finset_sum (hξ : IsWhiteNoise ν ξ P) {ι : Type*}
    (s : Finset ι) (f : ι → T → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 ν) :
    ∀ᵐ ω ∂P, ξ (∑ i ∈ s, f i) ω = ∑ i ∈ s, ξ (f i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hh := hξ.linear (-1) 0 0 MemLp.zero MemLp.zero
      rw [smul_zero, zero_add] at hh
      simp only [Finset.sum_empty]
      filter_upwards [hh] with ω hω
      change ξ 0 ω = -1 * ξ 0 ω + ξ 0 ω at hω
      linarith
  | insert j s hj ih =>
      have hs : ∀ i ∈ s, MemLp (f i) 2 ν := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hh := hξ.linear 1 (f j) (∑ i ∈ s, f i) (hf j (Finset.mem_insert_self _ _))
        (memLp_finsetSum' s hs)
      rw [one_smul] at hh
      filter_upwards [hh, ih hs] with ω hω hsum
      simpa only [Finset.sum_insert hj, one_mul, hsum] using hω

/-- A deterministic L² convergence of the tests has a subsequence
with almost sure convergence of their white-noise evaluations. -/
public theorem ou_white_noise_ae_subsequence (hξ : IsWhiteNoise ν ξ P)
    (u : ℕ → T → ℝ) (f : T → ℝ) (hu : ∀ n, MemLp (u n) 2 ν) (hf : MemLp f 2 ν)
    (hlim : Tendsto (fun n => lpNorm (u n - f) 2 ν) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P,
      Tendsto (fun i => ξ (u (ns i)) ω) atTop (𝓝 (ξ f ω)) := by
  have he := (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp
    (ou_white_noise_L2_limit hξ u f hu hf hlim)
  have heq (n : ℕ) : ENNReal.ofReal (lpNorm (ξ (u n) - ξ f) 2 P) =
      eLpNorm (ξ (u n) - ξ f) 2 P :=
    ofReal_lpNorm ((ou_white_noise_energy hξ (hu n)).1.sub (ou_white_noise_energy hξ hf).1)
  simp only [Function.comp_def, heq, ENNReal.ofReal_zero] at he
  exact (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) he).exists_seq_tendsto_ae

end Phi44.Proofs
