module

public import SigmaModel.Statements.Cal.Tests
public import SigmaModel.Proofs.Stiff.GaussianFreeEnergy.Moments

/-!
# Polynomial moment bounds for CalTrace, P2:L5153–5157

A product of bounded total degree is dominated by a sum of one-site powers.
-/

public section

namespace SigmaModel.CalTrace

open MeasureTheory Cal
open scoped NNReal ENNReal

noncomputable section

variable {Ω E F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [NormedAddCommGroup F] {μ : Measure Ω} {n : ℕ}

/-- Taking an integer power of the norm multiplies the required moment order. -/
theorem norm_pow_moment {u : Ω → E} {d : ℕ} (hd : 0 < d) (p : ℝ≥0)
    (hu : MemLp u (↑(p * d) : ℝ≥0∞) μ) :
    MemLp (fun z => ‖u z‖ ^ d) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => ‖u z‖ ^ d) = euclidLp μ (p * d) u ^ d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he := eLpNorm_norm_rpow (p := (p : ℝ≥0∞)) u hu.aestronglyMeasurable hd'
  rw [show ENNReal.ofReal (d : ℝ) = (d : ℝ≥0∞) by simp,
    ← ENNReal.coe_natCast, ← ENNReal.coe_mul] at he
  simp only [Real.rpow_natCast, ENNReal.rpow_natCast] at he
  refine ⟨?_, ?_⟩
  · exact he.trans_lt (ENNReal.pow_lt_top hu.eLpNorm_lt_top)
  · simp only [euclidLp, he, ENNReal.toReal_pow]

/-- The polynomial envelope uses the same moment order as the power of the norm. -/
theorem norm_envelope_moment [IsProbabilityMeasure μ] {u : Ω → E} {d : ℕ} (hd : 0 < d)
    {p : ℝ≥0} (hp : 1 ≤ p) {K : ℝ}
    (hu : MemLp u (↑(p * d) : ℝ≥0∞) μ) (hLp : euclidLp μ (p * d) u ≤ K) :
    MemLp (fun z => (1 + ‖u z‖) ^ d) (p : ℝ≥0∞) μ ∧
      euclidLp μ p (fun z => (1 + ‖u z‖) ^ d) ≤ (1 + K) ^ d := by
  have hd₁ : (1 : ℝ≥0) ≤ d := by exact_mod_cast hd
  have hp' : 1 ≤ p * d := by simpa using one_le_mul_of_one_le_of_one_le hp hd₁
  have hnorm : eLpNorm (fun z => ‖u z‖) (↑(p * d) : ℝ≥0∞) μ =
      eLpNorm u (↑(p * d) : ℝ≥0∞) μ := eLpNorm_norm u hu.aestronglyMeasurable
  have hconst : MemLp (fun _ : Ω => (1 : ℝ)) (↑(p * d) : ℝ≥0∞) μ := memLp_const _
  have hv : MemLp (fun z => 1 + ‖u z‖) (↑(p * d) : ℝ≥0∞) μ := hconst.add hu.norm
  have hvLp : euclidLp μ (p * d) (fun z => 1 + ‖u z‖) ≤ 1 + K := by
    refine (GaussianFreeEnergy.euclidLp_add_le' hp' hconst hu.norm).trans ?_
    have hp₀ : (↑(p * d) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hp').ne'
    simp only [euclidLp, hnorm, eLpNorm_const _ hp₀ (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, enorm_one, ENNReal.toReal_one]
    exact add_le_add_right hLp 1
  obtain ⟨hm, he⟩ := norm_pow_moment hd p hv
  have h1 (z : Ω) : ‖(1 + ‖u z‖ : ℝ)‖ = 1 + ‖u z‖ := Real.norm_of_nonneg (by positivity)
  simp only [h1] at hm he
  exact ⟨hm, he.trans_le (pow_le_pow_left₀ ENNReal.toReal_nonneg hvLp _)⟩

/-- Transfer a moment bound through a pointwise norm majorant. -/
theorem moment_of_majorant {f : Ω → F} {g : Ω → ℝ} {p : ℝ≥0}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g (p : ℝ≥0∞) μ)
    (h : ∀ z, ‖f z‖ ≤ g z) :
    MemLp f (p : ℝ≥0∞) μ ∧ euclidLp μ p f ≤ euclidLp μ p g :=
  ⟨hg.mono' hf (ae_of_all _ h), ENNReal.toReal_mono hg.eLpNorm_ne_top
    (eLpNorm_mono_ae hf (ae_of_all _ fun z => (h z).trans (Real.le_norm_self _)))⟩

/-- A finite product with total degree at most d is bounded by a sum of
degree-d envelopes. -/
theorem prod_le_sum_pow {I : Type*} (S : Finset I) (hS : S.Nonempty)
    (v : I → ℝ) (hv : ∀ i ∈ S, 1 ≤ v i) (a : I → ℕ) {d : ℕ}
    (ha : ∑ i ∈ S, a i ≤ d) :
    (∏ i ∈ S, v i ^ a i) ≤ ∑ i ∈ S, v i ^ d := by
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image v hS
  calc
    (∏ i ∈ S, v i ^ a i) ≤ ∏ i ∈ S, v j ^ a i :=
      Finset.prod_le_prod₀ (fun i hi => pow_nonneg (zero_le_one.trans (hv i hi)) _)
        (fun i hi => pow_le_pow_left₀ (zero_le_one.trans (hv i hi)) (hmax i hi) _)
    _ = v j ^ (∑ i ∈ S, a i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ v j ^ d := pow_le_pow_right₀ (hv j hj) ha
    _ ≤ ∑ i ∈ S, v i ^ d :=
      Finset.single_le_sum (fun i hi => pow_nonneg (zero_le_one.trans (hv i hi)) _) hj

theorem abs_monomial_le (a : Fin n →₀ ℕ) (v : Amb n) :
    |monomialValue a v| ≤ (1 + ‖v‖) ^ monomialDegree a := by
  rw [monomialValue, monomialDegree, Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  simp only [abs_pow]
  refine Finset.prod_le_prod₀ (fun j _ => pow_nonneg (abs_nonneg _) _) fun j _ => ?_
  apply pow_le_pow_left₀ (abs_nonneg _)
  have hj := PiLp.norm_apply_le v j
  rw [Real.norm_eq_abs] at hj
  linarith

end
end SigmaModel.CalTrace
