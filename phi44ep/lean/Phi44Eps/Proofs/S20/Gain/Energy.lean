module

public import Phi44Eps.Statements.S20.GainStatements
public import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S20.Weights.Means
import Phi44Eps.Proofs.S20.Weights.Size
import Phi44Eps.Proofs.S20.Weights.Covariance
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Psi
import Phi44Eps.Proofs.S20.Identity.Tame
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Given
import Phi44Eps.Proofs.S20.Identity.Mean
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Energy of the truncated conditional mean

The estimate at paper line 9181 follows from the contraction of conditional
expectation in the square mean and the second admissibility bound (line 8745).
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LowerGainProof

open MovingWeights LowerIdentity

variable {S : StaticConstants} {G : GoodTorusConstants} {c C : ℝ} {B : LowerBlock} {R : ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}

private theorem sq_transfer (hB : Facts S G c C B R) (hch : B.IsChain φ H P)
    {f g : B.Fld → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable (fun k => f k ^ 2) (B.obsLaw (-1)))
    (he : P[fun ω => f (H (B.len (-1)) ω) | MeasurableSpace.comap (H (B.len 0)) inferInstance]
      =ᵐ[P] fun ω => g (H (B.len 0) ω)) :
    Integrable (fun k => g k ^ 2) (B.obsLaw 0) ∧
      ∫ k, g k ^ 2 ∂B.obsLaw 0 ≤ ∫ k, f k ^ 2 ∂B.obsLaw (-1) := by
  have hP := hch.isProbabilityMeasure
  have hm (t : ℝ) := hch.measurable_obs _ (mem_chainLengths hB t)
  have hl (t : ℝ) := map_obs hB.ε_pos hB.ε_le hB.param hB.r_pos hch t
  have hi' : Integrable (fun ω => f (H (B.len (-1)) ω) ^ 2) P := by
    rw [← hl] at hi
    exact (integrable_map_measure (hf.pow_const 2).aestronglyMeasurable (hm (-1)).aemeasurable).1 hi
  have hp := (memLp_two_iff_integrable_sq (hf.comp (hm (-1))).aestronglyMeasurable).2 hi'
  have hce := (hp.condExp (m := MeasurableSpace.comap (H (B.len 0)) inferInstance) (by norm_num)).integrable_sq
  have hg' := hce.congr (he.mono fun ω hω => congrArg (fun z : ℝ => z ^ 2) hω)
  refine ⟨?_, ?_⟩
  · rw [← hl]
    exact (integrable_map_measure (hg.pow_const 2).aestronglyMeasurable (hm 0).aemeasurable).2 hg'
  · rw [← hl 0, ← hl (-1), integral_map (hm 0).aemeasurable (hg.pow_const 2).aestronglyMeasurable,
      integral_map (hm (-1)).aemeasurable (hf.pow_const 2).aestronglyMeasurable]
    rw [← integral_congr_ae (he.mono fun ω hω => congrArg (fun z : ℝ => z ^ 2) hω)]
    have hi'' : Integrable (fun ω => ‖f (H (B.len (-1)) ω)‖ ^ (2 : ℝ)) P := by
      simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hi'
    simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      (integral_norm_condExp_rpow_le (m := MeasurableSpace.comap (H (B.len 0)) inferInstance) (by norm_num : (1 : ℝ) ≤ 2) hi'')

private theorem component_energy (hc : 0 < c) (hB : Facts S G c C B R) (hΞ : 2 ≤ B.Ξ)
    (hch : B.IsChain φ H P) {C₁ C₂ 𝒩 : ℝ} {F : B.Fld → ℝ}
    (hF : B.IsAdmissible C₁ C₂ (-1) F 𝒩) (x : TorusSite B.N) :
    (Integrable (fun k => B.w F k x ^ 2) (B.obsLaw 0) ∧
      ∫ k, B.w F k x ^ 2 ∂B.obsLaw 0 ≤ ∫ k, B.tilde (-1) F k x ^ 2 ∂B.obsLaw (-1)) ∧
    (Integrable (fun k => B.wbar F k x ^ 2) (B.obsLaw 0) ∧
      ∫ k, B.wbar F k x ^ 2 ∂B.obsLaw 0 ≤ ∫ k, B.tilde (-1) F k x ^ 2 ∂B.obsLaw (-1)) ∧
    (Integrable (fun k => (B.w F k x - B.wbar F k x) ^ 2) (B.obsLaw 0) ∧
      ∫ k, (B.w F k x - B.wbar F k x) ^ 2 ∂B.obsLaw 0 ≤
        B.Ξ⁻¹ * ∫ k, B.ρ (-1) k x * B.tilde (-1) F k x ^ 2 ∂B.obsLaw (-1)) ∧
    Integrable (fun k => B.ρ (-1) k x * B.tilde (-1) F k x ^ 2) (B.obsLaw (-1)) := by
  have hP := hch.isProbabilityMeasure
  have hprob := isProbabilityMeasure_obsLaw hB (-1)
  have hl := last_nonneg (B := B) hB.ε_pos
  let f : B.Fld → ℝ := fun k => B.tilde (-1) F k x
  let g : B.Fld → ℝ := fun k => bump (B.ρ (-1) k x / B.Ξ) * f k
  have hf : Measurable f := measurable_tilde hF.trial (-1) x
  have hg : Measurable g := measurable_cut hF.trial x
  have hi : Integrable (fun k => f k ^ 2) (B.obsLaw (-1)) :=
    integrable_sq_tilde hc hB ⟨le_rfl, by linarith⟩ hF.trial x
  have hcut (k : B.Fld) : g k ^ 2 ≤ f k ^ 2 := by
    exact sq_le_sq.2 (abs_cut_le F x k)
  have hgi : Integrable (fun k => g k ^ 2) (B.obsLaw (-1)) :=
    hi.mono' (hg.pow_const 2).aestronglyMeasurable (.of_forall fun k => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hcut k)
  have hm := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hi
  have hm' := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hgi
  have hd : Integrable (fun k => (f k - g k) ^ 2) (B.obsLaw (-1)) := (hm.sub hm').integrable_sq
  have hobs := hch.measurable_obs _ (mem_chainLengths hB (-1))
  have hlaw := map_obs hB.ε_pos hB.ε_le hB.param hB.r_pos hch (-1)
  have hf' : Integrable (fun ω => f (H (B.len (-1)) ω)) P := by
    have h := hm.integrable (by norm_num)
    rw [← hlaw] at h
    exact (integrable_map_measure hf.aestronglyMeasurable hobs.aemeasurable).1 h
  have hg' : Integrable (fun ω => g (H (B.len (-1)) ω)) P := by
    have h := hm'.integrable (by norm_num)
    rw [← hlaw] at h
    exact (integrable_map_measure hg.aestronglyMeasurable hobs.aemeasurable).1 h
  have hw := condExp_obs hB.ε_pos hB.ε_le hB.param hB.r_pos hch (s := -1) (t := 0) (by norm_num) hf hf'
  have hb := condExp_obs hB.ε_pos hB.ε_le hB.param hB.r_pos hch (s := -1) (t := 0) (by norm_num) hg hg'
  have hdce : P[fun ω => f (H (B.len (-1)) ω) - g (H (B.len (-1)) ω) | MeasurableSpace.comap (H (B.len 0)) inferInstance]
    =ᵐ[P] fun ω => B.w F (H (B.len 0) ω) x - B.wbar F (H (B.len 0) ω) x := by
    refine (condExp_sub hf' hg' _).trans ?_
    filter_upwards [hw, hb] with ω hω hω'
    exact congrArg₂ (· - ·) hω hω'
  have hwme : Measurable (fun k => B.w F k x) := measurable_back (-1) 0 hf
  have hbme : Measurable (fun k => B.wbar F k x) := measurable_back (-1) 0 hg
  obtain ⟨hw1, hw2⟩ := sq_transfer hB hch hf hwme hi hw
  obtain ⟨hb1, hb2⟩ := sq_transfer hB hch hg hbme hgi hb
  obtain ⟨hd1, hd2⟩ := sq_transfer hB hch (hf.sub hg) (hwme.sub hbme) hd hdce
  obtain ⟨A, m, hA, hgrowth⟩ := tilde_growth (isTame_of_isTrialFunction hF.trial) (-1) x
  have hf4 : Integrable (fun k => f k ^ 4) (B.obsLaw (-1)) := by
    refine integrable_obsLaw hB.param.1 _ _ _ (hf.pow_const 4) (C := A ^ 4) (m := m * 4) fun k => ?_
    rw [abs_pow, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgrowth k) 4
  obtain ⟨_, _, hsize⟩ := exists_size G hc (C := C) 2
  have hρ := (hsize S B R hB (-1) le_rfl (by linarith) x).2.1
  have hρLp := (memLp_two_iff_integrable_sq (measurable_rho B (-1) x).aestronglyMeasurable).2 hρ
  have hf2Lp : MemLp (fun k => f k ^ 2) 2 (B.obsLaw (-1)) :=
    (memLp_two_iff_integrable_sq (hf.pow_const 2).aestronglyMeasurable).2 (by simpa only [← pow_mul] using hf4)
  have hweighted : Integrable (fun k => B.ρ (-1) k x * f k ^ 2) (B.obsLaw (-1)) := hρLp.integrable_mul hf2Lp
  refine ⟨⟨hw1, hw2⟩, ⟨hb1, hb2.trans (integral_mono hgi hi hcut)⟩, ⟨hd1, hd2.trans ?_⟩, hweighted⟩
  rw [← integral_const_mul]
  refine integral_mono hd (hweighted.const_mul _) fun k => ?_
  have hpos : 0 < B.Ξ := by linarith
  have hρ0 := one_le_rho hB.r_pos (-1) k x
  by_cases hh : B.ρ (-1) k x / B.Ξ ≤ 1
  · have he := bump_of_le_one hh
    dsimp [g]
    rw [he, one_mul, sub_self, zero_pow two_ne_zero]
    positivity
  · have h1 : 1 ≤ B.Ξ⁻¹ * B.ρ (-1) k x := by
      rw [mul_comm, ← div_eq_mul_inv]
      exact le_of_lt (lt_of_not_ge hh)
    have h2 := bump_mem (B.ρ (-1) k x / B.Ξ)
    have he : f k - g k = (1 - bump (B.ρ (-1) k x / B.Ξ)) * f k := by dsimp [g]; ring
    change (f k - g k) ^ 2 ≤ B.Ξ⁻¹ * (B.ρ (-1) k x * f k ^ 2)
    rw [he, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((pow_le_one₀ (by linarith [h2.2]) (by linarith [h2.1])).trans h1) (sq_nonneg _)

/-- Jensen's inequality for both coefficients and their difference, line 9181. -/
theorem energies (hc : 0 < c) (hB : Facts S G c C B R) (hΞ : 2 ≤ B.Ξ)
    (hch : B.IsChain φ H P) {C₁ C₂ 𝒩 : ℝ} {F : B.Fld → ℝ}
    (hF : B.IsAdmissible C₁ C₂ (-1) F 𝒩) :
    Integrable (fun k => sqNorm (B.w F k)) (B.obsLaw 0) ∧
      ∫ k, sqNorm (B.w F k) ∂B.obsLaw 0 ≤ 𝒩 ∧
      ∫ k, sqNorm (B.wbar F k) ∂B.obsLaw 0 ≤ 𝒩 ∧
      Integrable (fun k => ∑ x, (B.w F k x - B.wbar F k x) ^ 2) (B.obsLaw 0) ∧
      ∫ k, ∑ x, (B.w F k x - B.wbar F k x) ^ 2 ∂B.obsLaw 0 ≤ B.Ξ⁻¹ * (C₁ * 𝒩) := by
  have h (x : TorusSite B.N) := component_energy hc hB hΞ hch hF x
  have hl := last_nonneg (B := B) hB.ε_pos
  have hi (x : TorusSite B.N) := integrable_sq_tilde hc hB ⟨le_rfl, by linarith⟩ hF.trial x
  refine ⟨integrable_finsetSum _ fun x _ => (h x).1.1, ?_, ?_,
    integrable_finsetSum _ fun x _ => (h x).2.2.1.1, ?_⟩
  · simp only [sqNorm, integral_finsetSum _ fun x _ => (h x).1.1]
    exact (sum_le_sum fun x _ => (h x).1.2).trans (by rw [← integral_finsetSum _ fun x _ => hi x]; exact hF.energy)
  · simp only [sqNorm, integral_finsetSum _ fun x _ => (h x).2.1.1]
    exact (sum_le_sum fun x _ => (h x).2.1.2).trans (by rw [← integral_finsetSum _ fun x _ => hi x]; exact hF.energy)
  · rw [integral_finsetSum _ fun x _ => (h x).2.2.1.1]
    refine (sum_le_sum fun x _ => (h x).2.2.1.2).trans ?_
    rw [← mul_sum, ← integral_finsetSum _ fun x _ => (h x).2.2.2]
    exact mul_le_mul_of_nonneg_left hF.weighted (by positivity)

end Phi44Eps.Proofs.LowerGainProof
