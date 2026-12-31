module

public import Phi44.Proofs.S12.OneForm.Approximation
public import Phi44.Proofs.S12.OneForm.Cutoff
public import Phi44.Proofs.S12.OneForm.L2Calculus
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Tactic.Linarith

/-! On a common compact support, mollification also converges for Gibbs-weighted norms. -/

public section

open MeasureTheory Filter Set Metric
open scoped ENNReal Topology ContDiff Convolution Pointwise

namespace Phi44.Proofs.OneForm

variable {X : Type*} [Fintype X]

private theorem weightedSquare {H p : (X → ℝ) → ℝ} (hd : HasGibbsDensity H)
    {K : Set (X → ℝ)} {C : ℝ}
    (hK : ∀ z ∈ K, Real.exp (-H z) * p z ^ 2 ≤ C)
    (hp : Continuous p) {a : (X → ℝ) → ℂ} (ha : MemLp a 2 volume)
    (hsa : Function.support a ⊆ K) :
    MemLp (fun z => p z • a z) 2 (gibbsLaw H) ∧
      (∫ z, ‖p z • a z‖ ^ 2 ∂gibbsLaw H) ≤
        (C / (∫ z, Real.exp (-H z))) * ∫ z, ‖a z‖ ^ 2 := by
  let μ := gibbsLaw H
  let Z := ∫ z, Real.exp (-H z)
  let F := fun z => ‖p z • a z‖ ^ 2
  let B := fun z => C * ‖a z‖ ^ 2
  have hb : Integrable B volume := (integrableNormSq ha).const_mul C
  have hae : μ ≪ (volume : Measure (X → ℝ)) := tilted_absolutelyContinuous _ _
  have hm := hp.aestronglyMeasurable.smul ha.aestronglyMeasurable
  have he (z : X → ℝ) :
      Real.exp (-H z) * F z ≤ B z := by
    by_cases hz : a z = 0
    · simp [F, B, hz]
    · have h := mul_le_mul_of_nonneg_right (hK z (hsa hz)) (sq_nonneg ‖a z‖)
      simpa only [F, B, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc] using h
  have hi : Integrable (fun z => Real.exp (-H z) * F z) volume :=
    hb.mono' (hd.1.aestronglyMeasurable.mul (hm.norm.pow (2 : ℕ)))
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        exact he z)
  refine ⟨(memLp_two_iff_integrable_sq_norm (hm.mono_ac hae)).mpr
    ((integrable_tilted_iff hd.1 F).mpr hi), ?_⟩
  have ht := integral_mono hi hb he
  change (∫ z, F z ∂μ) ≤ _
  change (∫ z, F z ∂(volume : Measure (X → ℝ)).tilted (fun z => -H z)) ≤ _
  rw [integral_tilted]
  change (∫ z, (Real.exp (-H z) / Z) * F z) ≤ C / Z * _
  have heZ (x : ℝ) : x / Z = Z⁻¹ * x := by rw [div_eq_mul_inv, mul_comm]
  simp_rw [heZ, mul_assoc, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (by simpa only [B, integral_const_mul] using ht)
    (inv_nonneg.mpr hd.2.le)

theorem compactMollifyLimit {H p : (X → ℝ) → ℝ}
    (hH : Continuous H) (hd : HasGibbsDensity H) (hp : Continuous p)
    {a : (X → ℝ) → ℂ} (ha : MemLp a 2 volume) (hca : HasCompactSupport a) :
    let f := fun n z => p z • mollify ((mollifier n).normed volume) a z
    let g := fun z => p z • a z
    ∃ (hf : ∀ n, MemLp (f n) 2 (gibbsLaw H)) (hg : MemLp g 2 (gibbsLaw H)),
      Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  dsimp only
  let E := X → ℝ
  let K := tsupport a ∪ (closedBall (0 : E) 1 + tsupport a)
  have hc : IsCompact K := hca.isCompact.union ((isCompact_closedBall _ _).add hca.isCompact)
  have haK : Function.support a ⊆ K := subset_tsupport a |>.trans subset_union_left
  let aN := fun n => mollify ((mollifier n).normed volume) a
  have hNK (n : ℕ) : Function.support (aN n) ⊆ K := by
    have hr : (mollifier (X := X) n).rOut ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have hb : Function.support ((mollifier (X := X) n).normed volume) ⊆ closedBall (0 : E) 1 := by
      rw [ContDiffBump.support_normed_eq]
      exact ball_subset_closedBall.trans (closedBall_subset_closedBall hr)
    exact (support_convolution_subset _).trans
      ((add_subset_add hb (subset_tsupport a)).trans subset_union_right)
  have hdiff (n : ℕ) : Function.support (fun z => aN n z - a z) ⊆ K := by
    intro z hz
    by_contra hn
    have h₁ : aN n z = 0 := by
      by_contra h
      exact hn (hNK n h)
    have h₂ : a z = 0 := by
      by_contra h
      exact hn (haK h)
    exact hz (sub_eq_zero.mpr (h₁.trans h₂.symm))
  let W := fun z => Real.exp (-H z) * p z ^ 2
  obtain ⟨C, hC⟩ := (hc.image (hH.neg.rexp.mul (hp.pow 2))).bddAbove
  have hbound (z : E) (hz : z ∈ K) : W z ≤ max 0 C :=
    (hC (mem_image_of_mem W hz)).trans (le_max_right _ _)
  have hN (n : ℕ) : MemLp (aN n) 2 volume := (mollifyContract (mollifier n) ha).1
  have hpN (n : ℕ) := (weightedSquare hd hbound hp (hN n) (hNK n)).1
  have hpa := (weightedSquare hd hbound hp ha haK).1
  refine ⟨hpN, hpa, tendstoLpOfIntegralSq hpN hpa ?_⟩
  apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
  · intro n
    simp_rw [← smul_sub]
    exact (weightedSquare hd hbound hp ((hN n).sub ha) (hdiff n)).2
  · have ht := (mollifyL2 ha).const_mul
      (max 0 C / (∫ z, Real.exp (-H z)))
    simpa only [aN, Pi.sub_apply, mul_zero] using ht

omit [Fintype X] in
private theorem boundedScalarMul {μ : Measure (X → ℝ)} {a : (X → ℝ) → ℂ}
    (ha : MemLp a 2 μ) {p : (X → ℝ) → ℝ} {M : ℝ}
    (hp : AEStronglyMeasurable p μ) (hM : ∀ z, |p z| ≤ M) :
    MemLp (fun z => p z • a z) 2 μ := by
  refine ha.of_le_mul (c := M) (hp.smul ha.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)

omit [Fintype X] in
/-- A uniformly bounded family of scalar multipliers that converges pointwise acts
strongly on each L² function. -/
private theorem boundedScalarLimit {μ : Measure (X → ℝ)} {a : (X → ℝ) → ℂ}
    (ha : MemLp a 2 μ) {p : ℕ → (X → ℝ) → ℝ} {c : ℝ} {M : ℝ}
    (hp : ∀ n, AEStronglyMeasurable (p n) μ) (hM : ∀ n z, |p n z| ≤ M)
    (ht : ∀ z, Tendsto (fun n => p n z) atTop (𝓝 c)) :
    Tendsto (fun n => (boundedScalarMul ha (hp n) (hM n)).toLp (fun z => p n z • a z))
      atTop (𝓝 ((ha.const_smul c).toLp (fun z => c • a z))) := by
  refine tendstoLpOfDominated _ _ ((integrableNormSq ha).const_mul ((M + |c|) ^ 2))
    (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z =>
      (ht z).smul (tendsto_const_nhds (x := a z)))
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left (hM n z) _)) 2)
    (sq_nonneg _)

theorem cutoffL2 {μ : Measure (X → ℝ)} {a : (X → ℝ) → ℂ} (ha : MemLp a 2 μ) :
    Tendsto (fun n => (compactMultiplierMemLp ha (cutoffSmooth n).continuous
        (cutoffCompact n)).toLp (fun z => cutoff n z • a z))
      atTop (𝓝 (ha.toLp a)) := by
  have h := boundedScalarLimit ha (p := fun n => cutoff n) (c := 1) (M := 1)
    (fun n => (cutoffSmooth n).continuous.aestronglyMeasurable)
    (fun n z => by rw [abs_of_nonneg (cutoffRange n z).1]; exact (cutoffRange n z).2)
    (fun z => tendsto_const_nhds.congr' ((cutoffEventuallyOne z).mono fun n hn =>
      (hn z (mem_ball_self zero_lt_one)).symm))
  simpa only [one_smul] using h

variable [DecidableEq X]

theorem cutoffDerivativeL2 {μ : Measure (X → ℝ)} {a : (X → ℝ) → ℂ}
    (ha : MemLp a 2 μ) (i : X) :
    Tendsto (fun n => (compactMultiplierMemLp ha (smoothPartial (cutoffSmooth n) i).continuous
        (compactPartial (cutoffCompact n) i)).toLp (fun z => partialAt (cutoff n) i z • a z))
      atTop (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := cutoffDerivativeBound (X := X)
  have h := boundedScalarLimit ha (p := fun n => partialAt (cutoff n) i) (c := 0) (M := B i)
    (fun n => (smoothPartial (cutoffSmooth n) i).continuous.aestronglyMeasurable)
    (fun n z => hB n z i)
    (fun z => tendsto_const_nhds.congr' ((cutoffDerivativeEventuallyZero z i).mono fun _ hn => hn.symm))
  simp only [zero_smul] at h
  change Tendsto _ atTop (𝓝 ((MemLp.zero : MemLp (0 : (X → ℝ) → ℂ) 2 μ).toLp 0)) at h
  rw [MemLp.toLp_zero] at h
  exact h

end Phi44.Proofs.OneForm
