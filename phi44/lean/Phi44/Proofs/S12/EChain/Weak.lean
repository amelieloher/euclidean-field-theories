module

public import Phi44.Proofs.S12.EChain.Cutoff
public import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The density divergence identity extends the one-step formula in (e.chain)
to distributional gradients, by testing with compactly supported cutoffs. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Phi44.Proofs.EChain

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- A smooth compactly supported real test satisfies the growth hypothesis in (e.gradient). -/
public theorem testExpGradient {a : (X → ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)
    (hc : HasCompactSupport a) : HasExpGradient a := by
  obtain ⟨K, hK⟩ := ((hc.fderiv ℝ).isCompact.image (ha.continuous_fderiv (by simp)).norm).bddAbove
  refine ⟨ha.differentiable (by simp), max 0 K, 0, fun z => ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  by_cases hz : fderiv ℝ a z = 0
  · rw [hz, norm_zero]
    exact le_max_left _ _
  · exact (hK (mem_image_of_mem _ (subset_tsupport _ hz))).trans (le_max_right _ _)

private theorem partial_mul {u v : (X → ℝ) → ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (i : X) (z : X → ℝ) :
    partialAt (fun x => u x * v x) i z = partialAt u i z * v z + u z * partialAt v i z := by
  change fderiv ℝ (u * v) z (Pi.single i 1) = _
  rw [((hu z).hasFDerivAt.mul (hv z).hasFDerivAt).fderiv]
  simp only [partialAt, add_apply, smul_apply, smul_eq_mul, add_comm, mul_comm]

omit [DecidableEq X] in
private theorem raw_integral {W : (X → ℝ) → ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hd : HasGibbsDensity W) (F : (X → ℝ) → E) :
    (∫ z, Real.exp (-W z) • F z) = (∫ z, Real.exp (-W z)) • ∫ z, F z ∂gibbsLaw W := by
  rw [gibbsLaw, integral_tilted, ← integral_smul]
  apply integral_congr_ae (ae_of_all _ fun z => ?_)
  rw [smul_smul]
  congr 1
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd.2.ne']

private theorem linkDivergence {W S : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W)
    (hd : HasGibbsDensity W) (hS : Continuous S) {J : (X → ℝ) → X → ℝ}
    (hJ : ∀ i, ContDiff ℝ ∞ fun z => J z i)
    (hTest : ∀ a : (X → ℝ) → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      (∫ z, S z * a z ∂gibbsLaw W) =
        ∫ z, ∑ i, J z i * partialAt a i z ∂gibbsLaw W) :
    (fun z => ∑ i, partialAt (fun w => Real.exp (-W w) * J w i) i z) =ᵐ[volume]
      fun z => -(Real.exp (-W z) * S z) := by
  let ρ (z : X → ℝ) := Real.exp (-W z)
  let A (i : X) (z : X → ℝ) := ρ z * J z i
  have hA (i : X) : ContDiff ℝ ∞ (A i) := hW.neg.exp.mul (hJ i)
  have hD (i : X) : Continuous (partialAt (A i) i) := (smoothPartial (hA i) i).continuous
  change (fun z => ∑ i, partialAt (A i) i z) =ᵐ[volume] fun z => -(ρ z * S z)
  refine ae_eq_of_integral_contDiff_smul_eq
    (continuous_finsetSum _ fun i _ => hD i).locallyIntegrable
    (hW.neg.exp.continuous.mul hS).neg.locallyIntegrable (fun a ha hac => ?_)
  have ha' (i : X) : Continuous (partialAt a i) := (smoothPartial ha i).continuous
  have h₁ (i : X) : Integrable (fun z => a z * partialAt (A i) i z) :=
    (ha.continuous.mul (hD i)).integrable_of_hasCompactSupport hac.mul_right
  have h₂ (i : X) : Integrable (fun z => partialAt a i z * A i z) :=
    ((ha' i).mul (hA i).continuous).integrable_of_hasCompactSupport (compactPartial hac i).mul_right
  have h₃ (i : X) : Integrable (fun z => a z * A i z) :=
    (ha.continuous.mul (hA i).continuous).integrable_of_hasCompactSupport hac.mul_right
  have hibp (i : X) : (∫ z, a z * partialAt (A i) i z) =
      -∫ z, partialAt a i z * A i z := by
    exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
      (μ := (volume : Measure (X → ℝ))) (B := ContinuousLinearMap.mul ℝ ℝ) (v := Pi.single i 1)
      (h₂ i) (h₁ i) (h₃ i) (fun z _ => ha.differentiable (by simp) z)
      (fun z _ => (hA i).differentiable (by simp) z)
  simp only [smul_eq_mul, Finset.mul_sum, mul_neg]
  rw [integral_finsetSum _ (fun i _ => h₁ i), integral_neg,
    Finset.sum_congr rfl (fun i _ => hibp i), Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => h₂ i)]
  apply congrArg Neg.neg
  have hℓ : (fun z => ∑ i, partialAt a i z * A i z) =
      fun z => ρ z • ∑ i, J z i * partialAt a i z := by
    funext z
    rw [smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp [A]; ring
  have hr : (fun z => a z * (ρ z * S z)) = fun z => ρ z • (S z * a z) := by
    funext z; simp only [smul_eq_mul]; ring
  rw [hℓ, hr, raw_integral (W := W) hd, raw_integral (W := W) hd, hTest a ha hac]

private theorem weakPair {ν : Measure (X → ℝ)}
    {F : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (hF : IsWeakGrad ν F G)
    (B : X → (X → ℝ) → ℝ) (hs : ∀ i, ContDiff ℝ ∞ (B i)) (hc : ∀ i, HasCompactSupport (B i)) :
    (∫ z, ∑ i, partialAt (B i) i z • F z) = -∫ z, ∑ i, B i z • G z i := by
  have hibp (i : X) := hF.2.2 (B i) (hs i) (hc i) i
  have h₁ (i : X) : Integrable (fun z => partialAt (B i) i z • F z) := by
    simpa only [Complex.real_smul, mul_comm] using (hibp i).1
  have h₂ (i : X) : Integrable (fun z => B i z • G z i) := by
    simpa only [Complex.real_smul, mul_comm] using (hibp i).2.1
  rw [integral_finsetSum _ (fun i _ => h₁ i), integral_finsetSum _ (fun i _ => h₂ i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simpa only [Complex.real_smul, mul_comm] using (hibp i).2.2

private theorem cutoffDivergence {W S : (X → ℝ) → ℝ}
    {J : (X → ℝ) → X → ℝ} (hA : ∀ i, ContDiff ℝ ∞ fun z => Real.exp (-W z) * J z i)
    (hdiv : (fun z => ∑ i, partialAt (fun w => Real.exp (-W w) * J w i) i z) =ᵐ[volume]
      fun z => -(Real.exp (-W z) * S z))
    (F : (X → ℝ) → ℂ) (n : ℕ) :
    (fun z => ∑ i, partialAt (fun w => cutoff n w * (Real.exp (-W w) * J w i)) i z • F z) =ᵐ[volume]
      fun z => Real.exp (-W z) • (-(cutoff n z • (S z • F z)) +
        ∑ i, partialAt (cutoff n) i z • (J z i • F z)) := by
  let ρ (z : X → ℝ) := Real.exp (-W z)
  let A (i : X) (z : X → ℝ) := ρ z * J z i
  let B (i : X) (z : X → ℝ) := cutoff n z * A i z
  let D (z : X → ℝ) := ∑ i, partialAt (A i) i z
  let P (z : X → ℝ) := S z • F z
  let R (z : X → ℝ) (i : X) := J z i • F z
  change D =ᵐ[volume] fun z => -(ρ z * S z) at hdiv
  change (fun z => ∑ i, partialAt (B i) i z • F z) =ᵐ[volume]
    fun z => ρ z • (-(cutoff n z • P z) + ∑ i, partialAt (cutoff n) i z • R z i)
  exact hdiv.mono fun z hz => by
    have hB' (i : X) : partialAt (B i) i z =
        partialAt (cutoff n) i z * A i z + cutoff n z * partialAt (A i) i z :=
      partial_mul ((cutoffSmooth n).differentiable (by simp)) ((hA i).differentiable (by simp)) i z
    have hD' : ∑ i, cutoff n z * partialAt (A i) i z = -(ρ z * (cutoff n z * S z)) := by
      rw [← Finset.mul_sum]
      change cutoff n z * D z = _
      rw [hz]
      ring
    simp only [hB', Finset.sum_add_distrib, add_smul, P, R,
      smul_add, smul_neg, Finset.smul_sum, smul_smul]
    rw [add_comm, ← Finset.sum_smul, hD', neg_smul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by dsimp only [A]; congr 1; ring

private theorem cutoffScoreRaw {W S : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W) (hd : HasGibbsDensity W)
    {J : (X → ℝ) → X → ℝ} (hJ : ∀ i, ContDiff ℝ ∞ fun z => J z i)
    (hdiv : (fun z => ∑ i, partialAt (fun w => Real.exp (-W w) * J w i) i z) =ᵐ[volume]
      fun z => -(Real.exp (-W z) * S z))
    {F : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (hF : IsWeakGrad (gibbsLaw W) F G)
    (n : ℕ) :
    (∫ z, -(cutoff n z • (S z • F z)) +
        ∑ i, partialAt (cutoff n) i z • (J z i • F z) ∂gibbsLaw W) =
      -∫ z, cutoff n z • (∑ i, J z i • G z i) ∂gibbsLaw W := by
  let μ := gibbsLaw W
  let ρ (z : X → ℝ) := Real.exp (-W z)
  let A (i : X) (z : X → ℝ) := ρ z * J z i
  have hA (i : X) : ContDiff ℝ ∞ (A i) := hW.neg.exp.mul (hJ i)
  let P (z : X → ℝ) := S z • F z
  let Q (z : X → ℝ) (i : X) := J z i • G z i
  let R (z : X → ℝ) (i : X) := J z i • F z
  let B (i : X) (z : X → ℝ) := cutoff n z * A i z
  have hsum := weakPair hF B (fun i => (cutoffSmooth n).mul (hA i))
    (fun _ => (cutoffCompact n).mul_right)
  have hleft := cutoffDivergence hA hdiv F n
  have hright : (fun z => ∑ i, B i z • G z i) = fun z => ρ z • (cutoff n z • ∑ i, Q z i) := by
    as_aux_lemma =>
      funext z
      simp only [Finset.smul_sum, B, Q, A, smul_smul]
      exact Finset.sum_congr rfl fun i _ => by congr 1; ring
  let A₁ (z : X → ℝ) := -(cutoff n z • P z) + ∑ i, partialAt (cutoff n) i z • R z i
  let A₂ (z : X → ℝ) := cutoff n z • ∑ i, Q z i
  have he₁ : (∫ z, ∑ i, partialAt (B i) i z • F z) =
      (∫ z, ρ z) • ∫ z, A₁ z ∂μ :=
    (integral_congr_ae hleft).trans (raw_integral hd A₁)
  have he₂ : (∫ z, ∑ i, B i z • G z i) =
      (∫ z, ρ z) • ∫ z, A₂ z ∂μ :=
    (congrArg (fun f : (X → ℝ) → ℂ => ∫ z, f z) hright).trans (raw_integral hd A₂)
  have he : (∫ z, A₁ z ∂μ) = -∫ z, A₂ z ∂μ := by
    as_aux_lemma =>
      apply smul_right_injective ℂ hd.2.ne'
      change (∫ z, ρ z) • (∫ z, A₁ z ∂μ) = (∫ z, ρ z) • (-∫ z, A₂ z ∂μ)
      rw [← he₁, smul_neg, ← he₂]
      exact hsum
  exact he

private theorem cutoffRearrange {μ : Measure (X → ℝ)}
    {P : (X → ℝ) → ℂ} {Q R : (X → ℝ) → X → ℂ}
    (hiP : Integrable P μ) (hiQ : ∀ i, Integrable (fun z => Q z i) μ)
    (hiR : ∀ i, Integrable (fun z => R z i) μ) (n : ℕ)
    (he : (∫ z, -(cutoff n z • P z) + ∑ i, partialAt (cutoff n) i z • R z i ∂μ) =
      -∫ z, cutoff n z • (∑ i, Q z i) ∂μ) :
    (∫ z, cutoff n z • P z ∂μ) =
      ∫ z, cutoff n z • (∑ i, Q z i) + ∑ i, partialAt (cutoff n) i z • R z i ∂μ := by
  obtain ⟨M, _, hM⟩ := cutoffDerivativeBound (X := X)
  have hi₁ : Integrable (fun z => cutoff n z • P z) μ :=
    hiP.bdd_smul 1 (cutoffSmooth n).continuous.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (cutoffRange n z).1]; exact (cutoffRange n z).2)
  have hi₂ : Integrable (fun z => ∑ i, partialAt (cutoff n) i z • R z i) μ :=
    integrable_finsetSum _ fun i _ => (hiR i).bdd_smul (M i)
      (smoothPartial (cutoffSmooth n) i).continuous.aestronglyMeasurable
      (ae_of_all _ fun z => hM n z i)
  have hi₃ : Integrable (fun z => cutoff n z • ∑ i, Q z i) μ :=
    (integrable_finsetSum _ fun i _ => hiQ i).bdd_smul 1 (cutoffSmooth n).continuous.aestronglyMeasurable
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (cutoffRange n z).1]; exact (cutoffRange n z).2)
  have hi₁n : Integrable (fun z => -(cutoff n z • P z)) μ := hi₁.neg
  rw [integral_add hi₁n hi₂, integral_neg] at he
  rw [integral_add hi₃ hi₂]
  linear_combination -he

private theorem cutoffLimit {μ : Measure (X → ℝ)} {P : (X → ℝ) → ℂ}
    {Q R : (X → ℝ) → X → ℂ}
    (hiP : Integrable P μ) (hiQ : ∀ i, Integrable (fun z => Q z i) μ)
    (hiR : ∀ i, Integrable (fun z => R z i) μ)
    (hc : ∀ n : ℕ, (∫ z, cutoff n z • P z ∂μ) =
      ∫ z, cutoff n z • (∑ i, Q z i) + ∑ i, partialAt (cutoff n) i z • R z i ∂μ) :
    (∫ z, P z ∂μ) = ∫ z, ∑ i, Q z i ∂μ := by
  have hlim {f : (X → ℝ) → ℂ} (hf : Integrable f μ) :
      Tendsto (fun n => ∫ z, cutoff n z • f z ∂μ) atTop (𝓝 (∫ z, f z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      (fun n => (cutoffSmooth n).continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      hf.norm (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cutoffRange n z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (cutoffRange n z).2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutoffEventuallyOne z] with n hn
      rw [hn z (Metric.mem_ball_self zero_lt_one), one_smul]
  obtain ⟨M, _, hM⟩ := cutoffDerivativeBound (X := X)
  have hlR (i : X) : Tendsto (fun n => ∫ z, partialAt (cutoff n) i z • R z i ∂μ) atTop (𝓝 0) := by
    rw [← show (∫ _ : X → ℝ, (0 : ℂ) ∂μ) = 0 from integral_zero _ _]
    refine tendsto_integral_of_dominated_convergence (fun z => M i * ‖R z i‖)
      (fun n => (smoothPartial (cutoffSmooth n) i).continuous.aestronglyMeasurable.smul
        (hiR i).aestronglyMeasurable)
      ((hiR i).norm.const_mul _) (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM n z i) (norm_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutoffDerivativeEventuallyZero z i] with n hn
      rw [hn, zero_smul]
  have hl := (hlim (integrable_finsetSum Finset.univ fun i _ => hiQ i)).add
    (tendsto_finsetSum Finset.univ fun i _ => hlR i)
  simp only [Finset.sum_const_zero, add_zero] at hl
  have hl' : Tendsto (fun n => ∫ z, cutoff n z • P z ∂μ) atTop
      (𝓝 (∫ z, ∑ i, Q z i ∂μ)) := by
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    change _ = (∫ z, cutoff n z • P z ∂μ)
    rw [hc n]
    have hR (i : X) : Integrable (fun z => partialAt (cutoff n) i z • R z i) μ :=
      (hiR i).bdd_smul (M i) (smoothPartial (cutoffSmooth n) i).continuous.aestronglyMeasurable
        (ae_of_all _ fun z => hM n z i)
    rw [integral_add _ (integrable_finsetSum _ fun i _ => hR i),
      integral_finsetSum _ (fun i _ => hR i)]
    exact (integrable_finsetSum _ fun i _ => hiQ i).bdd_smul 1
      (cutoffSmooth n).continuous.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (cutoffRange n z).1]; exact (cutoffRange n z).2)
  exact tendsto_nhds_unique (hlim hiP) hl'

omit [DecidableEq X] in
/-- A bounded continuous coefficient times square-integrable data is integrable. -/
public theorem bounded_smul_integrable {μ : Measure (X → ℝ)} [IsFiniteMeasure μ]
    {J : (X → ℝ) → ℝ} (hJ : Continuous J) {K : ℝ} (hB : ∀ z, |J z| ≤ K)
    {F : (X → ℝ) → ℂ} (hF : MemLp F 2 μ) : Integrable (fun z => J z • F z) μ :=
  (hF.integrable (by norm_num)).bdd_smul K hJ.aestronglyMeasurable (ae_of_all _ hB)

/-- A smooth bounded link column with the classical score identity also satisfies
the score identity against every function with a distributional gradient. -/
public theorem weakScore {W S : (X → ℝ) → ℝ} (hW : ContDiff ℝ ∞ W) (hd : HasGibbsDensity W)
    (hS : Continuous S) (hSL : MemLp S 2 (gibbsLaw W))
    {J : (X → ℝ) → X → ℝ} (hJ : ∀ i, ContDiff ℝ ∞ fun z => J z i)
    {K : ℝ} (hB : ∀ z i, |J z i| ≤ K)
    (hTest : ∀ a : (X → ℝ) → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a →
      (∫ z, S z * a z ∂gibbsLaw W) =
        ∫ z, ∑ i, J z i * partialAt a i z ∂gibbsLaw W)
    {F : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (hF : IsWeakGrad (gibbsLaw W) F G) :
    (∫ z, S z • F z ∂gibbsLaw W) =
      ∫ z, ∑ i, J z i • G z i ∂gibbsLaw W := by
  let μ := gibbsLaw W
  let : IsProbabilityMeasure (gibbsLaw W) := hd.isProbabilityMeasure
  let P (z : X → ℝ) := S z • F z
  let Q (z : X → ℝ) (i : X) := J z i • G z i
  let R (z : X → ℝ) (i : X) := J z i • F z
  have hiP : Integrable P μ := memLp_one_iff_integrable.mp (hSL.smul hF.1)
  have hiQ (i : X) : Integrable (fun z => Q z i) μ :=
    bounded_smul_integrable (hJ i).continuous (fun z => hB z i) (hF.2.1 i)
  have hiR (i : X) : Integrable (fun z => R z i) μ :=
    bounded_smul_integrable (hJ i).continuous (fun z => hB z i) hF.1
  have hdiv := linkDivergence hW hd hS hJ hTest
  have hcut (n : ℕ) : (∫ z, cutoff n z • P z ∂μ) =
      ∫ z, cutoff n z • (∑ i, Q z i) + ∑ i, partialAt (cutoff n) i z • R z i ∂μ :=
    cutoffRearrange (P := P) (Q := Q) (R := R) hiP hiQ hiR n
      (cutoffScoreRaw (S := S) (J := J) hW hd hJ hdiv hF n)
  exact cutoffLimit (P := P) (Q := Q) (R := R) hiP hiQ hiR hcut

omit [DecidableEq X] in
private theorem compact_smul_integrable {H ψ : (X → ℝ) → ℝ}
    (hd : HasGibbsDensity H) (hH : Continuous H) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    {f : (X → ℝ) → ℂ} (hf : MemLp f 2 (gibbsLaw H)) : Integrable (fun z => ψ z • f z) := by
  let ψ' (z : X → ℝ) := Real.exp (H z) * ψ z
  have hψ' : Continuous ψ' := hH.rexp.mul hψ
  have hc' : HasCompactSupport ψ' := hc.mul_left
  let : IsProbabilityMeasure (gibbsLaw H) := hd.isProbabilityMeasure
  have hL : MemLp ψ' 2 (gibbsLaw H) := hψ'.memLp_of_hasCompactSupport hc'
  have hi := (integrable_tilted_iff hd.1 _).mp (memLp_one_iff_integrable.mp (hL.smul hf))
  convert hi using 1
  funext z
  change ψ z • f z = Real.exp (-H z) • ((Real.exp (H z) * ψ z) • f z)
  rw [smul_smul]
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- A differentiable output with square-integrable partials has the asserted weak gradient. -/
public theorem classicalIsWeak {H : (X → ℝ) → ℝ} (hH : Continuous H) (hd : HasGibbsDensity H)
    {f : (X → ℝ) → ℂ} (hf : Differentiable ℝ f)
    (hfL : MemLp f 2 (gibbsLaw H)) (hvL : ∀ i, MemLp (partialAt f i) 2 (gibbsLaw H)) :
    IsWeakGrad (gibbsLaw H) f (classicalGrad f) := by
  refine ⟨hfL, hvL, fun ψ hψ hψc i => ?_⟩
  have hPf := compact_smul_integrable hd hH (smoothPartial hψ i).continuous (compactPartial hψc i) hfL
  have hPg := compact_smul_integrable hd hH hψ.continuous hψc (hvL i)
  have hP := compact_smul_integrable hd hH hψ.continuous hψc hfL
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (X → ℝ)))
    (B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).flip)
    (v := Pi.single i 1) hPg hPf hP (fun z _ => hf z) (fun z _ => hψ.differentiable (by simp) z)
  have he : (∫ z, partialAt ψ i z • f z) = -∫ z, ψ z • partialAt f i z := h
  simpa only [Complex.real_smul, mul_comm, classicalGrad] using And.intro hPf (And.intro hPg he)

end Phi44.Proofs.EChain
