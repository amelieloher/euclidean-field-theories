module

public import Phi44.Proofs.S12.EChain.Tilt
public import Phi44.Proofs.S12.EChain.Weak
public import Phi44.Proofs.S12.EChain.Marginal
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! One-step transfer of a square-integrable distributional gradient
through a linear-tilt posterior, as used in (e.chain). -/

open MeasureTheory
open scoped ENNReal ContDiff

namespace Phi44.Proofs.EChain

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq X] in
private theorem linear_score_memLp {μ : Measure (X → ℝ)} [IsProbabilityMeasure μ]
    (hExp : Integrable (fun z => Real.exp (2 * ‖z‖)) μ) (L : (X → ℝ) →L[ℝ] ℝ) :
    MemLp (fun z => L z - ∫ w, L w ∂μ) 2 μ := by
  have he : MemLp (fun z : X → ℝ => Real.exp ‖z‖) 2 μ := by
    refine (memLp_two_iff_integrable_sq_norm
      (continuous_norm.rexp.aestronglyMeasurable)).2 ?_
    convert hExp using 1
    funext z
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, pow_two, ← Real.exp_add, two_mul]
  have hL : MemLp L 2 μ :=
    (he.const_mul ‖L‖).mono' L.continuous.aestronglyMeasurable (ae_of_all _ fun z =>
      (L.le_opNorm z).trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (norm_nonneg _)))
  exact hL.sub (memLp_const _)

omit [DecidableEq X] in
private theorem partial_bound {ν : Measure (X → ℝ)} {μ : Measure (Y → ℝ)}
    {κ : (Y → ℝ) → Measure (X → ℝ)} (hκ : Measurable κ) (hm : μ.bind κ = ν)
    (hp : ∀ s, IsProbabilityMeasure (κ s))
    (hdom : ∀ s, ∃ K : ℝ≥0∞, K < ⊤ ∧ κ s ≤ K • ν)
    {G : (X → ℝ) → X → ℂ} (hG : ∀ x, MemLp (fun z => G z x) 2 ν)
    {J : (Y → ℝ) → (X → ℝ) → X → Y → ℝ} {K : ℝ}
    (hB : ∀ s z x y, |J s z x y| ≤ K)
    {f : (Y → ℝ) → ℂ} (heq : ∀ s y,
      partialAt f y s = ∫ z, ∑ x, J s z x y • G z x ∂κ s)
    (y : Y) :
    MemLp (partialAt f y) 2 μ := by
  let A (z : X → ℝ) := K * ∑ x, ‖G z x‖
  have hA : MemLp A 2 ν :=
    (memLp_finsetSum Finset.univ fun x _ => (hG x).norm).const_mul K
  have hT := kernelContraction hκ hm hp hdom hA
  refine hT.mono'
    (measurable_fderiv_apply_const (𝕜 := ℝ) f (Pi.single y 1)).aestronglyMeasurable
    (ae_of_all _ fun s => ?_)
  rw [heq]
  obtain ⟨C, hC, hle⟩ := hdom s
  let : IsProbabilityMeasure (κ s) := hp s
  apply norm_integral_le_of_norm_le ((hA.of_measure_le_smul hC.ne hle).integrable (by norm_num))
  apply ae_of_all
  intro z
  refine (norm_sum_le _ _).trans ?_
  change _ ≤ K * ∑ x, ‖G z x‖
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun x _ => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB s z x y) (norm_nonneg _)

/-- The formula at every field, including for weak data, follows by
differentiating the linear tilt and testing the divergence of its link. -/
private theorem derivativeAtFields
    {ν : Measure (X → ℝ)} {W : (Y → ℝ) → (X → ℝ) → ℝ}
    (hW : ∀ s, ContDiff ℝ ∞ (W s)) (hd : ∀ s, HasGibbsDensity (W s))
    (L : (X → ℝ) →L[ℝ] ((Y → ℝ) →L[ℝ] ℝ))
    (ht : ∀ s, (gibbsLaw (W 0)).tilted (fun z => L z s) = gibbsLaw (W s))
    (hExp : ∀ s a, Integrable (fun z => Real.exp (a * ‖z‖)) (gibbsLaw (W s)))
    (hdom : ∀ s, ∃ K : ℝ≥0∞, K < ⊤ ∧ gibbsLaw (W s) ≤ K • ν)
    {J : (Y → ℝ) → (X → ℝ) → X → Y → ℝ} {K : ℝ}
    (hJ : ∀ s x y, ContDiff ℝ ∞ fun z => J s z x y)
    (hB : ∀ s z x y, |J s z x y| ≤ K)
    (hClass : ∀ a : (X → ℝ) → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → ∀ s y,
      partialAt (fun t => ∫ z, a z ∂gibbsLaw (W t)) y s =
        ∫ z, ∑ x, J s z x y * partialAt a x z ∂gibbsLaw (W s))
    {F : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (hFG : IsWeakGrad ν F G) :
    Differentiable ℝ (fun s => ∫ z, F z ∂gibbsLaw (W s)) ∧ ∀ s y,
      partialAt (fun t => ∫ z, F z ∂gibbsLaw (W t)) y s =
        ∫ z, ∑ x, J s z x y • G z x ∂gibbsLaw (W s) := by
  let κ (s : Y → ℝ) := gibbsLaw (W s)
  let : IsProbabilityMeasure (κ 0) := (hd 0).isProbabilityMeasure
  have hLp {a : (X → ℝ) → ℂ}
      (ha : MemLp a 2 ν) (s : Y → ℝ) : MemLp a 2 (κ s) := by
    obtain ⟨C, hC, hle⟩ := hdom s
    exact ha.of_measure_le_smul hC.ne hle
  obtain ⟨hf, hp⟩ := tiltGradientL2 (hExp 0) L (hLp hFG.1 0)
  simp only [ht] at hf hp
  refine ⟨hf, fun s y => ?_⟩
  let : IsProbabilityMeasure (κ s) := (hd s).isProbabilityMeasure
  let B : (X → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (Pi.single y 1)).comp L
  let S (z : X → ℝ) := B z - ∫ w, B w ∂κ s
  have hTest (a : (X → ℝ) → ℝ) (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
      (∫ z, S z * a z ∂κ s) = ∫ z, ∑ x, J s z x y * partialAt a x z ∂κ s := by
    have ha₂ : MemLp a 2 (κ 0) := ha.continuous.memLp_of_hasCompactSupport hc
    have h := (tiltGradientL2 (hExp 0) L ha₂).2 s y
    simp only [ht, smul_eq_mul] at h
    exact h.symm.trans (hClass a ha hc s y)
  have he := weakScore (hW s) (hd s) (B.continuous.sub continuous_const)
    (linear_score_memLp (hExp s 2) B) (fun x => hJ s x y) (fun z x => hB s z x y) hTest
    (⟨hLp hFG.1 s, fun x => hLp (hFG.2.1 x) s, hFG.2.2⟩ : IsWeakGrad (κ s) F G)
  exact (hp s y).trans he

/-- One step preserves the Sobolev graph and gives the classical transfer
formula at every observation. -/
public theorem weakPosteriorStep
    {ν : Measure (X → ℝ)} {H : (Y → ℝ) → ℝ} (hH : Continuous H) (hdH : HasGibbsDensity H)
    {W : (Y → ℝ) → (X → ℝ) → ℝ}
    (hW : ∀ s, ContDiff ℝ ∞ (W s)) (hd : ∀ s, HasGibbsDensity (W s))
    (L : (X → ℝ) →L[ℝ] ((Y → ℝ) →L[ℝ] ℝ))
    (ht : ∀ s, (gibbsLaw (W 0)).tilted (fun z => L z s) = gibbsLaw (W s))
    (hExp : ∀ s a, Integrable (fun z => Real.exp (a * ‖z‖)) (gibbsLaw (W s)))
    (hκ : Measurable (fun s => gibbsLaw (W s))) (hm : (gibbsLaw H).bind (fun s => gibbsLaw (W s)) = ν)
    (hdom : ∀ s, ∃ K : ℝ≥0∞, K < ⊤ ∧ gibbsLaw (W s) ≤ K • ν)
    {J : (Y → ℝ) → (X → ℝ) → X → Y → ℝ} {K : ℝ}
    (hJ : ∀ s x y, ContDiff ℝ ∞ fun z => J s z x y)
    (hB : ∀ s z x y, |J s z x y| ≤ K)
    (hClass : ∀ a : (X → ℝ) → ℝ, ContDiff ℝ ∞ a → HasCompactSupport a → ∀ s y,
      partialAt (fun t => ∫ z, a z ∂gibbsLaw (W t)) y s =
        ∫ z, ∑ x, J s z x y * partialAt a x z ∂gibbsLaw (W s))
    {F : (X → ℝ) → ℂ} {G : (X → ℝ) → X → ℂ} (hFG : IsWeakGrad ν F G) :
    let T (s : Y → ℝ) := ∫ z, F z ∂gibbsLaw (W s)
    let U (s : Y → ℝ) (y : Y) := ∫ z, ∑ x, (J s z x y : ℂ) * G z x ∂gibbsLaw (W s)
    Differentiable ℝ T ∧ IsWeakGrad (gibbsLaw H) T U ∧ ∀ s y, classicalGrad T s y = U s y := by
  intro T U
  have hProb (s : Y → ℝ) := (hd s).isProbabilityMeasure
  obtain ⟨hDiff, hEq⟩ := derivativeAtFields hW hd L ht hExp hdom hJ hB hClass hFG
  have hF := kernelContraction hκ hm hProb hdom hFG.1
  have hG := partial_bound hκ hm hProb hdom hFG.2.1 hB hEq
  have he : classicalGrad T = U := by
    funext s y
    simpa only [classicalGrad, U, Complex.real_smul] using hEq s y
  refine ⟨hDiff, ?_, ?_⟩
  · rw [← he]
    exact classicalIsWeak hH hdH hDiff hF hG
  · exact fun s y => congrFun (congrFun he s) y

end Phi44.Proofs.EChain
