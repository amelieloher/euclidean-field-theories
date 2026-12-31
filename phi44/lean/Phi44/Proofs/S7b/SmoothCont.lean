module

public import Phi44.Defs.S7b.TransportedForm
public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.S7b.Smooth
import Phi44.Proofs.S7b.SmoothCont.Conditional
import Phi44.Proofs.S7b.SmoothCont.Link
import Phi44.Proofs.S7b.SmoothCont.Observable
import Phi44.Proofs.S7b.SmoothCont.TiltIntegral
import Phi44.Proofs.S12.OneLink.Bounded
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Regularity of the form transported by e.transport, paper lines
1544–1547. The global exponential envelopes use uniform estimates on
the transfer matrices and exponential moments around the conditional modes. -/

open MeasureTheory
open scoped ContDiff Matrix

namespace Phi44.Proofs

open SmoothCont

private theorem finite_pair_bounds {Y : Type*} [Fintype Y] (K : Y → Y → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (i j : Y) : K i j ≤ ∑ u, ∑ v, K u v :=
  (Finset.single_le_sum (fun v _ => hK i v) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => hK u v) (Finset.mem_univ i))

private theorem transported_step_regular
    (hSmooth : TransferMatrix.SmoothInParameters.Stmt) (hGibbs : GibbsLaw.ExpMoments.Stmt)
    {b N : ℕ} [NeZero b] [NeZero N] {V : TorusField (b * N) → ℝ} {c : ℝ} (hc : 0 < c)
    (hV : HasBoundedHigherDerivs V) (hH : ∀ s, HessianGE c (conditionalPotential b V s))
    {J : TorusField N → TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite N) ℝ}
    (hJ : ∀ s, IsTransfer b V s (J s))
    {Q : TorusField (b * N) → Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ}
    (hQ : ∀ x x', Continuous (fun z => Q z x x'))
    {K a : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hQb : ∀ z x x', |Q z x x'| ≤ K * Real.exp (a * ‖z‖))
    (y y' : TorusSite N) :
    let F (s : TorusField N) (z : TorusField (b * N)) := ((J s z)ᵀ * Q z * J s z) y y'
    let f (s : TorusField N) := ((b : ℝ) ^ 2)⁻¹ * ∫ z, F s z ∂conditionalLaw b V s
    (∀ s, Integrable (F s) (conditionalLaw b V s)) ∧ ContDiff ℝ 1 f ∧
      ∃ M r : ℝ, 0 ≤ M ∧ 0 ≤ r ∧ ∀ s, |f s| + ‖fderiv ℝ f s‖ ≤ M * Real.exp (r * ‖s‖) := by
  dsimp only
  obtain ⟨hD, hJcd, B, C, hB, hC, hJb, hJd⟩ := conditional_link_bounds hSmooth hGibbs hc hV hH hJ
  obtain ⟨D, M, hM, hFc, hDc, hFd, hFb⟩ := observable_regular hJcd hB hC hK hJb hJd hQ hQb y y'
  let μ : Measure (TorusField (b * N)) := conditionalLaw b V 0
  let : IsProbabilityMeasure μ := (hD 0).isProbabilityMeasure
  have hexp (a : ℝ) : Integrable (fun z : TorusField (b * N) => Real.exp (a * ‖z‖)) μ :=
    (hGibbs (TorusSite (b * N)) (conditionalPotential b V 0) c hc
      (calcPotential_smooth V hV 0) (hH 0)).2.2 a
  have hL (s : TorusField N) :
      μ.tilted (fun z => conditionalTilt b N z s) = conditionalLaw b V s :=
    conditionalTilt_law b N hD s
  have hmoment := conditional_moments b N hGibbs hc hV hH
  have hmoment' (a : ℝ) (ha : 0 ≤ a) := hmoment a ha
  have ht := tilted_mean_regular (μ := μ) (conditionalTilt b N) hexp
    (fun a ha => by simpa only [hL] using hmoment' a ha) hFc hDc hFd hM ha hFb
  simp only [hL] at ht
  obtain ⟨hI, hf, Kr, r, hKr, hr, hfr⟩ := ht
  refine ⟨hI, contDiff_const.mul hf, ((b : ℝ) ^ 2)⁻¹ * Kr, r, by positivity, hr, fun s => ?_⟩
  let m := ((b : ℝ) ^ 2)⁻¹
  have hm : 0 ≤ m := by dsimp [m]; positivity
  change |m * _| + ‖fderiv ℝ (fun t => m * _) s‖ ≤ m * Kr * Real.exp (r * ‖s‖)
  rw [abs_mul, abs_of_nonneg hm, fderiv_const_mul (hf.differentiable (by norm_num) s),
    norm_smul, Real.norm_of_nonneg hm, ← mul_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hfr s) hm

/-- Backward induction for the transported form, with integrability at
each step of the recursion. -/
public theorem transportedFormRegular_of (h1 : TransferMatrix.SmoothInParameters.Stmt)
    (_h2 : TiltedMean.hasDerivWithinAt_family.Stmt) (h3 : GibbsLaw.ExpMoments.Stmt) :
    TransportedForm.Regular.Stmt := by
  classical
  intro b N _ _ n H J Q c hc hH hJ hQ
  have hDomain (d : ℕ) (hd : d < n) : StepDomain b (chainSide b N d) (H (d + 1)) := by
    refine (stepDomain_iff_hasGibbsDensity b (H (d + 1))).mpr fun s => ?_
    have hW := calcPotential_smooth _ (hH d hd).1 s
    exact (h3 (TorusSite (b * chainSide b N d)) _ c hc hW ((hH d hd).2 s)).1
  let P (d : ℕ) := ∃ K a : ℝ, 0 ≤ K ∧ 0 ≤ a ∧ ∀ x y, ContDiff ℝ 1 (fun s => Q d s x y) ∧
    ∀ s, |Q d s x y| + ‖fderiv ℝ (fun t => Q d t x y) s‖ ≤ K * Real.exp (a * ‖s‖)
  have hstep (d : ℕ) (hd : d < n) (hp : P (d + 1)) :
      P d ∧ ∀ (s : TorusField (chainSide b N d)) y y',
        Integrable (fun z : TorusField (b * chainSide b N d) =>
          ((J d s z)ᵀ * Q (d + 1) z * J d s z) y y') (conditionalLaw b (H (d + 1)) s) := by
    obtain ⟨K, a, hK, ha, hp⟩ := hp
    have hW := (hH d hd).1
    have hQb (z : TorusField (b * chainSide b N d)) (x x' : TorusSite (b * chainSide b N d)) :
        |Q (d + 1) z x x'| ≤ K * Real.exp (a * ‖z‖) :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans ((hp x x').2 z)
    have hreg (y y' : TorusSite (chainSide b N d)) := transported_step_regular h1 h3 hc
      hW (hH d hd).2 (hJ d hd) (fun x x' => (hp x x').1.continuous) hK ha hQb y y'
    refine ⟨?_, fun s y y' => (hreg y y').1 s⟩
    have hs (y y' : TorusSite (chainSide b N d)) :
        ContDiff ℝ 1 (fun s => Q d s y y') ∧
          ∃ M r : ℝ, 0 ≤ M ∧ 0 ≤ r ∧ ∀ s,
            |Q d s y y'| + ‖fderiv ℝ (fun t => Q d t y y') s‖ ≤ M * Real.exp (r * ‖s‖) := by
      have hh := (hreg y y').2
      simp_rw [hQ.step d hd _ y y']
      exact hh
    choose M r hM hr hb using fun y y' => (hs y y').2
    let M' := ∑ y, ∑ y', M y y'
    let r' := ∑ y, ∑ y', r y y'
    have hM' : 0 ≤ M' := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hM i j
    have hr' : 0 ≤ r' := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hr i j
    refine ⟨M', r', hM', hr', fun y y' => ⟨(hs y y').1, fun s => (hb y y' s).trans ?_⟩⟩
    exact mul_le_mul (finite_pair_bounds M hM y y')
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (finite_pair_bounds r hr y y') (norm_nonneg _)))
      (Real.exp_nonneg _) hM'
  have hBase : P n := by
    have he : Q n = fun _ => 1 := funext hQ.base
    refine ⟨1, 0, zero_le_one, le_rfl, fun x y => ?_⟩
    rw [he]
    refine ⟨contDiff_const, fun s => ?_⟩
    change |(1 : Matrix (TorusSite (chainSide b N n)) (TorusSite (chainSide b N n)) ℝ) x y| +
      ‖fderiv ℝ (fun _ : TorusField (chainSide b N n) =>
        (1 : Matrix (TorusSite (chainSide b N n)) (TorusSite (chainSide b N n)) ℝ) x y) s‖ ≤ _
    simp only [zero_mul, Real.exp_zero, mul_one]
    rw [Matrix.one_apply]
    split <;> norm_num
  have hAll (d : ℕ) (hd : d ≤ n) : P d :=
    Nat.decreasingInduction (motive := fun d _ => P d) (fun d hd hp => (hstep d hd hp).1) hBase hd
  refine ⟨hDomain, fun d hd => ?_, fun d hd => (hstep d hd (hAll (d + 1) hd)).2⟩
  obtain ⟨K, a, _, _, h⟩ := hAll d hd
  exact ⟨K, a, h⟩

end Phi44.Proofs
