module

public import Phi44.Proofs.S8b.Odd.Gradient
public import Phi44.Proofs.S8b.Odd.Variance
public import Phi44.Proofs.S8b.Odd.Quotient
public import Phi44.Proofs.S8b.Subgauss.Curvature
import Phi44.Proofs.S8b.Subgauss.LevelStep
import Phi44.Proofs.S8b.Exports.ProjectionBounds
import Phi44.Proofs.S1314.TwoGrad.BackwardNorm
import Phi44.Proofs.S7b.HsBl.ExpGradient
import Phi44.Proofs.S7b.Gibbs.Moments

/-! Conditional Brascamp–Lieb and the terminal estimate of Lemma 8.20
(paper lines 2569–2571 and 2582). -/

open MeasureTheory
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs.Odd

variable {b Q M : ℕ} [NeZero b] [NeZero Q]

private theorem conditional_step_law (mass g : ℝ) (m : ℕ) (hm : m + 1 ≤ M)
    (y : TorusField (levelSide Q b M (m + 1))) :
    (depthChain b Q M mass g).stepLaw (m + 1) hm y =
      (conditionalLaw b (stepEnergy b Q M mass g m) y).map
        (castField (levelSide_succ Q b M m hm).symm) := by
  let C := depthChain b Q M mass g
  have he : C.stepEnergy m (Nat.lt_of_succ_le hm) = stepEnergy b Q M mass g m := by
    rw [stepEnergy_eq _ _ _ _ _ _ hm]
    funext x
    have hh {n n' : ℕ} (h : n = n') (f : TorusField n → ℝ) (x : TorusField n') :
        f (castField h.symm x) = transportEnergy h f x := by subst n'; rfl
    exact hh _ _ _
  change (conditionalLaw b (C.stepEnergy m (Nat.lt_of_succ_le hm)) y).map _ = _
  rw [he]
  rfl

private theorem cast_measurable {N N' : ℕ} (e : N = N') :
    Measurable (castField e : TorusField N → TorusField N') := by
  subst N'
  exact measurable_id

private theorem cast_transportFun {N N' : ℕ} (e : N = N') (F : TorusField N → ℂ) :
    F ∘ castField e.symm = transportFun e F := by
  subst N'
  rfl

/-- Identify the one-step conditional expectation with the formula in
Lemma 8.21, after transporting the native fine side. -/
public theorem chain_condExpStep (mass g : ℝ) (m : ℕ) (hm : m + 1 ≤ M)
    (F : TorusField (levelSide Q b M m) → ℂ) (hF : Measurable F) :
    (depthChain b Q M mass g).condExpUp (m + 1) 1 (by change m + 1 + 1 ≤ M + 1; omega) F =
      condExpStep b (stepEnergy b Q M mass g m) (transportFun (levelSide_succ Q b M m hm) F) := by
  funext y
  change TorusField (levelSide Q b M (m + 1)) at y
  let e := levelSide_succ Q b M m hm
  let κ := conditionalLaw b (stepEnergy b Q M mass g m) y
  calc
    _ = ∫ x : TorusField (levelSide Q b M m), F x ∂κ.map (castField e.symm) :=
      congrArg (fun ν : Measure (TorusField (levelSide Q b M m)) => ∫ x, F x ∂ν)
        (conditional_step_law mass g m hm y)
    _ = _ := ?_
  rw [integral_map (cast_measurable _).aemeasurable hF.aestronglyMeasurable]
  change (∫ x, (F ∘ castField (levelSide_succ Q b M m hm).symm) x
    ∂conditionalLaw b (stepEnergy b Q M mass g m) y) = _
  rw [cast_transportFun]
  rfl

private theorem component_gradient_memLp {N : ℕ} [NeZero N] {μ : Measure (TorusField N)}
    {F : TorusField N → ℂ} (hF : Differentiable ℝ F)
    (hRe : HasExpGradient (Complex.reCLM ∘ F)) (hIm : HasExpGradient (Complex.imCLM ∘ F))
    (hExp : ∀ a : ℝ, Integrable (fun φ => Real.exp (a * ‖φ‖)) μ) (x : TorusSite N) :
    MemLp (partialAt F x) 2 μ := by
  have h (L : ℂ →L[ℝ] ℝ) :
      sitePartial x (L ∘ F) = L ∘ partialAt F x := by
    funext φ
    unfold sitePartial partialAt
    rw [(L.hasFDerivAt.comp φ (hF φ).hasFDerivAt).fderiv]
    rfl
  apply memLp_re_im_iff.mp
  constructor
  · change MemLp (Complex.reCLM ∘ partialAt F x) 2 μ
    rw [← h Complex.reCLM]
    exact (HsBl.expGradient_memLp hExp hRe).2 x
  · change MemLp (Complex.imCLM ∘ partialAt F x) 2 μ
    rw [← h Complex.imCLM]
    exact (HsBl.expGradient_memLp hExp hIm).2 x

private theorem posterior_two_integrals {N N' : ℕ} [NeZero N] [NeZero N']
    (e : N = N') (κ : Measure (TorusField N')) (F : TorusField N → ℂ) :
    let ν := κ.map (castField e.symm)
    (∫⁻ x, ‖F x - ∫ z, F z ∂ν‖ₑ ^ 2 ∂ν) =
      sqNorm κ (fun x => transportFun e F x - ∫ z, transportFun e F z ∂κ) ∧
    (∫⁻ x, ∑ i, ‖classicalGrad F x i‖ₑ ^ 2 ∂ν) =
      sqNormField κ (classicalGrad (transportFun e F)) := by
  subst N'
  change _ ∧ _
  rw [show (castField (rfl : N = N).symm) = id from rfl, Measure.map_id]
  exact ⟨rfl, rfl⟩

/-- Brascamp–Lieb in the block posterior for each coarse field. -/
public theorem posterior_pointwise (hBL : BrascampLieb.Stmt)
    {mass g : ℝ} (m : ℕ) (hm : m + 1 ≤ M) {c : ℝ} (hc : 0 < c)
    {F : TorusField (levelSide Q b M m) → ℂ} (hF : Differentiable ℝ F)
    (hV : ContDiff ℝ 2 (stepEnergy b Q M mass g m))
    (y : TorusField (levelSide Q b M (m + 1)))
    (hH : HessianGE c (conditionalPotential b (stepEnergy b Q M mass g m) y))
    (hRe : HasExpGradient (Complex.reCLM ∘ transportFun (levelSide_succ Q b M m hm) F))
    (hIm : HasExpGradient (Complex.imCLM ∘ transportFun (levelSide_succ Q b M m hm) F)) :
    let C := depthChain b Q M mass g
    let h : m + 1 + 1 ≤ M + 1 := Nat.succ_le_succ hm
    C.condVarUp (m + 1) 1 h F y ≤
      ENNReal.ofReal c⁻¹ * C.condSqUp (m + 1) 1 h (fun x => ∑ i, ‖classicalGrad F x i‖ₑ ^ 2) y := by
  intro C h
  let e := levelSide_succ Q b M m hm
  let f := transportFun e F
  let V := stepEnergy b Q M mass g m
  have hSmooth : Differentiable ℝ f := by
    have ht {N N' : ℕ} (e : N = N') (G : TorusField N → ℂ) (h : Differentiable ℝ G) :
        Differentiable ℝ (transportFun e G) := by subst N'; exact h
    exact ht e F hF
  have hW : ContDiff ℝ 2 (conditionalPotential b V y) := by
    unfold conditionalPotential Matrix.mulVec dotProduct
    fun_prop
  have hexp := (gibbsLawExpMoments _ _ _ hc hW hH).2.2
  have hgrad := component_gradient_memLp hSmooth hRe hIm hexp
  have hbl := (centered_sq_le_gradient hBL hc hW hH hSmooth hRe hIm hgrad).2
  have hstep : C.stepLawUp (m + 1) 1 h y = C.stepLaw (m + 1) hm y := by
    change ((C.stepLaw (m + 1) hm y).bind Measure.dirac) = _
    exact Measure.bind_dirac
  change (∫⁻ x, ‖F x - ∫ z, F z ∂C.stepLawUp (m + 1) 1 h y‖ₑ ^ 2
    ∂C.stepLawUp (m + 1) 1 h y) ≤ _
  rw [hstep]
  change (∫⁻ x : TorusField (levelSide Q b M m), ‖F x - ∫ z, F z ∂C.stepLaw (m + 1) hm y‖ₑ ^ 2
    ∂C.stepLaw (m + 1) hm y) ≤
    ENNReal.ofReal c⁻¹ * ∫⁻ x : TorusField (levelSide Q b M m), ∑ i, ‖classicalGrad F x i‖ₑ ^ 2
      ∂C.stepLaw (m + 1) hm y
  have hmap := conditional_step_law mass g m hm y
  change C.stepLaw (m + 1) hm y = (conditionalLaw b V y).map (castField e.symm) at hmap
  rw [hmap]
  have hcast := posterior_two_integrals e (conditionalLaw b V y) F
  exact hcast.1.trans_le (hbl.trans_eq (congrArg (ENNReal.ofReal c⁻¹ * ·) hcast.2.symm))

/-- Integrate a pointwise posterior variance bound using the backward marginal. -/
public theorem integrate_posterior (hCons : ChainConsistency.Stmt)
    {mass g : ℝ} (hg : 0 < g) (e : ℕ) (h : e + 1 ≤ M + 1) (c : ℝ)
    (F : TorusField ((depthChain b Q M mass g).extSide e) → ℂ)
    (A : TorusField ((depthChain b Q M mass g).extSide e) → ℝ≥0∞)
    (hA : AEMeasurable A ((depthChain b Q M mass g).extLaw e))
    (hPoint : ∀ y, (depthChain b Q M mass g).condVarUp e 1 h F y ≤
      ENNReal.ofReal c⁻¹ * (depthChain b Q M mass g).condSqUp e 1 h A y) :
    let C := depthChain b Q M mass g
    (∫⁻ y, C.condVarUp e 1 h F y ∂C.extLaw (e + 1)) ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ x, A x ∂C.extLaw e := by
  intro C
  obtain ⟨hmA, hInt⟩ := TwoGrad.lintegral_condSqUp hCons b Q M mass g hg e 1 h A hA
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal c⁻¹ * C.condSqUp e 1 h A y ∂C.extLaw (e + 1) :=
      lintegral_mono hPoint
    _ = _ := by rw [lintegral_const_mul'' _ hmA, hInt]

/-- A genuinely odd function has zero Gibbs mean when the potential is even. -/
public theorem mean_zero_of_odd {N : ℕ} [NeZero N] {H : TorusField N → ℝ}
    {F : TorusField N → ℂ} (hH : ∀ φ, H (-φ) = H φ) (hF : ∀ φ, F (-φ) = -F φ) :
    ∫ φ, F φ ∂gibbsLaw H = 0 := by
  rw [gibbsLaw, integral_tilted]
  let f (φ : TorusField N) := (Real.exp (-H φ) / ∫ x, Real.exp (-H x)) • F φ
  have hf (φ : TorusField N) : f (-φ) = -f φ := by
    simp only [f, hH, hF, smul_neg]
  have hi := integral_neg_eq_self f (volume : Measure (TorusField N))
  change (∫ φ, f (-φ)) = ∫ φ, f φ at hi
  simp_rw [hf, integral_neg] at hi
  change (∫ φ, f φ) = 0
  exact (neg_eq_self.mp hi)

end Phi44.Proofs.Odd
