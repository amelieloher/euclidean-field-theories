module

public import Phi44.Statements.S7b.AdmissibilityPreserved
public import Phi44.Proofs.S7b.Ord5.DeformationErrors
public import Phi44.Proofs.S7.Coercive.Forms
import Phi44.Proofs.S7b.Ord5.Setup
import Phi44.Proofs.S7b.Ord5.ImageJets
import Phi44.Proofs.S7b.Ord5.GaussianContraction
import Phi44.Proofs.S7b.Ord5.QuadraticLaw
import Phi44.Proofs.S7b.Ord5.LocalBounds
import Phi44.Proofs.S7b.Ord5.Absorption

/-!
# Fifth-order preservation with the constants fixed

The mode shift, Gaussian contraction, and deformation errors are
combined at paper lines 1507–1516.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

private theorem finishBound {ε ε' M A U G W : ℝ} (hε : 0 ≤ ε) (hrel : 9 / 10 * ε ≤ ε')
    (hW : 0 ≤ W) (hsmall : A + M * √ε ≤ 1 / 2)
    (hu : |U - G| ≤ M * ε ^ 3 * W) (hg : |G| ≤ A * (ε ^ 2 * √ε) * W) :
    |U| ≤ ε' ^ 2 * √ε' * W := by
  apply ordFive_size_absorption hε hrel hW hsmall
  have he : ε ^ 3 = √ε * (ε ^ 2 * √ε) := by
    calc
      _ = ε ^ 2 * (√ε) ^ 2 := by rw [Real.sq_sqrt hε, pow_succ]
      _ = _ := by ring
  calc
    |U| = |(U - G) + G| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hu hg)
    _ = _ := by rw [he]; ring

/-- The order-five bounds at one mode, after the choices of the constants. -/
public theorem ordFive_pointwise
    (hmode : ModeShift.Stmt) (himage : StepImage.Derivatives.Stmt)
    (hparam : JointCumulant.DerivParameter.Stmt) (hcoarse : JointCumulant.DerivCoarse.Stmt)
    (hlin : JointCumulant.multilinear.Stmt) (hexp : GibbsLaw.ExpMoments.Stmt)
    (hquad : GibbsLaw.quadratic.Stmt) (hgauss : GaussianCumulants.Stmt) (hLS : LeonovShiryaev.Stmt)
    {K : AdmConstants} {m : ℕ} {ε ε' ε₀ ν t : ℝ} {H : TorusField (b * n) → ℝ}
    (hH : IsStepAdmissible K b m (b * n) ε H) (hBase : AdmBase K b m (b * n) ε H ν t)
    (hε : ε ≤ ε₀) (hrel : 9 / 10 * ε ≤ ε')
    (hr : 0 < K.ϱ') (hρ : K.ϱ' ≤ K.ϱ) (hΛ : 0 ≤ K.Λ) (hΛ' : 1 ≤ K.Λ') (hς : K.ς ∈ Set.Icc 0 1)
    (p : TorusField n) (φ w : TorusField (b * n)) (hφ : IsMode b H p φ)
    (hw : IsWeight w) (hAdm : AdmAtField K ε H φ w)
    {c C B D : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hSmall : (2 * Real.exp (B / 2)) * D + ordFiveErrorCost C (ordFiveLocalCost K.ϱ') K.Λ' K.Λ * √ε ≤ 1 / 2)
    (wbar : TorusField n) (hwbar : IsWeight wbar)
    (hMix : ∀ V : TorusField (b * n) → ℝ, IsMixture K b m (b * n) ε₀ V →
      HasBoundedHigherDerivs V ∧ ∀ x f : TorusField (b * n), c * coerciveEnergy b f ≤
        f ⬝ᵥ ((hessian V x + (blockAvg b n)ᵀ * blockAvg b n) *ᵥ f))
    (hW : ∀ V : TorusField (b * n) → ℝ, IsMixture K b m (b * n) ε₀ V → fderiv ℝ V 0 = 0 →
      ∀ z' ys, OrdFiveScalarBound K.ϱ' C w wbar V z' ys)
    (hDiag : ∀ (A : Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ), A.PosDef →
      (∀ f, c * coerciveEnergy b f ≤ f ⬝ᵥ (A *ᵥ f)) → ∀ x, A⁻¹ x x ≤ B)
    (hCont :
      let J := columnMatrix b (hessian H 0) (hessian H φ - hessian H 0)
      ∀ (z' : TorusField n) (ys : Fin 5 → TorusSite n)
        (F : (Fin 5 → TorusSite (b * n)) → ℝ),
        ((∀ xs, |F xs| ≤ envGrowth K.ϱ' (fun x => √(w x)) xs (J *ᵥ z')) →
          |contract (fun _ => J) F ys| ≤ D * envGrowth K.ϱ' (fun x => √(wbar x)) ys z') ∧
        ((∀ xs, |F xs| ≤ envGrowth K.ϱ' w xs (J *ᵥ z')) →
          |contract (fun _ => J) F ys| ≤ D * envGrowth K.ϱ' wbar ys z')) :
    StepDomain b n H ∧
    ∀ (z' : TorusField n) (ys : Fin 5 → TorusSite n),
      |derivEntry 5 (oddIncrement (rgStep b n H) p) z' ys| ≤
        ε' ^ 2 * √ε' * envGrowth K.ϱ' (fun x => √(wbar x)) ys z' ∧
      |derivEntry 5 (evenIncrement (rgStep b n H) p) z' ys| ≤
        ε' ^ 2 * √ε' * envGrowth K.ϱ' wbar ys z' := by
  let V := ordFiveDeformation H φ
  let c' := c * ((b : ℝ) ^ 2)⁻¹
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hc' : 0 < c' := mul_pos hc (inv_pos.mpr (pow_pos hb _))
  have hs : IsRegularEnergy H := hH.1.2.1
  have hεI : ε ∈ Set.Ioc 0 1 := hH.1.1
  have hMix' (U : TorusField (b * n) → ℝ) (hU : IsMixture K b m (b * n) ε₀ U) :
      HasBoundedHigherDerivs U ∧ ∀ z', HessianGE c' (conditionalPotential b U z') :=
    ⟨(hMix U hU).1, fun p' => (ordFive_coercive_potential (hMix U hU).1.contDiff hc.le (hMix U hU).2 p').2⟩
  have hHco := hMix' H (ordFive_mixture_base hε hH)
  have hdom := (himage b n H c' hc' hHco.1 hHco.2).1
  have hshift := (hmode K b n m ε H hH hdom p φ hφ).2.2.1
  have I₀ : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have I₁ : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hS (s u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (ha : |s| ≤ u) :
      IsMixture K b m (b * n) ε₀ (shiftedEnergy H φ s u) :=
    ordFive_mixture_mono hε (hshift s u ha hu.2).1
  have hV (τ u s : ℝ) (ht : τ ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) (ha : |s| ≤ u) :
      IsMixture K b m (b * n) ε₀ (V τ u s) ∧ fderiv ℝ (V τ u s) 0 = 0 :=
    ordFive_deformation_mixture hε hH φ ht hu (hS s u hu ha)
      ((hMix' _ (hS s u hu ha)).1.contDiff.differentiable (by simp) 0)
      (hshift s u ha hu.2).2
  have hzero (u s : ℝ) : V 0 u s = ordFiveQuadratic H φ u := by
    funext z
    simp [V, ordFiveDeformation]
  have hone (u s : ℝ) : V 1 u s = shiftedEnergy H φ s u := by
    funext z
    simp [V, ordFiveDeformation]
  have hbase : V 1 0 0 = H := by
    rw [hone]
    funext z
    simp [shiftedEnergy]
  have hQuad (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :=
    ordFive_gaussian_setup hquad hs.1 φ hc u
      (hMix _ (ordFive_mixture_quadratic hε hH φ hu)).2
  have hReg (τ : ℝ) (ht : τ ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
      (s : ℝ) (ha : |s| ≤ u) := hMix' _ (hV τ u s ht hu ha).1
  have hGaussian (z' : TorusField n) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) (_ha : |s| ≤ u) :
      ∃ (m : TorusField (b * n)) (S : Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ), S.PosSemidef ∧
        conditionalLaw b (V 0 u s) z' = (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp := by
    have h := hQuad u hu
    dsimp only at h
    rw [hzero]
    exact ⟨_, _, h.1.inv.posSemidef, h.2.2 z'⟩
  let E := ordFiveRemainder (evenIncrement H φ) {2}
  let O := oddIncrement H φ
  let A := hessian H 0 + (blockAvg b n)ᵀ * blockAvg b n + (hessian H φ - hessian H 0)
  let J := columnMatrix b (hessian H 0) (hessian H φ - hessian H 0)
  have hA := hQuad 1 I₁
  simp only [one_smul] at hA
  have hAJ : ∀ z', conditionalLaw b (V 0 1 0) z' =
      (multivariateGaussian (WithLp.toLp 2 (J *ᵥ z')) A⁻¹).map WithLp.ofLp := by
    intro z'
    rw [hzero]
    exact hA.2.2 z'
  have subBound {U W : TorusField (b * n) → ℝ} (hU : HasBoundedHigherDerivs U)
      (hW' : HasBoundedHigherDerivs W) : HasBoundedHigherDerivs (fun z => U z - W z) := by
    simpa only [neg_one_mul, sub_eq_add_neg, add_comm] using ordFive_bounded_affine hW' hU (-1)
  have hs₀ : |(0 : ℝ)| ≤ 0 := by norm_num
  have hs₁ : |(0 : ℝ)| ≤ 1 := by norm_num
  have hO : HasBoundedHigherDerivs O := by
    have h := subBound (hReg 1 I₁ 1 I₁ 1 (by norm_num)).1 (hReg 1 I₁ 1 I₁ 0 hs₁).1
    rw [show O = (fun z => V 1 1 1 z - V 1 1 0 z) from by
      funext z
      rw [hone, hone]
      unfold shiftedEnergy O
      ring]
    exact h
  have hE : HasBoundedHigherDerivs E := by
    have h := subBound (subBound (hReg 1 I₁ 1 I₁ 0 hs₁).1 (hReg 0 I₀ 1 I₁ 0 hs₁).1)
      (subBound (hReg 1 I₁ 0 I₀ 0 hs₀).1 (hReg 0 I₀ 0 I₀ 0 hs₀).1)
    rw [show E = (fun z => V 1 1 0 z - V 0 1 0 z - (V 1 0 0 z - V 0 0 0 z)) from by
      funext z
      simp only [V, ordFive_deformation_formula hs.1, E]
      ring]
    exact h
  have hIsm : ContDiff ℝ ∞ (evenIncrement H φ) := by
    have h := subBound (hReg 1 I₁ 1 I₁ 0 hs₁).1 (hReg 1 I₁ 0 I₀ 0 hs₀).1
    have he : evenIncrement H φ = fun z => V 1 1 0 z - V 1 0 0 z := by
      funext z
      rw [hone, hbase]
      unfold shiftedEnergy
      ring
    rw [he]
    exact h.contDiff
  refine ⟨hdom, fun z' ys => ?_⟩
  have hImage := ordFive_image_increment_cumulants hmode himage hH p φ hφ hc'
    (fun s ht => hMix' _ (hS s 1 I₁ (abs_le.mpr ht))) hHco.1 hHco.2 z' ys
  have hErr := ordFive_deformation_errors hparam hlin hexp hgauss hLS hs hBase hεI hr hρ hΛ hΛ' hς
    φ w hw hAdm z' ys hc' hC wbar hwbar
    (fun τ ht u hu s ha => (hReg τ ht u hu s ha).1)
    (fun τ ht u hu s ha => (hReg τ ht u hu s ha).2 z')
    (fun τ ht u hu s ha => let h := hV τ u s ht hu ha; hW _ h.1 h.2 z' ys)
    (hGaussian z')
  let a := ε ^ 2 * √ε
  have ha : 0 < a := mul_pos (pow_pos hεI.1 _) (Real.sqrt_pos_of_pos hεI.1)
  have hQco := hReg 0 I₀ 1 I₁ 0 hs₁
  have hodd (z : TorusField (b * n)) (xs : Fin 5 → TorusSite (b * n)) :
      |derivEntry 5 O z xs| ≤ a * envGrowth K.ϱ' (fun x => √(w x)) xs z :=
    (hAdm.2.2.2.2 z xs).1
  have heven (z : TorusField (b * n)) (xs : Fin 5 → TorusSite (b * n)) :
      |derivEntry 5 E z xs| ≤ a * envGrowth K.ϱ' w xs z := by
    change |derivEntry 5 (ordFiveRemainder (evenIncrement H φ) {2}) z xs| ≤ _
    rw [ordFive_remainder_above hIsm _ _ (by simp)]
    exact (hAdm.2.2.2.2 z xs).2
  have hlead₁ := ordFive_gaussian_contraction hcoarse hexp hQco.1 hc' hQco.2 A⁻¹
    hA.1.inv.posSemidef (hDiag A hA.1 hA.2.1) J hAJ hO ha (fun _ => Real.sqrt_nonneg _)
    hodd z' ys (fun F hF => (hCont z' ys F).1 hF)
  have hlead₂ := ordFive_gaussian_contraction hcoarse hexp hQco.1 hc' hQco.2 A⁻¹
    hA.1.inv.posSemidef (hDiag A hA.1 hA.2.1) J hAJ hE ha (fun x => (hw x).1)
    heven z' ys (fun F hF => (hCont z' ys F).2 hF)
  let G₁ := ordFiveCumulant (V 0 1 0) z' ys ![O]
  let G₂ := ordFiveCumulant (V 0 1 0) z' ys ![E]
  let U₁ := derivEntry 5 (oddIncrement (rgStep b n H) p) z' ys
  let U₂ := derivEntry 5 (evenIncrement (rgStep b n H) p) z' ys
  let M := ordFiveErrorCost C (ordFiveLocalCost K.ϱ') K.Λ' K.Λ
  let W₁ := envGrowth K.ϱ' (fun x => √(wbar x)) ys z'
  let W₂ := envGrowth K.ϱ' wbar ys z'
  have hentry (F : TorusField (b * n) → ℝ) : (fun _ : Fin 1 => F) = ![F] := by
    funext i
    fin_cases i
    rfl
  rw [hentry O] at hlead₁
  rw [hentry E] at hlead₂
  change |G₁| ≤ (2 * Real.exp (B / 2)) * a * (D * W₁) at hlead₁
  change |G₂| ≤ (2 * Real.exp (B / 2)) * a * (D * W₂) at hlead₂
  have h₁ : |G₁| ≤ ((2 * Real.exp (B / 2)) * D) * a * W₁ := by
    calc
      _ ≤ (2 * Real.exp (B / 2)) * a * (D * W₁) := hlead₁
      _ = _ := by ring
  have h₂ : |G₂| ≤ ((2 * Real.exp (B / 2)) * D) * a * W₂ := by
    calc
      _ ≤ (2 * Real.exp (B / 2)) * a * (D * W₂) := hlead₂
      _ = _ := by ring
  let f (s : ℝ) := -ordFiveCumulant (V 1 1 s) z' ys (![] : Fin 0 → TorusField (b * n) → ℝ)
  let e := -ordFiveCumulant (V 1 0 0) z' ys (![] : Fin 0 → TorusField (b * n) → ℝ)
  have hempty (F : Fin 5 → TorusField (b * n) → ℝ) : Fin.append ![] F = F := by
    funext i
    fin_cases i <;> rfl
  have hU₁ : U₁ = (f 1 - f (-1)) / 2 := by
    have h := hImage.2.1
    simpa only [U₁, f, ordFiveCumulant, hempty, hone] using h
  have hU₂ : U₂ = (f 1 + f (-1)) / 2 - e := by
    have h := hImage.2.2
    simpa only [U₂, f, e, ordFiveCumulant, hempty, hone 1, hbase] using h
  have he₁ : |U₁ - G₁| ≤ M * ε ^ 3 * W₁ := hU₁.symm ▸ hErr.1
  have he₂ : |U₂ - G₂| ≤ M * ε ^ 3 * W₂ := hU₂.symm ▸ hErr.2
  exact ⟨finishBound hεI.1.le hrel (ordFive_growth_nonneg (fun _ => Real.sqrt_nonneg _) _ _) hSmall he₁ h₁,
    finishBound hεI.1.le hrel (ordFive_growth_nonneg (fun x => (hwbar x).1) _ _) hSmall he₂ h₂⟩

end Phi44.Proofs
