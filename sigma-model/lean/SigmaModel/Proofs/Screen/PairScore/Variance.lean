module

public import SigmaModel.Proofs.Tools.SphereBasics.PairPotential
public import SigmaModel.Proofs.Bg.Sphere.Parts.IntegrationByParts
public import SigmaModel.Proofs.Screen.PairScore.Source
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The elementary score variance identity at L5952–L5955. -/

public section

open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SigmaModel.ScreenPairScore

open FormCalc Bg

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

noncomputable section

omit [DecidableEq ι] in
private theorem score_smooth (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : ι → ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (rotScore (𝕜 := ℝ) β c g f A) := by
  have h (x : ι) := contDiff_apply (𝕜 := ℝ) (Amb n) (n := ↑(⊤ : ℕ∞)) x
  have hA (x : ι) : ContDiff ℝ (↑(⊤ : ℕ∞))
      (fun u : ι → Amb n => Matrix.toEuclideanLin A (u x)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A).contDiff.comp (h x)
  have hb (x y : ι) := (hA x).inner ℝ (h y)
  have hg (x : ι) := (hA x).inner ℝ (contDiff_const (c := g x))
  unfold rotScore
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  fun_prop

private theorem sum_siteGenerator (A : Amb n →L[ℝ] Amb n) (f : ι → ℝ) (u : ι → Amb n) :
    (∑ x, f x • siteGenerator x A u) = fun x => f x • A (u x) := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, siteGenerator, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Pi.single_eq_of_ne (Ne.symm hy)]
  · simp

private theorem sum_rotDeriv (A : Amb n →L[ℝ] Amb n) (f : ι → ℝ)
    (F : (ι → Amb n) → ℝ) (u : ι → Amb n) :
    (∑ x, f x * rotDeriv x A F u) =
      fderiv ℝ F u (fun x => f x • A (u x)) := by
  rw [← sum_siteGenerator A f u, map_sum]
  simp only [rotDeriv, map_smul, smul_eq_mul]

private theorem score_direction (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (A : Matrix (Fin n) (Fin n) ℝ) (A' : Amb n →L[ℝ] Amb n)
    (hA : ∀ u, A' u = Matrix.toEuclideanLin A u) (hskew : SpinSkew A')
    (f : ι → ℝ) (u : ι → Amb n) :
    ∑ x, f x * rotDeriv x A' (pairPotential β c g) u = rotScore β c g f A u := by
  rw [sum_rotDeriv]
  have hs (x : ι) : SpinSkew (f x • A') := by
    intro u v
    simpa [smul_apply, real_inner_smul_left, real_inner_smul_right]
      using congrArg (f x * ·) (hskew u v)
  have h := Tools.fderiv_pairPotential_skew β c g (fun x => f x • A') hs u
  change fderiv ℝ (pairPotential β c g) u (fun x => f x • A' (u x)) = _ at h
  rw [h]
  unfold rotScore
  simp only [sub_apply, smul_apply,
    inner_sub_left, real_inner_smul_left, real_inner_smul_right, hA,
    RCLike.ofReal_real_eq_id, id_eq]
  simp_rw [← sub_mul, real_inner_comm (g _)]
  congr 2
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Differentiating the score in its own rotation direction gives the squared bond increments. -/
theorem score_second_direction (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n)
    (A : Matrix (Fin n) (Fin n) ℝ) (A' : Amb n →L[ℝ] Amb n)
    (hA : ∀ u, A' u = Matrix.toEuclideanLin A u) (hskew : SpinSkew A')
    (f : ι → ℝ) (hg : ∀ x, f x = 0 ∨ g x = 0) (u : ι → Amb n) :
    ∑ x, f x * rotDeriv x A' (rotScore β c g f A) u =
      β / 2 * ∑ x, ∑ y, c x y * (f x - f y) ^ 2 * ⟪A' (u x), A' (u y)⟫_ℝ := by
  rw [sum_rotDeriv]
  let S := rotScore (𝕜 := ℝ) β c g f A
  let v : ι → Amb n := fun x => f x • A' (u x)
  let l (x : ι) (t : ℝ) := u x + t • v x
  have hl (x : ι) : HasDerivAt (l x) (v x) 0 := by
    simpa [l] using ((hasDerivAt_id (0 : ℝ)).smul_const (v x)).const_add (u x)
  have hd (x y : ι) : HasDerivAt
      (fun t => c x y * (f x - f y) * ⟪A' (l x t), l y t⟫_ℝ)
      (c x y * (f x - f y) *
        (⟪A' (v x), u y⟫_ℝ + ⟪A' (u x), v y⟫_ℝ)) 0 := by
    simpa [l, add_comm] using
      (((A'.hasFDerivAt.comp_hasDerivAt _ (hl x)).inner ℝ (hl y))).const_mul
        (c x y * (f x - f y))
  have hs (t : ℝ) : S (fun x => l x t) =
      -(β * ((∑ x, ∑ y, c x y * (f x - f y) * ⟪A' (l x t), l y t⟫_ℝ) / 2)) := by
    unfold S rotScore
    simp only [RCLike.ofReal_real_eq_id, id_eq, hA]
    have he (x : ι) : f x * ⟪Matrix.toEuclideanLin A (l x t), g x⟫_ℝ = 0 := by
      rcases hg x with hx | hx <;> simp [hx]
    simp [he]
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun x _ =>
    HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun y _ => hd x y
  have hcalc := ((hsum.div_const 2).const_mul β).neg
  change HasDerivAt (fun t => -(β * ((∑ x, ∑ y, c x y * (f x - f y) *
    ⟪A' (l x t), l y t⟫_ℝ) / 2))) _ 0 at hcalc
  rw [← funext hs] at hcalc
  have hS : Differentiable ℝ S := (score_smooth β c g A f).differentiable (by simp)
  have hline : HasDerivAt (fun t => S (fun x => l x t)) (fderiv ℝ S u v) 0 := by
    have h : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    have h0 : u = u + (0 : ℝ) • v := by simp
    have he := (h0 ▸ (hS u).hasFDerivAt :
      HasFDerivAt S (fderiv ℝ S u) (u + (0 : ℝ) • v)).comp_hasDerivAt 0 h
    exact he
  change fderiv ℝ S u v = _
  rw [hline.unique hcalc]
  have he (x y : ι) :
      ⟪A' (v x), u y⟫_ℝ + ⟪A' (u x), v y⟫_ℝ =
        -(f x - f y) * ⟪A' (u x), A' (u y)⟫_ℝ := by
    simp only [v, map_smul, real_inner_smul_left, real_inner_smul_right]
    rw [hskew]
    ring
  simp_rw [he]
  have hsum' : (∑ x, ∑ y, c x y * (f x - f y) *
      (-(f x - f y) * ⟪A' (u x), A' (u y)⟫_ℝ)) =
      -(∑ x, ∑ y, c x y * (f x - f y)^2 * ⟪A' (u x), A' (u y)⟫_ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [hsum']
  ring

omit [DecidableEq ι] in
private theorem expLaw_integral (U : (ι → Amb n) → ℝ) (hU : Continuous U)
    (F : Config ι n → ℝ) :
    (∫ q, F q ∂expLaw U) = ∫ q, Real.exp (-U (ambient q)) * F q ∂productUnif ι n := by
  let w (q : Config ι n) := Real.toNNReal (Real.exp (-U (ambient q)))
  have ham : Continuous (ambient : Config ι n → ι → Amb n) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have hw : Measurable w := (Real.continuous_exp.comp (hU.comp ham).neg).measurable.real_toNNReal
  change (∫ q, F q ∂(productUnif ι n).withDensity (fun q => (w q : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul hw]
  apply integral_congr_ae
  exact .of_forall fun q => by
    dsimp only [w]
    rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_nonneg _)]
    rfl

/-- The score variance equals the expectation of the derivative in its rotation direction. -/
theorem score_variance_identity (hn : 0 < n)
    (β : ℝ) (c : ι → ι → ℝ) (g : ι → Amb n) (C : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (A' : Amb n →L[ℝ] Amb n)
    (hA : ∀ u, A' u = Matrix.toEuclideanLin A u) (hskew : SpinSkew A')
    (f : ι → ℝ) (hg : ∀ x, f x = 0 ∨ g x = 0) :
    let U := fun u => pairPotential β c g u + C
    let S := rotScore (𝕜 := ℝ) β c g f A
    (∫ q, (S (ambient q)) ^ 2 ∂expLaw U) =
      ∫ q, β / 2 * ∑ x, ∑ y, c x y * (f x - f y) ^ 2 *
        ⟪A' (q x : Amb n), A' (q y : Amb n)⟫_ℝ ∂expLaw U := by
  intro U S
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U := (Tools.pairPotential_contDiff β c g).add contDiff_const
  have hS : ContDiff ℝ (↑(⊤ : ℕ∞)) S := score_smooth β c g A f
  have : IsProbabilityMeasure (productUnif ι n) := by
    have := isProbabilityMeasure_sphUnif hn
    unfold productUnif
    infer_instance
  let L (x : ι) (q : Config ι n) :=
    Real.exp (-U (ambient q)) * f x * rotDeriv x A' S (ambient q)
  let R (x : ι) (q : Config ι n) :=
    Real.exp (-U (ambient q)) * (f x * rotDeriv x A' (pairPotential β c g) (ambient q)) *
      S (ambient q)
  have hIBP (x : ι) : Integrable (L x) (productUnif ι n) ∧
      Integrable (R x) (productUnif ι n) ∧
      (∫ q, L x q ∂productUnif ι n) = ∫ q, R x q ∂productUnif ι n := by
    have h := RotationIBP.proof n x A' S U (fun _ => f x) (fun _ => 1) hskew
      (hS.of_le (by simp)) (hU.of_le (by simp)) contDiff_const (integrable_const _)
      (fun _ _ _ => rfl)
    have he (u : ι → Amb n) : rotDeriv x A' U u =
        rotDeriv x A' (pairPotential β c g) u := by
      unfold rotDeriv U
      rw [fderiv_add_const]
    have hz (u : ι → Amb n) : rotDeriv x A' (fun _ => f x) u = 0 := by simp [rotDeriv]
    have ha (q : Config ι n) : ambientConfig q = ambient q := rfl
    simpa only [L, R, one_mul, hz, sub_zero, he, smul_eq_mul, ha] using h
  rw [expLaw_integral U hU.continuous, expLaw_integral U hU.continuous]
  have hL (q : Config ι n) : ∑ x, L x q =
      Real.exp (-U (ambient q)) * (β / 2 * ∑ x, ∑ y, c x y * (f x - f y)^2 *
        ⟪A' (q x : Amb n), A' (q y : Amb n)⟫_ℝ) := by
    simp only [L, mul_assoc, ← Finset.mul_sum]
    rw [score_second_direction β c g A A' hA hskew f hg]
    simp only [ambient, mul_assoc]
  have hR (q : Config ι n) : ∑ x, R x q = Real.exp (-U (ambient q)) * S (ambient q) ^ 2 := by
    simp only [R, ← mul_assoc, ← Finset.sum_mul]
    simp_rw [mul_assoc (Real.exp _), ← Finset.mul_sum]
    rw [score_direction β c g A A' hA hskew]
    unfold S
    ring
  rw [← funext hR, ← funext hL]
  rw [integral_finsetSum _ (fun x _ => (hIBP x).2.1),
    integral_finsetSum _ (fun x _ => (hIBP x).1)]
  exact Finset.sum_congr rfl fun x _ => (hIBP x).2.2.symm

end

end SigmaModel.ScreenPairScore



