module

public import Phi44.Proofs.S7b.Ord24.ScalarBounds
public import Phi44.Proofs.S7b.Ord5.Deformation
public import Phi44.Proofs.S7.Coercive.Geometry
public import Phi44.Proofs.S7.Convex.Geometry
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord24.QuarticDecomposition
import Phi44.Proofs.S7b.Ord24.QuarticForms
import Phi44.Proofs.S7b.Ord24.GaussianCubicSign
import Phi44.Proofs.S7b.Ord24.ColumnEstimate
import Phi44.Proofs.S7b.Ord24.ZeroFieldEnvelope
import Phi44.Proofs.S7b.Ord5.GaussianMean
import Phi44.Proofs.S7b.Ord5.LocalPieces
import Phi44.Proofs.S7b.Ord5.Geometry
import Mathlib.Tactic.Ring

/-!
# The outgoing quartic entry and form estimates

Combine the Gaussian contraction and the signed cubic pair with the
weighted errors of Step 5, paper lines 1485–1505.
-/

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- At fixed parameters, the entry and one-sided coefficients of the
outgoing fourth derivative are bounded by the contracted incoming
coefficients and the signed deformation error. -/
public theorem quarticOut
    (hmode : ModeShift.Stmt) (himage : StepImage.Derivatives.Stmt)
    (hparam : JointCumulant.DerivParameter.Stmt) (hcoarse : JointCumulant.DerivCoarse.Stmt)
    (hlin : JointCumulant.multilinear.Stmt) (hexp : GibbsLaw.ExpMoments.Stmt)
    (hgauss : GaussianCumulants.Stmt) (hLS : LeonovShiryaev.Stmt)
    {K : AdmConstants} {m : ℕ} {ε ν t : ℝ} {H : TorusField (b * n) → ℝ}
    (hH : IsStepAdmissible K b m (b * n) ε H) (hBase : AdmBase K b m (b * n) ε H ν t)
    (hr : 0 < K.ϱ') (hρ : K.ϱ' ≤ K.ϱ) (hΛ : 0 ≤ K.Λ) (hΛ' : 1 ≤ K.Λ') (hς : K.ς ∈ Set.Icc 0 1)
    (p : TorusField n) (φ w : TorusField (b * n)) (hφ : IsMode b H p φ)
    (hw : IsWeight w) (hAdm : AdmAtField K ε H φ w)
    {c C B Q : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (wbar : TorusField n) (hwbar : IsWeight wbar)
    (hreg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s, |s| ≤ u →
      HasBoundedHigherDerivs (ordFiveDeformation H φ τ u s) ∧
        ∀ p', HessianGE c (conditionalPotential b (ordFiveDeformation H φ τ u s) p'))
    (hW : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s, |s| ≤ u →
      ∀ ys : Fin 4 → TorusSite n,
        ScalarBound K.ϱ' (4 * K.ϱ') C w wbar (ordFiveDeformation H φ τ u s) 0 ys)
    (S₀ S₁ : Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ)
    (hS₀ : S₀.PosSemidef) (hS₁ : S₁.PosSemidef) (hdiag : ∀ x, S₁ x x ≤ B)
    (J : Matrix (TorusSite (b * n)) (TorusSite n) ℝ)
    (hLaw₀ : conditionalLaw b (ordFiveDeformation H φ 0 0 0) 0 =
      (multivariateGaussian (0 : EuclideanSpace ℝ (TorusSite (b * n))) S₀).map WithLp.ofLp)
    (hLaw₁ : ∀ p', conditionalLaw b (ordFiveDeformation H φ 0 1 0) p' =
      (multivariateGaussian (WithLp.toLp 2 (J *ᵥ p')) S₁).map WithLp.ofLp)
    {c₀ A Ccol : ℝ} (hc₀ : 0 < c₀) (_hA : 0 ≤ A) (hCcol : 0 ≤ Ccol)
    (hJ : ∀ x y, |J x y| ≤ A * Real.exp (-c₀ * torusDist x (scaleSite b y) / b))
    (hcolumns : ∀ y, ∑ x, ∑ x', w x * Real.exp (-K.ϱ' * torusDist x x') * J x' y ^ 2 ≤
      Ccol * env (2 * K.ϱ) wbar ![y])
    (hcontract : ∀ ys : Fin 4 → TorusSite n, ∀ F : (Fin 4 → TorusSite (b * n)) → ℝ,
      (∀ xs, |F xs| ≤ env K.ϱ' w xs) →
      |contract (fun _ => J) F ys| ≤ Q * env (4 * K.ϱ') wbar ys) :
    let L := ordFiveLocalCost K.ϱ'
    let d := K.Λ * L
    let a := K.Λ' * ε ^ 2 * L
    let t := (K.ς ^ 2 * ε ^ 2 + ε ^ 3) * L
    let q := t + a
    let D := (C * (q * d * t) + C * (d * t) + C * (a * t) + C * (q * a) +
        (C * ((2 + K.Λ') * L ^ 3 + 2 * L ^ 2) / 2) * ε ^ 3) * convexExpMass (4 * K.ϱ') +
      (4 * Real.exp (2 * B) * (convexExpMass K.ϱ') ^ 2) * (ε ^ 2 * √ε) * Q
    let M := Real.exp (4 * (2 * c₀ / 3)) * coerciveExpMass ((2 * c₀ / 3) / 2)
    (∀ ys : Fin 4 → TorusSite n, |derivEntry 4 (rgStep b n H) p ys - derivEntry 4 (rgStep b n H) 0 ys| ≤
      (K.Λ' * ε ^ 2 * Q + C * (ε * L) ^ 2 * convexExpMass (4 * K.ϱ') / 2 + D) * env (4 * K.ϱ') wbar ys) ∧
    ∀ f : TorusField n,
      iteratedFDeriv ℝ 4 (rgStep b n H) p (fun _ => f) - iteratedFDeriv ℝ 4 (rgStep b n H) 0 (fun _ => f) ≤
        (K.ς * ε ^ 2 * (A ^ 2 * M ^ 3 * Ccol) + D * (convexExpMass K.ϱ') ^ 3) *
          ∑ x, ∑ y, wbar x * Real.exp (-K.ϱ' * torusDist x y) * f y ^ 4 := by
  let V := ordFiveDeformation H φ
  let O := oddIncrement H φ
  let T := ordFiveTaylorTerm O 3
  let P := fun xs => derivEntry 4 H φ xs - derivEntry 4 H 0 xs
  let L := ordFiveLocalCost K.ϱ'
  let a := K.Λ' * ε ^ 2 * L
  let d := K.Λ * L
  let t := (K.ς ^ 2 * ε ^ 2 + ε ^ 3) * L
  let q := t + a
  let D := (C * (q * d * t) + C * (d * t) + C * (a * t) + C * (q * a) +
      (C * ((2 + K.Λ') * L ^ 3 + 2 * L ^ 2) / 2) * ε ^ 3) * convexExpMass (4 * K.ϱ') +
    (4 * Real.exp (2 * B) * (convexExpMass K.ϱ') ^ 2) * (ε ^ 2 * √ε) * Q
  let M := Real.exp (4 * (2 * c₀ / 3)) * coerciveExpMass ((2 * c₀ / 3) / 2)
  let S := contract (fun _ => J) P
  let G := fun ys : Fin 4 → TorusSite n => observedCumulant (V 0 1 0) 0 ys ![T, T] / 2
  have I₀ : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have I₁ : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have h₁ : |(0 : ℝ)| ≤ 1 := by norm_num
  have hε := hH.1.1
  have hHreg := hH.1.2.1
  have hL : 0 ≤ L := by unfold L ordFiveLocalCost; positivity
  have hmass : 0 ≤ convexExpMass (4 * K.ϱ') :=
    (sum_nonneg fun _ _ => Real.exp_nonneg _).trans (convex_sum_exp _ (by positivity) (0 : TorusSite n))
  have hD : 0 ≤ D := by
    unfold D q d a t
    positivity [hε.1.le, hΛ'.trans' zero_le_one]
  have hS (ys : Fin 4 → TorusSite n) : |S ys| ≤ K.Λ' * ε ^ 2 * Q * env (4 * K.ϱ') wbar ys := by
    let a := K.Λ' * ε ^ 2
    have ha : 0 < a := mul_pos (zero_lt_one.trans_le hΛ') (pow_pos hε.1 _)
    have h := hcontract ys (fun xs => P xs / a) (fun xs => by
      rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, mul_comm]
      exact hAdm.2.2.1 xs)
    have he : contract (fun _ => J) (fun xs => P xs / a) ys = S ys / a := by
      unfold S contract
      rw [sum_div]
      exact sum_congr rfl fun xs _ => div_mul_eq_mul_div _ _ _
    rw [he, abs_div, abs_of_pos ha, div_le_iff₀ ha] at h
    exact h.trans_eq (by unfold a; ring)
  have hG (ys : Fin 4 → TorusSite n) :
      |G ys| ≤ C * (ε * L) ^ 2 * convexExpMass (4 * K.ϱ') / 2 * env (4 * K.ϱ') wbar ys := by
    have hT : IsLocalFactor (K.ϱ' / 16) 5 (ε * L) (fun x => w x ^ (1 / 2 : ℝ))
        (fun z (_ : Fin 0 → TorusSite (b * n)) => T z) := by
      simpa only [Real.sqrt_eq_rpow] using (ordFive_local_odd hHreg.1 hAdm hε hr).2.1
    have hh := bound_pair (hW 0 I₀ 1 I₁ 0 h₁ ys) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 ≤ 1) hT hT
    simp only [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hh
    have hh' := hh.trans (mul_le_mul_of_nonneg_left
      (zeroFieldEnvelope (show 0 < 4 * K.ϱ' by positivity) le_rfl (fun x => (hwbar x).1) ys)
      (mul_nonneg hC (mul_nonneg hT.nonneg hT.nonneg)))
    unfold G
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_div_of_nonneg_right hh' (by norm_num)).trans_eq (by ring)
  have hSdiag (f : TorusField n) :
      ∑ ys, S ys * ∏ i, f (ys i) ≤ K.ς * ε ^ 2 * (A ^ 2 * M ^ 3 * Ccol) *
        ∑ x, ∑ y, wbar x * Real.exp (-K.ϱ' * torusDist x y) * f y ^ 4 :=
    columnQuarticUpper J H φ (fun x => (hw x).1) (fun x => (hwbar x).1)
      hc₀ (by positivity [hς.1]) (by linarith only [hρ, hr]) hJ hcolumns hCcol hAdm.2.2.2.1 f
  have hGdiag (f : TorusField n) : 0 ≤ ∑ ys, G ys * ∏ i, f (ys i) := by
    let J' : TorusField n →L[ℝ] TorusField (b * n) := J.mulVecLin.toContinuousLinearMap
    have hLaw (p' : TorusField n) : conditionalLaw b (V 0 1 0) p' =
        (conditionalLaw b (V 0 1 0) 0).map (fun z => J' p' + z) := by
      rw [hLaw₁ p', hLaw₁ 0, Matrix.mulVec_zero, WithLp.toLp_zero]
      exact ordFive_gaussian_translate (J *ᵥ p') S₁
    have h := gaussianCubicSign hcoarse hexp (hreg 0 I₀ 1 I₁ 0 h₁).1 hc
      (hreg 0 I₀ 1 I₁ 0 h₁).2 J' hLaw (iteratedFDeriv ℝ 3 O 0) f
    have he : (fun z => iteratedFDeriv ℝ 3 O 0 (fun _ => z) / 6) = T := by
      funext z
      unfold T ordFiveTaylorTerm
      norm_num [div_eq_inv_mul]
    have hF : (fun _ : Fin 2 => T) = ![T, T] := by funext i; fin_cases i <;> rfl
    have hs : 0 ≤ ∑ ys : Fin 4 → TorusSite n,
        observedCumulant (V 0 1 0) 0 ys ![T, T] * ∏ i, f (ys i) := by
      convert h using 1
      refine sum_congr rfl fun ys _ => ?_
      unfold observedCumulant
      rw [← hF, ← he]
    have heq : (∑ ys, G ys * ∏ i, f (ys i)) =
        (∑ ys : Fin 4 → TorusSite n, observedCumulant (V 0 1 0) 0 ys ![T, T] * ∏ i, f (ys i)) / 2 := by
      rw [sum_div]
      exact sum_congr rfl fun ys _ => by unfold G; ring
    rw [heq]
    exact div_nonneg hs (by norm_num)
  exact quarticForms hr hD (fun x => (hwbar x).1) (rgStep b n H) p S G hS hG
    (fun ys => quarticDecomposition hmode himage hparam hcoarse hlin hexp hgauss hLS hH hBase hr hρ hΛ hΛ' hς
      p φ w hφ hw hAdm hc hC wbar hwbar hreg hW S₀ S₁ hS₀ hS₁ hdiag J hLaw₀ hLaw₁ ys (hcontract ys))
    hSdiag hGdiag

end Phi44.Proofs.Ord24
