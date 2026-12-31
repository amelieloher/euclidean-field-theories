module

public import Phi44.Proofs.S7b.Ord24.ScalarBounds
public import Phi44.Proofs.S7b.Ord5.Deformation
public import Phi44.Proofs.S7.Convex.Geometry
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord24.EvenExact
import Phi44.Proofs.S7b.Ord24.EvenDeformation
import Phi44.Proofs.S7b.Ord24.QuarticOddPath
import Phi44.Proofs.S7b.Ord24.GaussianDegree
import Phi44.Proofs.S7b.Ord24.GaussianQuartic
import Phi44.Proofs.S7b.Ord24.GaussianMoment
import Phi44.Proofs.S7b.Ord24.ZeroFieldEnvelope
import Phi44.Proofs.S7b.Ord5.Jets
import Phi44.Proofs.S7b.Ord5.LocalBounds
import Phi44.Proofs.S7b.Ord5.Geometry
import Mathlib.Tactic.Ring

/-!
# Decomposing the outgoing quartic tensor

The two leading tensors of Step 5 are kept separately: the transported
quartic jet and the Gaussian cubic pair with coefficient `-1/2`.
-/

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- At fixed parameters, the error remaining after the two leading
terms in Step 5 satisfies the weighted envelope estimate. -/
public theorem quarticDecomposition
    (hmode : ModeShift.Stmt) (himage : StepImage.Derivatives.Stmt)
    (hparam : JointCumulant.DerivParameter.Stmt) (hcoarse : JointCumulant.DerivCoarse.Stmt)
    (hlin : JointCumulant.multilinear.Stmt) (hexp : GibbsLaw.ExpMoments.Stmt)
    (hgauss : GaussianCumulants.Stmt) (hLS : LeonovShiryaev.Stmt)
    {K : AdmConstants} {m : ℕ} {ε ν t : ℝ} {H : TorusField (b * n) → ℝ}
    (hH : IsStepAdmissible K b m (b * n) ε H) (hBase : AdmBase K b m (b * n) ε H ν t)
    (hr : 0 < K.ϱ') (hρ : K.ϱ' ≤ K.ϱ) (hΛ : 0 ≤ K.Λ) (hΛ' : 1 ≤ K.Λ') (hς : K.ς ∈ Set.Icc 0 1)
    (p : TorusField n) (φ w : TorusField (b * n)) (hφ : IsMode b H p φ)
    (hw : IsWeight w) (hAdm : AdmAtField K ε H φ w)
    {c C B Q : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (wbar : TorusField n) (hwbar : IsWeight wbar)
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
    (ys : Fin 4 → TorusSite n)
    (hcontract : ∀ F : (Fin 4 → TorusSite (b * n)) → ℝ,
      (∀ xs, |F xs| ≤ env K.ϱ' w xs) →
      |contract (fun _ => J) F ys| ≤ Q * env (4 * K.ϱ') wbar ys) :
    let V := ordFiveDeformation H φ
    let L := ordFiveLocalCost K.ϱ'
    let d := K.Λ * L
    let a := K.Λ' * ε ^ 2 * L
    let t := (K.ς ^ 2 * ε ^ 2 + ε ^ 3) * L
    let q := t + a
    let P := fun xs => derivEntry 4 H φ xs - derivEntry 4 H 0 xs
    let T := ordFiveTaylorTerm (oddIncrement H φ) 3
    |derivEntry 4 (rgStep b n H) p ys - derivEntry 4 (rgStep b n H) 0 ys -
        contract (fun _ => J) P ys + observedCumulant (V 0 1 0) 0 ys ![T, T] / 2| ≤
      ((C * (q * d * t) + C * (d * t) + C * (a * t) + C * (q * a) +
          (C * ((2 + K.Λ') * L ^ 3 + 2 * L ^ 2) / 2) * ε ^ 3) * convexExpMass (4 * K.ϱ') +
        (4 * Real.exp (2 * B) * (convexExpMass K.ϱ') ^ 2) * (ε ^ 2 * √ε) * Q) *
        env (4 * K.ϱ') wbar ys := by
  let V := ordFiveDeformation H φ
  let O := oddIncrement H φ
  let T := ordFiveTaylorTerm O 3
  let E := ordFiveRemainder (evenIncrement H φ) {2}
  let P := fun xs => derivEntry 4 H φ xs - derivEntry 4 H 0 xs
  let L := ordFiveLocalCost K.ϱ'
  let a := K.Λ' * ε ^ 2 * L
  let d := K.Λ * L
  let t := (K.ς ^ 2 * ε ^ 2 + ε ^ 3) * L
  let q := t + a
  let W := envGrowth (4 * K.ϱ') wbar ys 0
  let W₀ := env (4 * K.ϱ') wbar ys
  have I₀ : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have I₁ : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have h₀ : |(0 : ℝ)| ≤ 0 := by norm_num
  have h₁ : |(0 : ℝ)| ≤ 1 := by norm_num
  have hone (u s : ℝ) : V 1 u s = shiftedEnergy H φ s u := by funext z; simp [V, ordFiveDeformation]
  have hbase : V 1 0 0 = H := by
    funext z
    rw [hone]
    simp only [shiftedEnergy, zero_mul, add_zero]
  have hε := hH.1.1
  have hHreg := hH.1.2.1
  have subBound {A B : TorusField (b * n) → ℝ} (hA : HasBoundedHigherDerivs A)
      (hB : HasBoundedHigherDerivs B) : HasBoundedHigherDerivs (fun z => A z - B z) := by
    simpa only [neg_one_mul, sub_eq_add_neg, add_comm] using ordFive_bounded_affine hB hA (-1)
  have hO : HasBoundedHigherDerivs O := by
    have hh := subBound (hreg 1 I₁ 1 I₁ 1 (by norm_num)).1 (hreg 1 I₁ 1 I₁ 0 h₁).1
    rw [show O = (fun z => V 1 1 1 z - V 1 1 0 z) from by
      funext z
      rw [hone, hone]
      unfold O shiftedEnergy
      ring]
    exact hh
  have hE : HasBoundedHigherDerivs E := by
    have hh := subBound
      (subBound (hreg 1 I₁ 1 I₁ 0 h₁).1 (hreg 0 I₀ 1 I₁ 0 h₁).1)
      (subBound (hreg 1 I₁ 0 I₀ 0 h₀).1 (hreg 0 I₀ 0 I₀ 0 h₀).1)
    rw [show E = (fun z => V 1 1 0 z - V 0 1 0 z - (V 1 0 0 z - V 0 0 0 z)) from by
      funext z
      simp only [V, ordFive_deformation_formula hHreg.1, E]
      ring]
    exact hh
  have hIsm : ContDiff ℝ ∞ (evenIncrement H φ) :=
    ((((hHreg.1.comp (contDiff_const.add contDiff_id)).add
      (hHreg.1.comp (contDiff_const.sub contDiff_id))).div_const _).sub contDiff_const).sub hHreg.1 |>.add contDiff_const
  have hMom (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :=
    hexp (TorusSite (b * n)) (conditionalPotential b (V 0 u 0) 0) c hc
      (((ordFive_potential_hessian (hreg 0 I₀ u hu 0 (abs_zero.trans_le hu.1)).1.contDiff
        (0 : TorusField n)).1).of_le (by simp))
      ((hreg 0 I₀ u hu 0 (abs_zero.trans_le hu.1)).2 0)
  have hl₀ : conditionalLaw b (V 0 0 0) 0 =
      (multivariateGaussian (WithLp.toLp 2 (0 : TorusField (b * n))) S₀).map WithLp.ofLp := by
    simpa only [WithLp.toLp_zero] using hLaw₀
  have hl₁ : conditionalLaw b (V 0 1 0) 0 =
      (multivariateGaussian (WithLp.toLp 2 (0 : TorusField (b * n))) S₁).map WithLp.ofLp := by
    simpa only [Matrix.mulVec_zero] using hLaw₁ 0
  have hzero (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
      (S : Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ) (hS : S.PosSemidef)
      (hLaw : conditionalLaw b (V 0 u 0) 0 =
        (multivariateGaussian (WithLp.toLp 2 (0 : TorusField (b * n))) S).map WithLp.ofLp) :
      observedCumulant (V 0 u 0) 0 ys ![] = 0 := by
    unfold observedCumulant
    rw [hLaw]
    have hm (a : ℝ) := (hMom u hu).2.2 a
    have hm' (a : ℝ) : Integrable (fun z : TorusField (b * n) => Real.exp (a * ‖z‖))
        ((multivariateGaussian (WithLp.toLp 2 (0 : TorusField (b * n))) S).map WithLp.ofLp) := by
      rw [← hLaw]
      exact hm a
    have H := gaussianTaylorZero hgauss hLS hlin (0 : TorusField (b * n)) S hS hm'
      (by decide : 1 ≤ 4) (![] : Fin 0 → ℕ) (by decide) (![] : Fin 0 → TorusField (b * n) → ℝ) ys
    have hF : (fun i : Fin 0 => ordFiveTaylorTerm ((![] : Fin 0 → TorusField (b * n) → ℝ) i)
        ((![] : Fin 0 → ℕ) i)) = ![] := funext fun i => i.elim0
    rwa [hF] at H
  have heven := evenDeformationError hparam hlin hexp hHreg hBase hε hr hρ hΛ hΛ'
    φ w hw hAdm 0 ys (by decide) (by decide) hc wbar
    (fun τ ht u hu => (hreg τ ht u hu 0 (abs_zero.trans_le hu.1)).1)
    (fun τ ht u hu => (hreg τ ht u hu 0 (abs_zero.trans_le hu.1)).2 0)
    (fun τ ht u hu => hW τ ht u hu 0 (abs_zero.trans_le hu.1) ys)
  dsimp only at heven
  rw [hzero 0 I₀ S₀ hS₀ hl₀, hzero 1 I₁ S₁ hS₁ hl₁, neg_zero, add_zero, sub_zero] at heven
  have ha (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
  have hodd := quarticOddPath hparam hlin hHreg hBase hε hr hΛ' hς φ w hw hAdm ys hc hC wbar hwbar
    (fun τ ht s hs => (hreg τ ht 1 I₁ s (ha s hs)).1)
    (fun τ ht s hs => (hreg τ ht 1 I₁ s (ha s hs)).2 0)
    (fun τ ht s hs => hW τ ht 1 I₁ s (ha s hs) ys)
    (hMom 1 I₁).1.isProbabilityMeasure (hMom 1 I₁).2.2
  have hs (s : ℝ) (ht : s ∈ Set.Icc (0 : ℝ) 1) :
      HasBoundedHigherDerivs (shiftedEnergy H φ s 1) ∧
        ∀ p', HessianGE c (conditionalPotential b (shiftedEnergy H φ s 1) p') :=
    hone 1 s ▸ hreg 1 I₁ 1 I₁ s (ha s ht)
  have hb : HasBoundedHigherDerivs H ∧ ∀ p', HessianGE c (conditionalPotential b H p') := by
    rw [← hbase]
    exact hreg 1 I₁ 0 I₀ 0 h₀
  have hex := evenImageDifference hmode himage hparam hH p φ hφ hc hb.1 hb.2 hs
    (by decide : 2 ≤ 4) (by decide : Even 4) ys hO
  have hentry (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      derivEntry 4 (rgStep b n (V 1 u 0)) 0 ys = -observedCumulant (V 1 u 0) 0 ys ![] := by
    have h := hreg 1 I₁ u hu 0 (abs_zero.trans_le hu.1)
    have hempty (Ω : Fin 4 → TorusField (b * n) → ℝ) :
        Fin.append (![] : Fin 0 → TorusField (b * n) → ℝ) Ω = Ω := by
      funext i
      fin_cases i <;> rfl
    simpa only [observedCumulant, hempty, show ¬ (4 : ℕ) = 2 by decide,
      false_and, ite_false, zero_sub] using ((himage b n (V 1 u 0) c hc h.1 h.2).2.2.2
        4 (by decide) 0 ys).2
  let U := -observedCumulant (V 1 1 0) 0 ys ![] + observedCumulant (V 1 0 0) 0 ys ![]
  let I := ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, observedCumulant (V 1 1 t) 0 ys ![O, O]
  have happ (Ω : Fin 4 → TorusField (b * n) → ℝ) :
      Fin.append ![O, O] Ω = Fin.cons O (Fin.cons O Ω) := by funext i; fin_cases i <;> rfl
  have hDiff : derivEntry 4 (rgStep b n H) p ys - derivEntry 4 (rgStep b n H) 0 ys = U - I := by
    dsimp only at hex
    have he₁ : derivEntry 4 (rgStep b n (shiftedEnergy H φ 0 1)) 0 ys =
        -observedCumulant (V 1 1 0) 0 ys ![] := hone 1 0 ▸ hentry 1 I₁
    have he₀ : derivEntry 4 (rgStep b n H) 0 ys =
        -observedCumulant (V 1 0 0) 0 ys ![] := hbase ▸ hentry 0 I₀
    rw [hex, he₁, he₀]
    simp only [U, I, hone, observedCumulant, happ, sub_neg_eq_add, O]
  have hMExp (x : TorusSite (b * n)) :
      Integrable (fun z => Real.exp (2 * |z x|)) (conditionalLaw b (V 0 1 0) 0) ∧
        (∫ z, Real.exp (2 * |z x|) ∂conditionalLaw b (V 0 1 0) 0) ≤ 2 * Real.exp (2 * B) := by
    rw [hl₁]
    have hh := gaussianAbsExp (0 : TorusField (b * n)) S₁ hS₁ x
      (by norm_num : (0 : ℝ) ≤ 2) (hdiag x)
    dsimp only at hh
    rw [show B * (2 : ℝ) ^ 2 / 2 = 2 * B by ring] at hh
    simpa only [Pi.zero_apply, abs_zero, mul_zero, Real.exp_zero, mul_one] using hh
  have h₅ (z : TorusField (b * n)) (xs : Fin 5 → TorusSite (b * n)) :
      |derivEntry 5 E z xs| ≤ ε ^ 2 * √ε * envGrowth K.ϱ' w xs z := by
    change |derivEntry 5 (ordFiveRemainder (evenIncrement H φ) {2}) z xs| ≤ _
    rw [ordFive_remainder_above hIsm _ _ (by simp)]
    exact (hAdm.2.2.2.2 z xs).2
  have hp0 (xs : Fin 4 → TorusSite (b * n)) : derivEntry 4 E 0 xs = P xs := by
    change derivEntry 4 (ordFiveRemainder (evenIncrement H φ) {2}) 0 xs = _
    rw [ordFive_remainder_above hIsm _ _ (by simp)]
    unfold derivEntry P
    rw [ordFive_even_jet hHreg.1 φ (by decide : 1 ≤ 4)]
    norm_num [_root_.sub_apply, derivEntry]
  have hGC := gaussianQuarticError hcoarse hexp (hreg 0 I₀ 1 I₁ 0 h₁).1 hc (hreg 0 I₀ 1 I₁ 0 h₁).2
    S₁ J hLaw₁ hE hr (show 0 < ε ^ 2 * √ε from by positivity [hε.1])
    (show 0 < 2 * Real.exp (2 * B) by positivity) (fun x => (hw x).1) h₅ hMExp ys hcontract
  simp only [funext hp0] at hGC
  have hVec : (![E] : Fin 1 → TorusField (b * n) → ℝ) = fun _ => E := by funext i; fin_cases i; rfl
  let G := observedCumulant (V 0 1 0) 0 ys ![E]
  have hG : |G - contract (fun _ => J) P ys| ≤
      (4 * Real.exp (2 * B) * (convexExpMass K.ϱ') ^ 2) * (ε ^ 2 * √ε) * Q * W₀ := by
    have he : G = jointCumulant (conditionalLaw b (V 0 1 0) 0)
      (Fin.append (fun _ : Fin 1 => E) (fun i z => (blockAvg b n *ᵥ z) (ys i))) := by
      simp only [G, observedCumulant, hVec]
    rw [he]
    exact hGC.trans_eq (by unfold W₀; ring)
  let M := C * (q * d * t) + C * (d * t) + C * (a * t) + C * (q * a)
  let D := (C * ((2 + K.Λ') * L ^ 3 + 2 * L ^ 2) / 2) * ε ^ 3
  have hL : 0 ≤ L := by unfold L ordFiveLocalCost; positivity
  have hMD : 0 ≤ M + D := by unfold M D q a d t; positivity [hε.1.le, hΛ'.trans' zero_le_one]
  let Z := observedCumulant (V 0 1 0) 0 ys ![T, T] / 2
  have hE' : |U - G| ≤ M * W := heven
  have hO' : |I - Z| ≤ D * W := hodd
  have hSum : |U - G - (I - Z)| ≤ (M + D) * W := by
    rw [sub_eq_add_neg, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hE' (by rwa [abs_neg]))
  have hmass := zeroFieldEnvelope (show 0 < 4 * K.ϱ' by positivity) le_rfl (fun x => (hwbar x).1) ys
  dsimp only
  rw [hDiff]
  change |U - I - contract (fun _ => J) P ys + Z| ≤ _
  rw [show U - I - contract (fun _ => J) P ys + Z =
    (U - G - (I - Z)) + (G - contract (fun _ => J) P ys) by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (hSum.trans ((mul_le_mul_of_nonneg_left hmass hMD).trans_eq (by ring))) hG)

end Phi44.Proofs.Ord24
