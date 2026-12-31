module

public import Phi44.Proofs.S7b.Ord24.ScalarBounds
public import Phi44.Proofs.S7b.Ord5.Deformation
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Proofs.S7.Convex.Geometry
import Phi44.Proofs.S7b.Ord24.EvenExact
import Phi44.Proofs.S7b.Ord24.EvenDeformation
import Phi44.Proofs.S7b.Ord24.GaussianObservations
import Phi44.Proofs.S7b.Ord24.OddTwo
import Phi44.Proofs.S7b.Ord24.ZeroFieldEnvelope
import Phi44.Proofs.S7b.Ord5.LocalPieces
import Phi44.Proofs.S7b.Ord5.LocalBounds
import Phi44.Proofs.S7b.Ord5.Geometry
import Mathlib.Tactic.Ring

/-!
# Error between the outgoing curvature and the Gaussian curvature

The comparison in Step 4, paper lines 1469–1483, with the constants
of the local weighted estimates fixed.
-/

open Filter MeasureTheory ProbabilityTheory Finset Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- At fixed parameters, the covariance difference is the leading
part of the curvature. The two interpolation errors and the even
cumulant are controlled by an envelope of the renewed weight. -/
public theorem curvatureEstimate
    (hmode : ModeShift.Stmt) (himage : StepImage.Derivatives.Stmt)
    (hparam : JointCumulant.DerivParameter.Stmt) (hlin : JointCumulant.multilinear.Stmt)
    (hexp : GibbsLaw.ExpMoments.Stmt) (hgauss : GaussianCumulants.Stmt)
    {K : AdmConstants} {m : ℕ} {ε ν t : ℝ} {H : TorusField (b * n) → ℝ}
    (hH : IsStepAdmissible K b m (b * n) ε H) (hBase : AdmBase K b m (b * n) ε H ν t)
    (hr : 0 < K.ϱ') (hρ : K.ϱ' ≤ K.ϱ) (hΛ : 0 ≤ K.Λ) (hΛ' : 1 ≤ K.Λ')
    (p : TorusField n) (φ w : TorusField (b * n)) (hφ : IsMode b H p φ)
    (hw : IsWeight w) (hAdm : AdmAtField K ε H φ w)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (wbar : TorusField n) (hwbar : IsWeight wbar)
    (hreg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s, |s| ≤ u →
      HasBoundedHigherDerivs (ordFiveDeformation H φ τ u s) ∧
        ∀ p', HessianGE c (conditionalPotential b (ordFiveDeformation H φ τ u s) p'))
    (hW : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s, |s| ≤ u →
      ∀ ys : Fin 2 → TorusSite n,
        ScalarBound K.ϱ' K.ϱ C w wbar (ordFiveDeformation H φ τ u s) 0 ys)
    (S₀ S₁ : Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ)
    (hS₀ : S₀.PosSemidef) (hS₁ : S₁.PosSemidef)
    (hLaw₀ : conditionalLaw b (ordFiveDeformation H φ 0 0 0) 0 =
      (multivariateGaussian (0 : EuclideanSpace ℝ (TorusSite (b * n))) S₀).map WithLp.ofLp)
    (hLaw₁ : conditionalLaw b (ordFiveDeformation H φ 0 1 0) 0 =
      (multivariateGaussian (0 : EuclideanSpace ℝ (TorusSite (b * n))) S₁).map WithLp.ofLp)
    (x y : TorusSite n) :
    let T := blockAvg b n
    let L := ordFiveLocalCost K.ϱ'
    let d := K.Λ * L
    let a := K.Λ' * ε ^ 2 * L
    let t := (K.ς ^ 2 * ε ^ 2 + ε ^ 3) * L
    let q := t + a
    |(hessian (rgStep b n H) p - hessian (rgStep b n H) 0) x y - (T * (S₀ - S₁) * Tᵀ) x y| ≤
      ((C * (q * d * t) + C * (d * t) + C * (a * t) + C * (q * a) + C * a) *
        convexExpMass K.ϱ + C * L ^ 2 * convexExpMass K.ϱ / 2 * ε ^ 2) * env K.ϱ wbar ![x, y] := by
  let V := ordFiveDeformation H φ
  let O := oddIncrement H φ
  let E := ordFiveRemainder (evenIncrement H φ) {2}
  let T := blockAvg b n
  let L := ordFiveLocalCost K.ϱ'
  let a := K.Λ' * ε ^ 2 * L
  let d := K.Λ * L
  let t := (K.ς ^ 2 * ε ^ 2 + ε ^ 3) * L
  let q := t + a
  let ys : Fin 2 → TorusSite n := ![x, y]
  let W := envGrowth K.ϱ wbar ys 0
  let W₀ := env K.ϱ wbar ys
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
  have hO : HasBoundedHigherDerivs O := by
    have hh := ordFive_bounded_affine (hreg 1 I₁ 1 I₁ 0 h₁).1 (hreg 1 I₁ 1 I₁ 1 (by norm_num)).1 (-1)
    rw [show O = (fun z => -1 * V 1 1 0 z + V 1 1 1 z) from by
      funext z
      rw [hone, hone]
      unfold O shiftedEnergy
      ring]
    exact hh
  have heven := evenDeformationError hparam hlin hexp hHreg hBase hε hr hρ hΛ hΛ'
    φ w hw hAdm 0 ys (by decide) (by decide) hc wbar
    (fun τ ht u hu => (hreg τ ht u hu 0 (abs_zero.trans_le hu.1)).1)
    (fun τ ht u hu => (hreg τ ht u hu 0 (abs_zero.trans_le hu.1)).2 0)
    (fun τ ht u hu => hW τ ht u hu 0 (abs_zero.trans_le hu.1) ys)
  dsimp only at heven
  have hEloc : IsLocalFactor (K.ϱ' / 16) 5 a (fun x => w x ^ (1 : ℝ))
      (fun z (_ : Fin 0 → TorusSite (b * n)) => E z) := by
    simpa only [Real.rpow_one] using ordFive_local_even hHreg.1 hHreg.2.1 hAdm hε hr hΛ' hw
  have hLead := bound_single (hW 0 I₀ 1 I₁ 0 h₁ ys) (Or.inr (Or.inr rfl)) le_rfl hEloc
  simp only [Real.rpow_one] at hLead
  have hMom (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :=
    (hexp (TorusSite (b * n)) (conditionalPotential b (V 0 u 0) 0) c hc
      (((ordFive_potential_hessian (hreg 0 I₀ u hu 0 (abs_zero.trans_le hu.1)).1.contDiff
        (0 : TorusField n)).1).of_le (by simp))
      ((hreg 0 I₀ u hu 0 (abs_zero.trans_le hu.1)).2 0)).2.2
  have hempty (Ω : Fin 2 → TorusField (b * n) → ℝ) :
      Fin.append (![] : Fin 0 → TorusField (b * n) → ℝ) Ω = Ω := by
    funext i
    fin_cases i <;> rfl
  have hG₀ : observedCumulant (V 0 0 0) 0 ys ![] = (T * S₀ * Tᵀ) x y := by
    simp only [observedCumulant, hempty]
    rw [hLaw₀]
    simpa only [WithLp.toLp_zero, ys, Matrix.cons_val_zero, Matrix.cons_val_one] using
      gaussianObservationTwo hgauss (0 : TorusField (b * n)) S₀ hS₀
        (fun a => by
          have hm := hMom 0 I₀ a
          change Integrable _ (conditionalLaw b (V 0 0 0) 0) at hm
          rwa [WithLp.toLp_zero, ← hLaw₀]) ys
  have hG₁ : observedCumulant (V 0 1 0) 0 ys ![] = (T * S₁ * Tᵀ) x y := by
    simp only [observedCumulant, hempty]
    rw [hLaw₁]
    simpa only [WithLp.toLp_zero, ys, Matrix.cons_val_zero, Matrix.cons_val_one] using
      gaussianObservationTwo hgauss (0 : TorusField (b * n)) S₁ hS₁
        (fun a => by
          have hm := hMom 1 I₁ a
          change Integrable _ (conditionalLaw b (V 0 1 0) 0) at hm
          rwa [WithLp.toLp_zero, ← hLaw₁]) ys
  have hG : -observedCumulant (V 0 1 0) 0 ys ![] + observedCumulant (V 0 0 0) 0 ys ![] =
      (T * (S₀ - S₁) * Tᵀ) x y := by
    rw [hG₀, hG₁, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
    ring
  have hs (s : ℝ) (ht : s ∈ Set.Icc (0 : ℝ) 1) :
      HasBoundedHigherDerivs (shiftedEnergy H φ s 1) ∧
        ∀ p', HessianGE c (conditionalPotential b (shiftedEnergy H φ s 1) p') :=
    hone 1 s ▸ hreg 1 I₁ 1 I₁ s (abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans ht.1, ht.2⟩)
  have hVbase : HasBoundedHigherDerivs H ∧ ∀ p', HessianGE c (conditionalPotential b H p') := by
    rw [← hbase]
    exact hreg 1 I₁ 0 I₀ 0 h₀
  have hex := evenImageDifference hmode himage hparam hH p φ hφ hc hVbase.1 hVbase.2 hs
    (by decide : 2 ≤ 2) (by decide : Even 2) ys hO
  have hOdd := oddTwoError hparam hHreg.1 hε hr (hr.trans_le hρ) φ w hAdm ys hc hC hwbar
    (hs 0 I₀).1.contDiff hO (fun s ht => (hs s ht).2 0)
    (fun s ht => hone 1 s ▸ hW 1 I₁ 1 I₁ s (by
      rw [abs_of_nonneg ht.1]
      exact ht.2) ys)
  let A := fun u => observedCumulant (V 1 u 0) 0 ys ![]
  have himg (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      derivEntry 2 (rgStep b n (V 1 u 0)) 0 ys =
      (if ∀ i j, ys i = ys j then 1 else 0) - A u := by
    have h := hreg 1 I₁ u hu 0 (abs_zero.trans_le hu.1)
    simpa only [A, observedCumulant, hempty, true_and] using (himage b n (V 1 u 0) c hc h.1 h.2).2.2.2
      2 (by decide) 0 ys |>.2
  let J := ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s,
    jointCumulant (conditionalLaw b (shiftedEnergy H φ t 1) 0)
      (Fin.cons O (Fin.cons O (fun i z => T.mulVec z (ys i))))
  have hdelta : (hessian (rgStep b n H) p - hessian (rgStep b n H) 0) x y = -A 1 + A 0 - J := by
    change derivEntry 2 (rgStep b n H) p ys - derivEntry 2 (rgStep b n H) 0 ys = _
    dsimp only at hex
    have ha₁ : derivEntry 2 (rgStep b n (shiftedEnergy H φ 0 1)) 0 ys =
        (if ∀ i j, ys i = ys j then 1 else 0) - A 1 := hone 1 0 ▸ himg 1 I₁
    have ha₀ : derivEntry 2 (rgStep b n H) 0 ys =
        (if ∀ i j, ys i = ys j then 1 else 0) - A 0 := hbase ▸ himg 0 I₀
    rw [hex, ha₁, ha₀]
    unfold J A
    ring
  let G := (T * (S₀ - S₁) * Tᵀ) x y
  let U := observedCumulant (V 0 1 0) 0 ys ![E]
  let M := C * (q * d * t) + C * (d * t) + C * (a * t) + C * (q * a) + C * a
  have hM : 0 ≤ M := by
    have hL : 0 ≤ L := by unfold L ordFiveLocalCost; positivity
    unfold M q d t a
    positivity [hε.1.le, hΛ'.trans' zero_le_one]
  change |-A 1 + A 0 -
      (-observedCumulant (V 0 1 0) 0 ys ![] + observedCumulant (V 0 0 0) 0 ys ![]) - U| ≤ _ at heven
  rw [hG] at heven
  have hE : |-A 1 + A 0 - G| ≤ M * W := by
    rw [← sub_add_cancel (-A 1 + A 0 - G) U, show M * W = _ from add_mul _ _ _]
    exact (abs_add_le _ _).trans (add_le_add heven hLead)
  have hmass := zeroFieldEnvelope (hr.trans_le hρ) le_rfl (fun x => (hwbar x).1) ys
  dsimp only
  rw [hdelta]
  change |-A 1 + A 0 - J - G| ≤
    (M * convexExpMass K.ϱ + C * L ^ 2 * convexExpMass K.ϱ / 2 * ε ^ 2) * W₀
  rw [show -A 1 + A 0 - J - G = (-A 1 + A 0 - G) + -J by ring, add_mul] 
  exact (abs_add_le _ _).trans (add_le_add (hE.trans ((mul_le_mul_of_nonneg_left hmass hM).trans_eq (by ring)))
    (by simpa only [abs_neg, J, T, O, W₀, L] using hOdd))

end Phi44.Proofs.Ord24
