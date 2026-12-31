module

public import Phi44.Proofs.S7b.Ord24.ScalarBounds
public import Phi44.Proofs.S7b.Ord5.Deformation
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord24.BaseSize
import Phi44.Proofs.S7b.Ord24.EvenBaseError
import Phi44.Proofs.S7b.Ord5.LocalPieces
import Phi44.Proofs.S7b.Ord5.LocalBounds
import Phi44.Proofs.S7b.Ord5.Geometry
import Mathlib.Tactic.Ring

/-!
# Size of the weighted even-path errors

The interpolation in e.even (paper lines 1469–1477) has a leading
Gaussian endpoint difference, an even cumulant, and the error bounded here.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b n k : ℕ} [NeZero b] [NeZero n]

/-- At fixed parameters, the even-path error is bounded by the
weighted cumulant sizes. The base factor retains its small quartic
coefficient to give the one-sided estimate. -/
public theorem evenDeformationError (hparam : JointCumulant.DerivParameter.Stmt)
    (hlin : JointCumulant.multilinear.Stmt) (hexp : GibbsLaw.ExpMoments.Stmt)
    {K : AdmConstants} {m : ℕ} {ε ν t : ℝ} {H : TorusField (b * n) → ℝ}
    (hH : IsRegularEnergy H) (hBase : AdmBase K b m (b * n) ε H ν t)
    (hε : ε ∈ Set.Ioc 0 1) (hr : 0 < K.ϱ') (hρ : K.ϱ' ≤ K.ϱ)
    (hΛ : 0 ≤ K.Λ) (hΛ' : 1 ≤ K.Λ')
    (φ w : TorusField (b * n)) (hw : IsWeight w) (hAdm : AdmAtField K ε H φ w)
    (p : TorusField n) (ys : Fin k → TorusSite n) (hk : 1 ≤ k) (hkmax : k ≤ 4)
    {c C R : ℝ} (hc : 0 < c) (wbar : TorusField n)
    (hreg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasBoundedHigherDerivs (ordFiveDeformation H φ τ u 0))
    (hco : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HessianGE c (conditionalPotential b (ordFiveDeformation H φ τ u 0) p))
    (hW : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ScalarBound K.ϱ' R C w wbar (ordFiveDeformation H φ τ u 0) p ys) :
    let V := fun τ u => ordFiveDeformation H φ τ u 0
    let L := ordFiveLocalCost K.ϱ'
    let d := K.Λ * L
    let a := K.Λ' * ε ^ 2 * L
    let t := (K.ς ^ 2 * ε ^ 2 + ε ^ 3) * L
    let q := t + a
    let E := ordFiveRemainder (evenIncrement H φ) {2}
    |(-observedCumulant (V 1 1) p ys ![] + observedCumulant (V 1 0) p ys ![]) -
        (-observedCumulant (V 0 1) p ys ![] + observedCumulant (V 0 0) p ys ![]) -
        observedCumulant (V 0 1) p ys ![E]| ≤
      (C * (q * d * t) + C * (d * t) + C * (a * t) + C * (q * a)) * envGrowth R wbar ys p := by
  let V := fun τ u => ordFiveDeformation H φ τ u 0
  let I := evenIncrement H φ
  let Q := ordFiveTaylorTerm H 2
  let D := ordFiveTaylorTerm I 2
  let B := ordFiveRemainder H {2}
  let E := ordFiveRemainder I {2}
  let L := ordFiveLocalCost K.ϱ'
  let a := K.Λ' * ε ^ 2 * L
  let d := K.Λ * L
  let t := (K.ς ^ 2 * ε ^ 2 + ε ^ 3) * L
  let q := t + a
  have he (τ u : ℝ) (z : TorusField (b * n)) :
      V τ u z = Q z + u * D z + τ * (B z + u * E z) := by
    simpa only [V, Q, D, B, E, I, add_zero, zero_mul] using ordFive_deformation_formula hH.1 φ τ u 0 z
  have I₀ : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have I₁ : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have subBound {A B : TorusField (b * n) → ℝ} (hA : HasBoundedHigherDerivs A)
      (hB : HasBoundedHigherDerivs B) : HasBoundedHigherDerivs (fun z => A z - B z) := by
    simpa only [neg_one_mul, sub_eq_add_neg, add_comm] using ordFive_bounded_affine hB hA (-1)
  have hD : HasBoundedHigherDerivs D := by
    have hh := subBound (hreg 0 I₀ 1 I₁) (hreg 0 I₀ 0 I₀)
    rw [show D = (fun z => V 0 1 z - V 0 0 z) from by funext z; rw [he, he]; ring]
    exact hh
  have hB : HasBoundedHigherDerivs B := by
    have hh := subBound (hreg 1 I₁ 0 I₀) (hreg 0 I₀ 0 I₀)
    rw [show B = (fun z => V 1 0 z - V 0 0 z) from by funext z; rw [he, he]; ring]
    exact hh
  have hE : HasBoundedHigherDerivs E := by
    have hh := subBound (subBound (hreg 1 I₁ 1 I₁) (hreg 0 I₀ 1 I₁)) hB
    rw [show E = (fun z => V 1 1 z - V 0 1 z - B z) from by funext z; rw [he, he]; ring]
    exact hh
  have hI : ContDiff ℝ ∞ I := by
    rw [show I = (fun z => D z + E z) from by
      funext z
      simp only [E, ordFiveRemainder, sum_singleton, D]
      ring]
    exact hD.contDiff.add hE.contDiff
  have hsm (τ u : ℝ) : ContDiff ℝ ∞ (V τ u) := by
    rw [show V τ u = (fun z => Q z + u * D z + τ * (B z + u * E z)) from funext (he τ u)]
    exact ((ordFive_taylor_smooth H 2).add (hD.contDiff.const_smul u)).add
      ((hB.contDiff.add (hE.contDiff.const_smul u)).const_smul τ)
  have hG (u : ℝ) : HasBoundedHigherDerivs (fun z => B z + u * E z) := by
    simpa only [add_comm] using ordFive_bounded_affine hE hB u
  have hJ (τ : ℝ) : HasBoundedHigherDerivs (fun z => D z + τ * E z) := by
    simpa only [add_comm] using ordFive_bounded_affine hE hD τ
  have hBloc : IsLocalFactor (K.ϱ' / 16) 5 t 1 (fun z (_ : Fin 0 → TorusSite (b * n)) => B z) :=
    baseRemainderSize hH.1 hH.2.1 hBase hε.1.le hr
  have hEloc : IsLocalFactor (K.ϱ' / 16) 5 a w (fun z (_ : Fin 0 → TorusSite (b * n)) => E z) :=
    ordFive_local_even hH.1 hH.2.1 hAdm hε hr hΛ' hw
  have hDloc : IsLocalFactor (K.ϱ' / 16) 5 d w (fun z (_ : Fin 0 → TorusSite (b * n)) => D z) :=
    ordFive_local_quadratic hH.1 hr hρ hΛ (fun x => (hw x).1) hAdm.1.2 hI
  have hEun : IsLocalFactor (K.ϱ' / 16) 5 a 1 (fun z (_ : Fin 0 → TorusSite (b * n)) => E z) :=
    ordFive_local_mono hEloc le_rfl (fun x => (hw x).1) (fun x => (hw x).2)
  have hGloc (u : ℝ) (hu' : u ∈ Set.Icc (0 : ℝ) 1) :
      IsLocalFactor (K.ϱ' / 16) 5 q 1 (fun z (_ : Fin 0 → TorusSite (b * n)) => B z + u * E z) := by
    have h := ordFive_local_affine hE.contDiff hB.contDiff hEun hBloc u
    have hs : |u| * a + t ≤ q := by
      rw [abs_of_nonneg hu'.1]
      exact (add_le_add_left (mul_le_of_le_one_left hEloc.nonneg hu'.2) t).trans_eq (add_comm a t)
    simpa only [add_comm (u * E _)] using ordFive_local_mono h hs (fun _ => zero_le_one) (fun _ => le_rfl)
  have hquad (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      |observedCumulant (V 0 u) p ys ![D, B]| ≤ C * (d * t) * envGrowth R wbar ys p := by
    have hD' : IsLocalFactor (K.ϱ' / 16) 5 d (fun x => w x ^ (1 : ℝ))
        (fun z (_ : Fin 0 → TorusSite (b * n)) => D z) := by simpa only [Real.rpow_one] using hDloc
    have hB' : IsLocalFactor (K.ϱ' / 16) 5 t (fun x => w x ^ (0 : ℝ))
        (fun z (_ : Fin 0 → TorusSite (b * n)) => B z) := by
      simpa only [Real.rpow_zero, show (fun _ : TorusSite (b * n) => (1 : ℝ)) = (1 : TorusField (b * n)) from rfl]
        using hBloc
    simpa only [add_zero, Real.rpow_one] using bound_pair (hW 0 I₀ u hu)
      (Or.inr (Or.inr rfl)) (Or.inl rfl) (by norm_num : (1 : ℝ) + 0 ≤ 1) hD' hB'
  exact evenBaseError hparam hlin hexp V D B E (fun τ u z => by rw [he, he 0 0 z]; ring)
    hsm hG (fun τ _ => hJ τ) hD hB hE hc p ys hk hkmax hco hW hDloc hBloc hEloc hGloc hquad

end Phi44.Proofs.Ord24
