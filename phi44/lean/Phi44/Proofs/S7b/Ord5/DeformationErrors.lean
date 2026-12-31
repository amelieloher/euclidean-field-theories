module

public import Phi44.Proofs.S7b.Ord5.Deformation
public import Phi44.Proofs.S7b.Ord5.ScalarBounds
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
import Phi44.Proofs.S7b.Ord5.EvenBaseEstimate
import Phi44.Proofs.S7b.Ord5.EvenOddEstimate
import Phi44.Proofs.S7b.Ord5.GaussianErrors
import Phi44.Proofs.S7b.Ord5.OddEstimate
import Phi44.Proofs.S7b.Ord5.LocalBounds
import Phi44.Proofs.S7b.Ord5.LocalPieces
import Phi44.Proofs.S7b.Ord5.ConditionalPath
import Phi44.Proofs.S7b.Ord5.Convolution
import Phi44.Proofs.S7b.Ord5.DegreeApplications
import Phi44.Proofs.S7b.Ord5.Geometry

/-!
# Remainders for the mode deformation

The order-three errors of paper lines 1511 and 1513 follow from the
local sizes of the pieces and the cancellations at the Gaussian endpoints.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- A common coefficient for the odd and even remainders. -/
@[expose] public noncomputable def ordFiveErrorCost (C L X Y : ℝ) : ℝ :=
  C * (L ^ 3 + (1 + X) * L ^ 2 +
    (2 + X) * L ^ 3 + 2 * L ^ 2 +
    (1 + X) * Y * L ^ 3 + Y * L ^ 2 + X * L ^ 2 + (1 + X) * X * L ^ 2)

/-- The changes of the fifth derivative along the mode deformation,
with the leading Gaussian odd and even tensors subtracted. -/
public theorem ordFive_deformation_errors
    (hparam : JointCumulant.DerivParameter.Stmt) (hlin : JointCumulant.multilinear.Stmt)
    (hexp : GibbsLaw.ExpMoments.Stmt) (hgauss : GaussianCumulants.Stmt) (hLS : LeonovShiryaev.Stmt)
    {K : AdmConstants} {m : ℕ} {ε ν t : ℝ} {H : TorusField (b * n) → ℝ}
    (hH : IsRegularEnergy H) (hBase : AdmBase K b m (b * n) ε H ν t)
    (hε : ε ∈ Set.Ioc 0 1) (hr : 0 < K.ϱ') (hρ : K.ϱ' ≤ K.ϱ)
    (hΛ : 0 ≤ K.Λ) (hΛ' : 1 ≤ K.Λ') (hς : K.ς ∈ Set.Icc 0 1)
    (φ w : TorusField (b * n)) (hw : IsWeight w) (hAdm : AdmAtField K ε H φ w)
    (z' : TorusField n) (ys : Fin 5 → TorusSite n)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (wbar : TorusField n) (hwbar : IsWeight wbar)
    (hreg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s, |s| ≤ u →
      HasBoundedHigherDerivs (ordFiveDeformation H φ τ u s))
    (hco : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s, |s| ≤ u →
      HessianGE c (conditionalPotential b (ordFiveDeformation H φ τ u s) z'))
    (hW : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s, |s| ≤ u →
      OrdFiveScalarBound K.ϱ' C w wbar (ordFiveDeformation H φ τ u s) z' ys)
    (hLaw : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s, |s| ≤ u →
      ∃ (m : TorusField (b * n)) (S : Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ), S.PosSemidef ∧
        conditionalLaw b (ordFiveDeformation H φ 0 u s) z' =
          (multivariateGaussian (WithLp.toLp 2 m) S).map WithLp.ofLp) :
    let V := ordFiveDeformation H φ
    let f (s : ℝ) := -ordFiveCumulant (V 1 1 s) z' ys (![] : Fin 0 → TorusField (b * n) → ℝ)
    let e := -ordFiveCumulant (V 1 0 0) z' ys (![] : Fin 0 → TorusField (b * n) → ℝ)
    let E := ordFiveRemainder (evenIncrement H φ) {2}
    let M := ordFiveErrorCost C (ordFiveLocalCost K.ϱ') K.Λ' K.Λ
    |(f 1 - f (-1)) / 2 - ordFiveCumulant (V 0 1 0) z' ys ![oddIncrement H φ]| ≤
      M * ε ^ 3 * envGrowth K.ϱ' (fun x => √(wbar x)) ys z' ∧
    |(f 1 + f (-1)) / 2 - e - ordFiveCumulant (V 0 1 0) z' ys ![E]| ≤
      M * ε ^ 3 * envGrowth K.ϱ' wbar ys z' := by
  let V := ordFiveDeformation H φ
  let O := oddIncrement H φ
  let I := evenIncrement H φ
  let Q := ordFiveTaylorTerm H 2
  let D := ordFiveTaylorTerm I 2
  let B := ordFiveRemainder H {2}
  let E := ordFiveRemainder I {2}
  let L := ordFiveLocalCost K.ϱ'
  let X := K.Λ'
  let Y := K.Λ
  let M := ordFiveErrorCost C L X Y
  let f (s : ℝ) := -ordFiveCumulant (V 1 1 s) z' ys (![] : Fin 0 → TorusField (b * n) → ℝ)
  let e := -ordFiveCumulant (V 1 0 0) z' ys (![] : Fin 0 → TorusField (b * n) → ℝ)
  have he (τ u s : ℝ) (z : TorusField (b * n)) :
      V τ u s z = Q z + u * D z + τ * (B z + u * E z + s * O z) :=
    ordFive_deformation_formula hH.1 φ τ u s z
  have I₀ : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have I₁ : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have s₀ : |(0 : ℝ)| ≤ 0 := by simp
  have s₁ : |(0 : ℝ)| ≤ 1 := by norm_num
  have forward (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : |s| ≤ 1 := abs_le.mpr hs
  have subBound {A B : TorusField (b * n) → ℝ} (hA : HasBoundedHigherDerivs A)
      (hB : HasBoundedHigherDerivs B) : HasBoundedHigherDerivs (fun z => A z - B z) := by
    simpa only [neg_one_mul, sub_eq_add_neg, add_comm] using ordFive_bounded_affine hB hA (-1)
  have hD : HasBoundedHigherDerivs D := by
    have hh := subBound (hreg 0 I₀ 1 I₁ 0 s₁) (hreg 0 I₀ 0 I₀ 0 s₀)
    rw [show D = (fun z => V 0 1 0 z - V 0 0 0 z) from by funext z; rw [he, he]; ring]
    exact hh
  have hB : HasBoundedHigherDerivs B := by
    have hh := subBound (hreg 1 I₁ 0 I₀ 0 s₀) (hreg 0 I₀ 0 I₀ 0 s₀)
    rw [show B = (fun z => V 1 0 0 z - V 0 0 0 z) from by funext z; rw [he, he]; ring]
    exact hh
  have hO : HasBoundedHigherDerivs O := by
    have hh := subBound (hreg 1 I₁ 1 I₁ 1 (by norm_num)) (hreg 1 I₁ 1 I₁ 0 s₁)
    rw [show O = (fun z => V 1 1 1 z - V 1 1 0 z) from by funext z; rw [he, he]; ring]
    exact hh
  have hE : HasBoundedHigherDerivs E := by
    have hh := subBound (subBound (hreg 1 I₁ 1 I₁ 0 s₁) (hreg 0 I₀ 1 I₁ 0 s₁)) hB
    rw [show E = (fun z => V 1 1 0 z - V 0 1 0 z - B z) from by funext z; rw [he, he]; ring]
    exact hh
  have hI : ContDiff ℝ ∞ I := by
    rw [show I = (fun z => D z + E z) from by
      funext z
      simp only [E, ordFiveRemainder, sum_singleton, D]
      ring]
    exact hD.contDiff.add hE.contDiff
  have hsm (τ u : ℝ) : ContDiff ℝ ∞ (V τ u 0) := by
    simp_rw [show V τ u 0 = (fun z => Q z + u * D z + τ * (B z + u * E z)) from by
      funext z; rw [he]; ring]
    exact ((ordFive_taylor_smooth H 2).add (hD.contDiff.const_smul u)).add
      ((hB.contDiff.add (hE.contDiff.const_smul u)).const_smul τ)
  have hG (u : ℝ) : HasBoundedHigherDerivs (fun z => B z + u * E z) := by
    simpa only [add_comm] using ordFive_bounded_affine hE hB u
  have hJ (τ : ℝ) : HasBoundedHigherDerivs (fun z => D z + τ * E z) := by
    simpa only [add_comm] using ordFive_bounded_affine hE hD τ
  have hGs (s : ℝ) : HasBoundedHigherDerivs (fun z => B z + E z + s * O z) := by
    have hg := ordFive_bounded_affine hO (hG 1) s
    simpa only [one_mul, add_comm (s * O _)] using hg
  have hsV (s : ℝ) : V 1 1 s = fun z => V 1 1 0 z + s * O z := by
    funext z
    rw [he, he]
    ring
  have htV (τ s : ℝ) : V τ 1 s = fun z => V 0 1 s z + τ * (B z + E z + s * O z) := by
    funext z
    rw [he, he]
    ring
  have htV₀ (τ : ℝ) : V τ 1 0 = fun z => V 0 1 0 z + τ * (B z + E z) := by
    simpa only [zero_mul, add_zero] using htV τ 0
  have hL : 0 ≤ L := by
    unfold L ordFiveLocalCost
    positivity
  have hX : 0 ≤ X := zero_le_one.trans hΛ'
  have hε₀ := hε.1.le
  have hεsq : ε ^ 2 ≤ ε := by
    rw [pow_two]
    exact mul_le_of_le_one_left hε₀ hε.2
  have hεfour : ε ^ 4 ≤ ε ^ 3 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hε₀ _) hε.2
  obtain ⟨hOloc, hO₃loc, hRloc⟩ := ordFive_local_odd hH.1 hAdm hε hr
  obtain ⟨hBloc, hBrloc⟩ := ordFive_local_base hH.1 hH.2.1 hBase hε hr hς.2 hς.1
  have hEloc := ordFive_local_even hH.1 hH.2.1 hAdm hε hr hΛ' hw
  have hDloc := ordFive_local_quadratic hH.1 hr hρ hΛ (fun x => (hw x).1) hAdm.1.2 hI
  have hRl : IsLocalFactor (K.ϱ' / 16) 5 (ε ^ 2 * L) (fun x => √(w x))
      (fun z (_ : Fin 0 → TorusSite (b * n)) => ordFiveRemainder O {3} z) :=
    ordFive_local_mono hRloc
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) (Real.sqrt_le_one.mpr hε.2)) hL)
      (fun _ => Real.sqrt_nonneg _) (fun _ => le_rfl)
  have hOun : IsLocalFactor (K.ϱ' / 16) 5 (ε * L) 1 (fun z (_ : Fin 0 → TorusSite (b * n)) => O z) :=
    ordFive_local_mono hOloc le_rfl (fun _ => Real.sqrt_nonneg _) (fun x => Real.sqrt_le_one.mpr (hw x).2)
  have hEun : IsLocalFactor (K.ϱ' / 16) 5 ((X * ε ^ 2) * L) 1 (fun z (_ : Fin 0 → TorusSite (b * n)) => E z) :=
    ordFive_local_mono hEloc le_rfl (fun x => (hw x).1) (fun x => (hw x).2)
  have hGloc (u : ℝ) (hu' : u ∈ Set.Icc (0 : ℝ) 1) :
      IsLocalFactor (K.ϱ' / 16) 5 ((1 + X) * ε ^ 2 * L) 1
        (fun z (_ : Fin 0 → TorusSite (b * n)) => B z + u * E z) := by
    have h := ordFive_local_affine hE.contDiff hB.contDiff hEun hBloc u
    have hs : |u| * (X * ε ^ 2 * L) + ε ^ 2 * L ≤ (1 + X) * ε ^ 2 * L := by
      have hpos : 0 ≤ X * ε ^ 2 * L := by positivity
      rw [abs_of_nonneg hu'.1]
      calc
        u * (X * ε ^ 2 * L) + ε ^ 2 * L ≤ X * ε ^ 2 * L + ε ^ 2 * L :=
          add_le_add (mul_le_of_le_one_left hpos hu'.2) le_rfl
        _ = (1 + X) * ε ^ 2 * L := by ring
    simpa only [add_comm (u * E _)] using ordFive_local_mono h hs (fun _ => zero_le_one) (fun _ => le_rfl)
  have hGsloc (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
      IsLocalFactor (K.ϱ' / 16) 5 ((2 + X) * ε * L) 1
        (fun z (_ : Fin 0 → TorusSite (b * n)) => B z + E z + s * O z) := by
    have h := ordFive_local_affine hO.contDiff (hG 1).contDiff hOun (hGloc 1 I₁) s
    have hs' : |s| * (ε * L) + (1 + X) * ε ^ 2 * L ≤ (2 + X) * ε * L := by
      calc
        _ ≤ ε * L + (1 + X) * ε * L :=
          add_le_add (mul_le_of_le_one_left (by positivity) (forward s hs))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεsq (by positivity)) hL)
        _ = _ := by ring
    simpa only [one_mul, add_comm (s * O _)] using ordFive_local_mono h hs' (fun _ => zero_le_one) (fun _ => le_rfl)
  have hGauss (u : ℝ) (hu' : u ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) (hs : |s| ≤ u) :=
    hexp (TorusSite (b * n)) (conditionalPotential b (V 0 u s) z') c hc
      (((ordFive_potential_hessian (hreg 0 I₀ u hu' s hs).contDiff z').1).of_le (by simp))
      (hco 0 I₀ u hu' s hs)
  have hquad₁ (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
      |ordFiveCumulant (V 0 1 s) z' ys ![O, O]| ≤
        (2 * C * ((ε ^ 2 * L) * (ε * L))) * envGrowth K.ϱ' wbar ys z' := by
    obtain ⟨m, S, hS, hLaw'⟩ := hLaw 1 I₁ s (forward s hs)
    obtain ⟨hd, _, hm⟩ := hGauss 1 I₁ s (forward s hs)
    exact ordFive_gaussian_odd_pair hgauss hLS hlin hLaw' hS hd.isProbabilityMeasure hm
      (hW 0 I₀ 1 I₁ s (forward s hs)) O (ordFive_hasExpGrowth hO) hOloc hO₃loc hRl
  have hquad₀ (u : ℝ) (hu' : u ∈ Set.Icc (0 : ℝ) 1) :
      |ordFiveCumulant (V 0 u 0) z' ys ![D, B]| ≤
        C * ((Y * L) * (ε ^ 3 * L)) * envGrowth K.ϱ' wbar ys z' := by
    have hs : |(0 : ℝ)| ≤ u := abs_zero.trans_le hu'.1
    obtain ⟨m, S, hS, hLaw'⟩ := hLaw u hu' 0 hs
    obtain ⟨hd, _, hm⟩ := hGauss u hu' 0 hs
    exact ordFive_gaussian_base_pair hgauss hLS hlin hLaw' hS hd.isProbabilityMeasure hm
      (hW 0 I₀ u hu' 0 hs) I H (ordFive_hasExpGrowth hB) hDloc hBrloc
  have hzero (u : ℝ) (hu' : u ∈ Set.Icc (0 : ℝ) 1) :
      ordFiveCumulant (V 0 u 0) z' ys (![] : Fin 0 → TorusField (b * n) → ℝ) = 0 := by
    have hs : |(0 : ℝ)| ≤ u := abs_zero.trans_le hu'.1
    obtain ⟨m, S, hS, hLaw'⟩ := hLaw u hu' 0 hs
    obtain ⟨_, _, hm⟩ := hGauss u hu' 0 hs
    unfold ordFiveCumulant
    rw [hLaw']
    have h := ordFive_gaussian_taylor_zero hgauss hLS hlin m S hS (fun a => hLaw' ▸ hm a)
      (![] : Fin 0 → ℕ) (by decide) (![] : Fin 0 → TorusField (b * n) → ℝ) ys
    have heq : (fun i : Fin 0 => ordFiveTaylorTerm ((![] : Fin 0 → TorusField (b * n) → ℝ) i)
        ((![] : Fin 0 → ℕ) i)) = ![] := funext fun i => i.elim0
    rwa [heq] at h
  have hOdd := ordFive_odd_error hparam (fun τ s => V τ 1 s) O (fun z => B z + E z)
    hsV htV₀ (hsm 0 1) (hsm 1 1) hO
    (by simpa only [one_mul] using hG 1) hc z' ys
    (fun s hs => hco 1 I₁ 1 I₁ s (forward s hs)) (fun τ ht => hco τ ht 1 I₁ 0 s₁)
    hw (fun s hs => hW 1 I₁ 1 I₁ s (forward s hs)) (fun τ ht => hW τ ht 1 I₁ 0 s₁)
    hOloc (by simpa only [one_mul] using hGloc 1 I₁)
  have hEvenOdd := ordFive_even_odd_error hparam (fun τ s => V τ 1 s) O
    (fun s z => B z + E z + s * O z) hsV htV
    (fun s hs => (hreg 0 I₀ 1 I₁ s (forward s hs)).contDiff) (hsm 1 1)
    hO (fun s _ => hGs s) hc z' ys
    (fun τ ht s hs => hco τ ht 1 I₁ s (forward s hs))
    (fun τ ht s hs => hW τ ht 1 I₁ s (forward s hs)) hOloc hGsloc hquad₁
  have hEvenBase := ordFive_even_base_error hparam hlin hexp (fun τ u => V τ u 0) D B E
    (fun τ u z => by rw [he, he 0 0 0]; ring) hsm hG (fun τ _ => hJ τ) hD hB hE hc z' ys
    (fun τ ht u hu => hco τ ht u hu 0 (abs_zero.trans_le hu.1))
    (fun τ ht u hu => hW τ ht u hu 0 (abs_zero.trans_le hu.1))
    hDloc hBloc hEloc hGloc ((hzero 1 I₁).trans (hzero 0 I₀).symm) hquad₀
  have hsOdd : C * ((ε * L) * (ε * L) * (ε * L)) + C * ((1 + X) * ε ^ 2 * L * (ε * L)) ≤ M * ε ^ 3 := by
    calc
      _ = C * (L ^ 3 + (1 + X) * L ^ 2) * ε ^ 3 := by ring
      _ ≤ _ := by
        let R := (2 + X) * L ^ 3 + 2 * L ^ 2 +
          (1 + X) * Y * L ^ 3 + Y * L ^ 2 + X * L ^ 2 + (1 + X) * X * L ^ 2
        have hR : 0 ≤ R := by unfold R; positivity
        have hM : M = C * (L ^ 3 + (1 + X) * L ^ 2 + R) := by
          unfold M ordFiveErrorCost R
          ring
        rw [hM]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR) hC)
          (pow_nonneg hε₀ _)
  have hsEven : (C * ((2 + X) * ε * L * (ε * L) * (ε * L)) +
      2 * C * (ε ^ 2 * L * (ε * L))) +
      (C * ((1 + X) * ε ^ 2 * L * (Y * L) * (ε ^ 2 * L)) +
        C * (Y * L * (ε ^ 3 * L)) + C * (X * ε ^ 2 * L * (ε ^ 2 * L)) +
        C * ((1 + X) * ε ^ 2 * L * (X * ε ^ 2 * L))) ≤ M * ε ^ 3 := by
    calc
      _ = C * (((2 + X) * L ^ 3 + 2 * L ^ 2 + Y * L ^ 2) * ε ^ 3 +
        ((1 + X) * Y * L ^ 3 + X * L ^ 2 + (1 + X) * X * L ^ 2) * ε ^ 4) := by ring
      _ ≤ C * (((2 + X) * L ^ 3 + 2 * L ^ 2 + Y * L ^ 2) * ε ^ 3 +
        ((1 + X) * Y * L ^ 3 + X * L ^ 2 + (1 + X) * X * L ^ 2) * ε ^ 3) := by
        gcongr
      _ ≤ _ := by
        unfold M ordFiveErrorCost
        have hextra : 0 ≤ C * (L ^ 3 + (1 + X) * L ^ 2) * ε ^ 3 := by positivity
        linarith only [hextra, show
          C * (L ^ 3 + (1 + X) * L ^ 2 + (2 + X) * L ^ 3 + 2 * L ^ 2 +
            (1 + X) * Y * L ^ 3 + Y * L ^ 2 + X * L ^ 2 + (1 + X) * X * L ^ 2) * ε ^ 3 =
          C * (((2 + X) * L ^ 3 + 2 * L ^ 2 + Y * L ^ 2) * ε ^ 3 +
            ((1 + X) * Y * L ^ 3 + X * L ^ 2 + (1 + X) * X * L ^ 2) * ε ^ 3) +
          C * (L ^ 3 + (1 + X) * L ^ 2) * ε ^ 3 by ring]
  constructor
  · exact hOdd.trans (mul_le_mul_of_nonneg_right hsOdd
      (ordFive_growth_nonneg (fun _ => Real.sqrt_nonneg _) _ _))
  · let G := ordFiveCumulant (V 0 1 0) z' ys ![E]
    change |(f 1 + f (-1)) / 2 - e - G| ≤ M * ε ^ 3 * envGrowth K.ϱ' wbar ys z'
    have hAdd : (f 1 + f (-1)) / 2 - e - G =
        ((f 1 + f (-1)) / 2 - f 0) + (f 0 - e - G) := by ring
    rw [hAdd]
    have hEvenBase' : |f 0 - e - G| ≤
        (C * ((1 + X) * ε ^ 2 * L * (Y * L) * (ε ^ 2 * L)) +
          C * (Y * L * (ε ^ 3 * L)) + C * (X * ε ^ 2 * L * (ε ^ 2 * L)) +
          C * ((1 + X) * ε ^ 2 * L * (X * ε ^ 2 * L))) * envGrowth K.ϱ' wbar ys z' := by
      simpa only [f, e, G, sub_neg_eq_add] using hEvenBase
    refine (abs_add_le _ _).trans ((add_le_add hEvenOdd hEvenBase').trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hsEven (ordFive_growth_nonneg (fun x => (hwbar x).1) _ _)

end Phi44.Proofs
