module

public import Phi44.Proofs.S7b.Ord24.ScalarBounds
public import Phi44.Proofs.S7b.Ord5.Deformation
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Phi44.Proofs.S7b.Ord5.Mixtures
import Phi44.Proofs.S7b.Ord24.OddQuartic
import Phi44.Proofs.S7b.Ord5.LocalPieces
import Phi44.Proofs.S7b.Ord5.LocalBounds
import Mathlib.Tactic.Ring

/-!
# The quartic odd-path error at the mode deformation

This instantiates the odd-path comparison in paper line 1485
with the local sizes of Step 2.
-/

open Filter MeasureTheory Set
open scoped Matrix ContDiff

namespace Phi44.Proofs.Ord24

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- At fixed parameters, the odd-path integral is half the Gaussian
cubic-cubic term plus an error of order three in the size. -/
public theorem quarticOddPath (hparam : JointCumulant.DerivParameter.Stmt)
    (hlin : JointCumulant.multilinear.Stmt)
    {K : AdmConstants} {m : ℕ} {ε ν t : ℝ} {H : TorusField (b * n) → ℝ}
    (hH : IsRegularEnergy H) (hBase : AdmBase K b m (b * n) ε H ν t)
    (hε : ε ∈ Set.Ioc 0 1) (hr : 0 < K.ϱ') (hΛ' : 1 ≤ K.Λ')
    (hς : K.ς ∈ Set.Icc 0 1)
    (φ w : TorusField (b * n)) (hw : IsWeight w) (hAdm : AdmAtField K ε H φ w)
    (ys : Fin 4 → TorusSite n)
    {c C : ℝ} (hc : 0 < c) (_hC : 0 ≤ C) (wbar : TorusField n) (_hwbar : IsWeight wbar)
    (hreg : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasBoundedHigherDerivs (ordFiveDeformation H φ τ 1 s))
    (hco : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HessianGE c (conditionalPotential b (ordFiveDeformation H φ τ 1 s) 0))
    (hW : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ScalarBound K.ϱ' (4 * K.ϱ') C w wbar (ordFiveDeformation H φ τ 1 s) 0 ys)
    (hprob : IsProbabilityMeasure (conditionalLaw b (ordFiveDeformation H φ 0 1 0) 0))
    (hm : ∀ a : ℝ, Integrable (fun z : TorusField (b * n) => Real.exp (a * ‖z‖))
      (conditionalLaw b (ordFiveDeformation H φ 0 1 0) 0)) :
    let V := fun τ s => ordFiveDeformation H φ τ 1 s
    let O := oddIncrement H φ
    let T := ordFiveTaylorTerm O 3
    let L := ordFiveLocalCost K.ϱ'
    |(∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s, observedCumulant (V 1 t) 0 ys ![O, O]) -
      observedCumulant (V 0 0) 0 ys ![T, T] / 2| ≤
      (C * ((2 + K.Λ') * L ^ 3 + 2 * L ^ 2) / 2) * ε ^ 3 * envGrowth (4 * K.ϱ') wbar ys 0 := by
  let V := fun τ s => ordFiveDeformation H φ τ 1 s
  let O := oddIncrement H φ
  let T := ordFiveTaylorTerm O 3
  let I := evenIncrement H φ
  let B := ordFiveRemainder H {2}
  let E := ordFiveRemainder I {2}
  let D := fun s z => B z + E z + s * O z
  let L := ordFiveLocalCost K.ϱ'
  let X := K.Λ'
  let q := (2 + X) * ε * L
  have I₀ : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have I₁ : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have he (τ s : ℝ) (z : TorusField (b * n)) :
      V τ s z = ordFiveQuadratic H φ 1 z + τ * D s z := by
    unfold V D
    have H := ordFive_deformation_formula hH.1 φ τ 1 s z
    have H₀ := ordFive_deformation_formula hH.1 φ 0 1 s z
    simp only [one_mul] at H
    rw [H]
    simpa [B, E, I, O, ordFiveDeformation] using congrArg (· + τ * (B z + E z + s * O z)) H₀.symm
  have hVconst (s : ℝ) : V 0 s = V 0 0 := by
    funext z
    rw [he, he, zero_mul, zero_mul]
  have subBound {A B : TorusField (b * n) → ℝ} (hA : HasBoundedHigherDerivs A)
      (hB : HasBoundedHigherDerivs B) : HasBoundedHigherDerivs (fun z => A z - B z) := by
    simpa only [neg_one_mul, sub_eq_add_neg, add_comm] using ordFive_bounded_affine hB hA (-1)
  have hD (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasBoundedHigherDerivs (D s) := by
    have hh := subBound (hreg 1 I₁ s hs) (hreg 0 I₀ s hs)
    rw [show D s = (fun z => V 1 s z - V 0 s z) from by funext z; rw [he, he]; ring]
    exact hh
  have hO : HasBoundedHigherDerivs O := by
    have hh := subBound (hD 1 I₁) (hD 0 I₀)
    rw [show O = (fun z => D 1 z - D 0 z) from by funext z; unfold D; ring]
    exact hh
  have hBE : HasBoundedHigherDerivs (fun z => B z + E z) := by
    simpa only [D, zero_mul, add_zero] using hD 0 I₀
  obtain ⟨hOloc, hTloc, hRloc⟩ := ordFive_local_odd hH.1 hAdm hε hr
  have hOun : IsLocalFactor (K.ϱ' / 16) 5 (ε * L) 1
      (fun z (_ : Fin 0 → TorusSite (b * n)) => O z) :=
    ordFive_local_mono hOloc le_rfl (fun _ => Real.sqrt_nonneg _) (fun x => Real.sqrt_le_one.mpr (hw x).2)
  have hE := ordFive_local_even hH.1 hH.2.1 hAdm hε hr hΛ' hw
  have hEun : IsLocalFactor (K.ϱ' / 16) 5 (X * ε ^ 2 * L) 1
      (fun z (_ : Fin 0 → TorusSite (b * n)) => E z) :=
    ordFive_local_mono hE le_rfl (fun x => (hw x).1) (fun x => (hw x).2)
  have hB := (ordFive_local_base hH.1 hH.2.1 hBase hε hr hς.2 hς.1).1
  have hL : 0 ≤ L := by unfold L ordFiveLocalCost; positivity
  have hIsm : ContDiff ℝ ∞ I :=
    ((((hH.1.comp (contDiff_const.add contDiff_id)).add
      (hH.1.comp (contDiff_const.sub contDiff_id))).div_const _).sub contDiff_const).sub hH.1 |>.add contDiff_const
  have hBEₗ : IsLocalFactor (K.ϱ' / 16) 5 ((1 + X) * ε ^ 2 * L) 1
      (fun z (_ : Fin 0 → TorusSite (b * n)) => B z + E z) := by
    have h := ordFive_local_affine (ordFive_remainder_smooth hIsm {2}) (ordFive_remainder_smooth hH.1 {2}) hEun hB 1
    have heq : |(1 : ℝ)| * (X * ε ^ 2 * L) + ε ^ 2 * L = (1 + X) * ε ^ 2 * L := by rw [abs_one]; ring
    convert h using 1
    · exact heq.symm
    · funext z xs
      simp only [one_mul, add_comm, B, E]
  have hεsq : ε ^ 2 ≤ ε := by rw [pow_two]; exact mul_le_of_le_one_left hε.1.le hε.2
  have hGloc (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      IsLocalFactor (K.ϱ' / 16) 5 q 1 (fun z (_ : Fin 0 → TorusSite (b * n)) => D s z) := by
    have h := ordFive_local_affine hO.contDiff hBE.contDiff hOun hBEₗ s
    have hh : |s| * (ε * L) + (1 + X) * ε ^ 2 * L ≤ q := by
      rw [abs_of_nonneg hs.1]
      calc
        _ ≤ ε * L + (1 + X) * ε * L :=
          add_le_add (mul_le_of_le_one_left (by positivity [hε.1.le]) hs.2)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεsq (by unfold X; linarith)) hL)
        _ = _ := by unfold q; ring
    simpa only [D, add_comm (s * O _)] using ordFive_local_mono h hh (fun _ => zero_le_one) (fun _ => le_rfl)
  have hRl : IsLocalFactor (K.ϱ' / 16) 5 (ε ^ 2 * L) (fun x => √(w x))
      (fun z (_ : Fin 0 → TorusSite (b * n)) => ordFiveRemainder O {3} z) :=
    ordFive_local_mono hRloc
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) (Real.sqrt_le_one.mpr hε.2)) hL)
      (fun _ => Real.sqrt_nonneg _) (fun _ => le_rfl)
  have hu := oddQuarticError hparam hlin V O D (fun τ s => by funext z; rw [he, he 0 s z]; ring)
    (fun s => by funext z; rw [he, he 1 0 z]; unfold D; ring)
    (fun s hs => (hreg 0 I₀ s hs).contDiff) (hreg 1 I₁ 0 I₀).contDiff hD hO hVconst
    hc 0 ys hco hprob hm hW hGloc hOloc hTloc hRl
  refine hu.trans_eq ?_
  unfold L q X
  ring

end Phi44.Proofs.Ord24
