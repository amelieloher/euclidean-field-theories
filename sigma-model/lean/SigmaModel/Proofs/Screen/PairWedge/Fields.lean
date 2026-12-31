module

public import SigmaModel.Proofs.Cost.ExteriorTwo.LocalTensor
public import SigmaModel.Proofs.FormCalc.Score.ComplexPair
public import SigmaModel.Proofs.Screen.SeparatedDual.Pairing
public import SigmaModel.Proofs.FormCalc.Labels.LabelBasis
import Mathlib.Tactic.FinCases

/-! Supported rotation fields and their complex classes, L5906 and L5952–L5958. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.ScreenPairWedge

open FormCalc Bg CostExteriorTwo

variable {n t w : ℕ}

noncomputable section

/-- The complex two-form for a tile pair. -/
@[expose] def wedgeField (D E : Finset (Site t w)) (A B : Matrix (Fin n) (Fin n) ℝ)
    (q : Config (Site t w) n) (I : Idx (Site t w) n 2) : ℂ :=
  (wedgeArr (supportedRotation D A q) (supportedRotation E B q) I : ℝ)

theorem wedgeField_expansion (D E : Finset (Site t w)) (A B : Matrix (Fin n) (Fin n) ℝ)
    (q : Config (Site t w) n) (I : Idx (Site t w) n 2) :
    wedgeField D E A B q I =
      (↑(∑ x ∈ D, ∑ y ∈ E, screenRotationWedge x y A B q I) : ℂ) := by
  classical
  have hs (D : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ)
      (z : Site t w × Fin n) :
      ∑ x ∈ D, (if z.1 = x then rotField A q z.1 z.2 else 0) =
        supportedRotation D A q z := by
    simp [supportedRotation, eq_comm]
  unfold wedgeField
  congr 1
  let a (x : Site t w) (z : Site t w × Fin n) :=
    if z.1 = x then rotField A q z.1 z.2 else 0
  let b (y : Site t w) (z : Site t w × Fin n) :=
    if z.1 = y then rotField B q z.1 z.2 else 0
  have he (x y : Site t w) : screenRotationWedge x y A B q I =
      a x (I 0) * b y (I 1) - a x (I 1) * b y (I 0) := by
    simp only [screenRotationWedge, rotArr, oneArr, wedgeArr, wedgeCoeffs,
      RCLike.ofReal_real_eq_id, id_eq, a, b, ite_mul, one_mul, zero_mul, rotField]
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  change _ = (∑ x ∈ D, a x (I 0)) * (∑ y ∈ E, b y (I 1)) -
    (∑ x ∈ D, a x (I 1)) * (∑ y ∈ E, b y (I 0))
  simp only [a, b, hs, wedgeArr, wedgeCoeffs]

theorem wedge_continuous (D E : Finset (Site t w)) (A B : Matrix (Fin n) (Fin n) ℝ)
    (I : Idx (Site t w) n 2) : Continuous fun q => wedgeField D E A B q I := by
  unfold wedgeField wedgeArr wedgeCoeffs
  exact Complex.continuous_ofReal.comp
    (((supportedRotation_continuous D A _).mul (supportedRotation_continuous E B _)).sub
      ((supportedRotation_continuous D A _).mul (supportedRotation_continuous E B _)))

/-- Casting a real alternating tangent array to complex preserves the fibre conditions. -/
theorem fibre_ofReal {ι : Type} [Fintype ι] (q : Config ι n) (p : ℕ)
    (W : Idx ι n p → ℝ) (h : arr W ∈ fibre ℝ q p) :
    arr (fun I => (W I : ℂ)) ∈ fibre ℂ q p := by
  obtain ⟨ha, ht⟩ := h
  constructor
  · intro I k l hkl
    have e := ha I k l hkl
    simp only [arr, WithLp.ofLp_toLp, RCLike.ofReal_real_eq_id] at e ⊢
    let a : ℝ := (Real.sqrt (p.factorial : ℝ))⁻¹
    change (a : ℂ) * (W (I ∘ Equiv.swap k l) : ℂ) = -((a : ℂ) * (W I : ℂ))
    change a * W (I ∘ Equiv.swap k l) = -(a * W I) at e
    exact_mod_cast e
  · intro I k z
    have e := ht I k z
    let a : ℝ := (Real.sqrt (p.factorial : ℝ))⁻¹
    change (∑ i, ((q z : Amb n) i : ℂ) *
        ((a : ℂ) * (W (Function.update I k (z, i)) : ℂ))) = 0
    change (∑ i, (q z : Amb n) i * (a * W (Function.update I k (z, i)))) = 0 at e
    exact_mod_cast e

theorem wedge_fibre_complex (D E : Finset (Site t w)) (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.transpose = -A) (hB : B.transpose = -B)
    (Z : Finset (Site t w)) (η : Config (Site t w) n) (q : Config Z n) :
    arr (boxArr Z (wedgeField D E A B) η q) ∈ fibre ℂ q 2 := by
  apply fibre_ofReal
  exact supportedWedge_fibre Z D E A B hA hB η q

theorem wedge_support (D E : Finset (Site t w)) (A B : Matrix (Fin n) (Fin n) ℝ)
    (q : Config (Site t w) n) (I : Idx (Site t w) n 2)
    (h : wedgeField D E A B q I ≠ 0) :
    ((I 0).1 ∈ D ∧ (I 1).1 ∈ E) ∨ ((I 1).1 ∈ D ∧ (I 0).1 ∈ E) := by
  classical
  by_contra! hn
  apply h
  obtain ⟨h₁, h₂⟩ := hn
  have h₁' : supportedRotation D A q (I 0) * supportedRotation E B q (I 1) = 0 := by
    by_cases h₀ : (I 0).1 ∈ D
    · simp [supportedRotation, h₁ h₀]
    · simp [supportedRotation, h₀]
  have h₂' : supportedRotation D A q (I 1) * supportedRotation E B q (I 0) = 0 := by
    by_cases h₀ : (I 1).1 ∈ D
    · simp [supportedRotation, h₂ h₀]
    · simp [supportedRotation, h₀]
  simp [wedgeField, wedgeArr, wedgeCoeffs, h₁', h₂']

/-- Rotation classes obtained by casting a real field have the same norm. -/
theorem complex_class_cost (hComplex : FormComplexify.Stmt)
    {ι : Type} [Fintype ι] {ν : Measure (Config ι n)} [IsFiniteMeasure ν]
    (p : ℕ) (W : Config ι n → Idx ι n p → ℝ)
    (R : FormSp ℝ ν p) (C : FormSp ℂ ν p)
    (hR : IsClass R W) (hC : IsClass C (fun q I => (W q I : ℂ))) (w : ι → ℝ) :
    ‖C‖ ^ 2 = ‖R‖ ^ 2 ∧ minCost w C = minCost w R := by
  have he : ∀ᵐ q ∂ν, ∀ J : Idx ι n p, C.val q J =
      (R.val q J : ℂ) + Complex.I * (((0 : FormSp ℝ ν p).val q J : ℝ) : ℂ) := by
    filter_upwards [hR, hC, Lp.coeFn_zero (E := Arr ℝ ι n p) (p := 2) (μ := ν)] with q hr hc hz
    intro J
    rw [hr, hc]
    change arr (fun I => (W q I : ℂ)) J =
      (arr (W q) J : ℂ) + Complex.I * ((0 : Lp (Arr ℝ ι n p) 2 ν) q J : ℂ)
    rw [hz]
    simp [arr]
  obtain ⟨cast, _, hcast, hnorm, _⟩ := hComplex ι n p ν
  have heq : cast p (R, 0) = C := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hcast p (R, 0), he] with q hq he'
    apply PiLp.ext
    intro J
    exact (hq J).trans (he' J).symm
  constructor
  · rw [← heq, hnorm]
    simp
  · unfold minCost
    rw [minPair_complex_sq hComplex w C R 0 he]
    rw [show minPair (extGraph ℝ ν w p) 0 = 0 by
      unfold minPair
      change (extGraph ℝ ν w p).starProjection 0 = 0
      exact map_zero _]
    simp

/-- Supported rotations are the arrays from the subdivision statement. -/
theorem supportedField_eq_rotArr (D : Finset (Site t w)) (A : Matrix (Fin n) (Fin n) ℝ) :
    supportedField D A = rotArr (fun x => if x ∈ D then 1 else 0) fun _ => A := by
  funext q I
  by_cases h : (I 0).1 ∈ D <;> simp [supportedField, supportedRotation, rotArr, oneArr,
    rotField, h]

end

end SigmaModel.ScreenPairWedge




