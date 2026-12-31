module

public import Phi44Eps.Proofs.S6.TwoCurrents.PairSum
import Phi44Eps.Proofs.S5.Signs.CurrentSum
import Phi44Eps.Proofs.S5.Signs.SignSum

/-!
# Representing an Ising field by couplings to a ghost spin

The change of variables divides every spin by the ghost spin. Its two possible
values give identical contributions to the partition function and to the
expectations of products of relative spins.
-/

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.CumulantSigns

open Signs TwoCurrents

variable {X : Type} [Fintype X]

/-- Add one site whose couplings to the original sites are the field. -/
@[expose] public def augment (J : Matrix X X ℝ) (h : X → ℝ) : Matrix (Option X) (Option X) ℝ :=
  fun a b => match a, b with
    | none, none => 0
    | none, some y => h y
    | some x, none => h x
    | some x, some y => J x y

omit [Fintype X] in
public theorem augment_symm {J : Matrix X X ℝ} (hJ : J.IsSymm) (h : X → ℝ) : (augment J h).IsSymm :=
  Matrix.IsSymm.ext fun a b => by cases a <;> cases b <;> first | rfl | exact hJ.apply _ _

omit [Fintype X] in
public theorem augment_zero_ferro {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) :
    IsFerromagnetic (augment J 0) := by
  refine ⟨augment_symm hJ.1 0, fun a b hab => ?_⟩
  cases a <;> cases b
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact hJ.2 _ _ (fun h => hab (congrArg some h))

private def relativeEquiv : (Option X → ℤˣ) ≃ ℤˣ × (X → ℤˣ) where
  toFun s := (s none, fun x => s (some x) * (s none)⁻¹)
  invFun p := fun x => x.elim p.1 (fun y => p.2 y * p.1)
  left_inv s := by
    funext x
    cases x <;> simp [mul_assoc]
  right_inv p := by
    ext x
    · rfl
    · simp [mul_assoc]

private theorem cast_unit_mul (a b : ℤˣ) :
    (((a * b : ℤˣ) : ℤ) : ℝ) = ((a : ℤ) : ℝ) * ((b : ℤ) : ℝ) := by
  simp only [Units.val_mul, Int.cast_mul]

private theorem relative_exponent (J : Matrix X X ℝ) (h : X → ℝ) (r : ℤˣ) (s : X → ℤˣ) :
    ferroExponent (augment J h) 0 (signField 1 (relativeEquiv.symm (r, s))) =
      ferroExponent J h (signField 1 s) := by
  let t (a : X) := ((s a : ℤ) : ℝ)
  let c := ((r : ℤ) : ℝ)
  have hc : c * c = 1 := sign_mul_self r
  have hn : signField 1 (relativeEquiv.symm (r, s)) none = c := signField_one_apply _ _
  have hs (x : X) : signField 1 (relativeEquiv.symm (r, s)) (some x) = t x * c := by
    rw [signField_one_apply]
    exact cast_unit_mul _ _
  have h₀ (x : X) : h x * c * (t x * c) = h x * t x := by
    linear_combination h x * t x * hc
  have h₁ (x : X) : h x * (t x * c) * c = h x * t x := by
    linear_combination h x * t x * hc
  have h₂ (x y : X) : J x y * (t x * c) * (t y * c) = J x y * t x * t y := by
    linear_combination J x y * t x * t y * hc
  simp only [ferroExponent, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, Fintype.sum_option,
    augment, hn, hs, h₀, h₁, h₂, zero_add]
  simp only [signField_one_apply]
  change ((∑ x, h x * t x) + ∑ x, (h x * t x + ∑ y, J x y * t x * t y)) / 2 =
    (∑ x, ∑ y, J x y * t x * t y) / 2 + ∑ x, h x * t x
  rw [sum_add_distrib]
  ring

private theorem sum_relative_weighted [DecidableEq X] (J : Matrix X X ℝ) (h : X → ℝ) (F : (X → ℝ) → ℝ) :
    (∑ s : Option X → ℤˣ, signWeight 1 (augment J h) 0 s *
      F (fun x => signField 1 s (some x) * signField 1 s none)) =
      2 * ∑ s : X → ℤˣ, signWeight 1 J h s * F (signField 1 s) := by
  classical
  calc
    _ = ∑ p : ℤˣ × (X → ℤˣ), signWeight 1 J h p.2 * F (signField 1 p.2) := by
      refine Fintype.sum_equiv relativeEquiv _ _ fun s => ?_
      obtain ⟨⟨r, t⟩, rfl⟩ := relativeEquiv.symm.surjective s
      rw [Equiv.apply_symm_apply, signWeight, relative_exponent, signWeight]
      congr 2
      funext x
      simp only [signField_one_apply]
      change (((t x * r : ℤˣ) : ℤ) : ℝ) * ((r : ℤ) : ℝ) = ((t x : ℤ) : ℝ)
      rw [cast_unit_mul, mul_assoc, sign_mul_self, mul_one]
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_sign]
      ring

/-- The probability law of the spins relative to the ghost is the original law in the field. -/
public theorem ferroExpect_relative [DecidableEq X] (J : Matrix X X ℝ) (h : X → ℝ) (F : (X → ℝ) → ℝ) :
    ferroExpect ⊤ 1 (augment J h) 0 (fun φ => F (fun x => φ (some x) * φ none)) =
      ferroExpect ⊤ 1 J h F := by
  classical
  simp only [ferroExpect_top, sum_relative_weighted]
  have hZ := sum_relative_weighted J h (fun _ => 1)
  simp only [mul_one] at hZ
  rw [hZ, mul_div_mul_left _ _ two_ne_zero]

/-- Adding the ghost doubles the unnormalised partition function. -/
public theorem partition_augment [DecidableEq X] (J : Matrix X X ℝ) (h : X → ℝ) :
    (ferroPartition ⊤ 1 (augment J h) 0).toReal = 2 * (ferroPartition ⊤ 1 J h).toReal := by
  classical
  simpa only [ferroPartition_top_toReal, mul_one] using sum_relative_weighted J h (fun _ => 1)

/-- The constant in the current expansion on the graph with a ghost vertex. -/
public theorem currentPartition_augment [DecidableEq X] {J : Matrix X X ℝ} (hJ : J.IsSymm) (h : X → ℝ) :
    Real.exp ((∑ x, J x x) / 2) * 2 ^ Fintype.card X * currentPartition (augment J h) =
      (ferroPartition ⊤ 1 J h).toReal := by
  have hZ := (currentExpansion (Option X) (augment J h) (augment_symm hJ h)).2 (Fin 0) Fin.elim0
  have instGhostProbability : IsProbabilityMeasure (ferroLaw ⊤ 1 (augment J h) 0) :=
    isProbabilityMeasure_ferroLaw_top 1 (augment J h) 0
  have he : ferroExpect ⊤ 1 (augment J h) 0 (fun _ => (1 : ℝ)) = 1 := by
    rw [ferroExpect, integral_const, probReal_univ, one_smul]
  have hs : oddSites (Fin.elim0 : Fin 0 → Option X) = ∅ := by ext x; simp [oddSites]
  simp only [univ_eq_empty, prod_empty, he, mul_one, hs, partition_augment,
    Fintype.sum_option, augment, zero_add, Fintype.card_option, pow_succ] at hZ
  change 2 * _ = _ * (2 ^ Fintype.card X * 2) * currentPartition (augment J h) at hZ
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  linear_combination -hZ

end Phi44Eps.Proofs.CumulantSigns
