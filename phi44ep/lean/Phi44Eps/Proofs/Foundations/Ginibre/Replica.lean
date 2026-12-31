module

public import Phi44Eps.Proofs.Foundations.Ginibre.SignAverage
public import Phi44Eps.Statements.Foundations.FndA.GeneralSpin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Ring

/-!
# Ginibre's inequality: one and two copies of an even ferromagnet

Paper `paper/phi44eps.tex`, lines 782–784, 958 and 2397–2412. The changes of sign of `φ(x)`, and those of `φ(x)+ψ(x)` and `φ(x)-ψ(x)` for two copies, preserve the product of even
measures, which may differ from site to site. The off-diagonal part of the exponent and the field are polynomials with nonnegative coefficients in these variables; the diagonal part is an even
function of each spin. Results: `integral_poly_nonneg` for one copy and `integral_replica_poly_nonneg` for two.
-/

public section

open scoped NNReal Classical
open MeasureTheory MvPolynomial

namespace Phi44Eps.Proofs.Ginibre

variable {X : Type*} [Fintype X]

/-! ### The exponent -/

/-- The diagonal part of the exponent, for the coordinates `φ`. -/
@[expose] noncomputable def diagPart (J : Matrix X X ℝ) (φ : X → ℝ) : ℝ := ∑ x, J x x / 2 * φ x ^ 2

/-- The entries off the diagonal, as nonnegative numbers. -/
@[expose] noncomputable def offDiag (J : Matrix X X ℝ) (x y : X) : ℝ≥0 := if x = y then 0 else (J x y).toNNReal

/-- The polynomial `½ ∑ c K(x,y) z(i x) z(i y) + ∑ H(x) z(i x)`. -/
@[expose] noncomputable def bondPoly {I : Type*} (i : X → I) (c : ℝ≥0) (K : X → X → ℝ≥0) (H : X → ℝ≥0) : MvPolynomial I ℝ≥0 :=
  ∑ x, ∑ y, C (c * K x y) * MvPolynomial.X (i x) * MvPolynomial.X (i y) + ∑ x, C (H x) * MvPolynomial.X (i x)

theorem evalPos_bondPoly {I : Type*} (i : X → I) (c : ℝ≥0) (K : X → X → ℝ≥0) (H : X → ℝ≥0) (z : I → ℝ) :
    evalPos z (bondPoly i c K H) = ∑ x, ∑ y, (c : ℝ) * K x y * z (i x) * z (i y) + ∑ x, (H x : ℝ) * z (i x) := by
  simp only [bondPoly, map_add, map_mul, map_sum, evalPos_X, evalPos_C]

private theorem offDiag_split {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) (φ : X → ℝ) :
    (∑ x, ∑ y, J x y * φ x * φ y) / 2 = diagPart J φ + ∑ x, ∑ y, 1 / 2 * (offDiag J x y : ℝ) * φ x * φ y := by
  rw [diagPart, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h (y : X) : J x y * φ x * φ y / 2 = (if x = y then J x x / 2 * φ x ^ 2 else 0) + 1 / 2 * (offDiag J x y : ℝ) * φ x * φ y := by
    unfold offDiag
    split_ifs with hxy
    · subst hxy
      simp only [NNReal.coe_zero]
      ring
    · rw [Real.coe_toNNReal _ (hJ.2 x y hxy)]
      ring
  rw [Finset.sum_div, Finset.sum_congr rfl fun y _ => h y, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- The polynomial of the exponent for one copy. -/
@[expose] noncomputable def onePoly (J : Matrix X X ℝ) (h : X → ℝ) : MvPolynomial X ℝ≥0 :=
  bondPoly id (1 / 2) (offDiag J) fun x => (h x).toNNReal

theorem ferroExponent_eq {J : Matrix X X ℝ} {h : X → ℝ} (hJ : IsFerromagnetic J) (hh : ∀ x, 0 ≤ h x) (φ : X → ℝ) :
    ferroExponent J h φ = diagPart J φ + evalPos φ (onePoly J h) := by
  rw [ferroExponent, offDiag_split hJ, onePoly, evalPos_bondPoly]
  simp only [id_eq, Real.coe_toNNReal _ (hh _), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, add_assoc]

/-- The coordinates `φ + ψ` and `φ - ψ`. -/
@[expose] def replicaCoords (z : (X → ℝ) × (X → ℝ)) : X ⊕ X → ℝ :=
  Sum.elim (fun x => z.1 x + z.2 x) (fun x => z.1 x - z.2 x)

/-- The polynomial of the exponent for two copies, in the coordinates `φ ± ψ`. -/
@[expose] noncomputable def twoPoly (J : Matrix X X ℝ) (h : X → ℝ) : MvPolynomial (X ⊕ X) ℝ≥0 :=
  bondPoly Sum.inl (1 / 4) (offDiag J) (fun x => (h x).toNNReal) + bondPoly Sum.inr (1 / 4) (offDiag J) 0

theorem ferroExponent_add {J : Matrix X X ℝ} {h : X → ℝ} (hJ : IsFerromagnetic J) (hh : ∀ x, 0 ≤ h x) (z : (X → ℝ) × (X → ℝ)) :
    ferroExponent J h z.1 + ferroExponent J h z.2 = (diagPart J z.1 + diagPart J z.2) + evalPos (replicaCoords z) (twoPoly J h) := by
  rw [ferroExponent, ferroExponent, offDiag_split hJ, offDiag_split hJ, twoPoly, map_add, evalPos_bondPoly, evalPos_bondPoly]
  simp only [replicaCoords, Sum.elim_inl, Sum.elim_inr, Real.coe_toNNReal _ (hh _), NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Pi.zero_apply, NNReal.coe_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hp : (∑ x, ∑ y, 1 / 2 * (offDiag J x y : ℝ) * z.1 x * z.1 y) + ∑ x, ∑ y, 1 / 2 * (offDiag J x y : ℝ) * z.2 x * z.2 y =
      (∑ x, ∑ y, 1 / 4 * (offDiag J x y : ℝ) * (z.1 x + z.2 x) * (z.1 y + z.2 y)) +
        ∑ x, ∑ y, 1 / 4 * (offDiag J x y : ℝ) * (z.1 x - z.2 x) * (z.1 y - z.2 y) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hf : (∑ x, h x * z.1 x) + ∑ x, h x * z.2 x = ∑ x, h x * (z.1 x + z.2 x) := by
    simp only [← Finset.sum_add_distrib, mul_add]
  linear_combination hp + hf

/-! ### The symmetries -/

omit [Fintype X] in
private theorem measurePreserving_neg {ρ : X → Measure ℝ} (hρ : IsEvenSpin ρ) (x : X) : MeasurePreserving (fun t : ℝ => -t) (ρ x) (ρ x) :=
  ⟨measurable_neg, hρ x⟩

private theorem measurePreserving_signAction {ρ : X → Measure ℝ} [∀ x, SigmaFinite (ρ x)] (hρ : IsEvenSpin ρ) (e : X → Bool) :
    MeasurePreserving (signAction e) (Measure.pi ρ) (Measure.pi ρ) := by
  apply measurePreserving_pi
  intro x
  change MeasurePreserving (fun t : ℝ => boolSign (e x) * t) (ρ x) (ρ x)
  cases h : e x with
  | false => simpa only [boolSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] using measurePreserving_neg hρ x
  | true =>
    simp only [boolSign, ↓reduceIte, one_mul]
    exact MeasurePreserving.id _

/-- Two copies at one site. The exchange changes the sign of the difference, the change of both signs that of the sum and of the difference. -/
private def siteAction (b c : Bool) (v : ℝ × ℝ) : ℝ × ℝ :=
  let u := if b = c then v else v.swap
  if b then u else (-u.1, -u.2)

private theorem measurePreserving_siteAction {ν : Measure ℝ} [SigmaFinite ν] (hν : MeasurePreserving (fun t : ℝ => -t) ν ν) (b c : Bool) :
    MeasurePreserving (siteAction b c) (ν.prod ν) (ν.prod ν) := by
  have hs : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (ν.prod ν) (ν.prod ν) := Measure.measurePreserving_swap
  have hn : MeasurePreserving (fun v : ℝ × ℝ => (-v.1, -v.2)) (ν.prod ν) (ν.prod ν) := hν.prod hν
  cases b <;> cases c
  · exact hn
  · exact hn.comp hs
  · exact hs
  · exact MeasurePreserving.id _

/-- Change the signs of the sum and of the difference at every site. -/
private def replicaAction (e : X ⊕ X → Bool) (z : (X → ℝ) × (X → ℝ)) : (X → ℝ) × (X → ℝ) :=
  (fun x => (siteAction (e (.inl x)) (e (.inr x)) (z.1 x, z.2 x)).1, fun x => (siteAction (e (.inl x)) (e (.inr x)) (z.1 x, z.2 x)).2)

private theorem measurePreserving_replicaAction {ρ : X → Measure ℝ} [∀ x, SigmaFinite (ρ x)] (hρ : IsEvenSpin ρ) (e : X ⊕ X → Bool) :
    MeasurePreserving (replicaAction e) ((Measure.pi ρ).prod (Measure.pi ρ)) ((Measure.pi ρ).prod (Measure.pi ρ)) := by
  let h := measurePreserving_arrowProdEquivProdArrow ℝ ℝ X ρ ρ
  have ht := measurePreserving_pi (fun x : X => (ρ x).prod (ρ x)) (fun x : X => (ρ x).prod (ρ x))
    (fun x => measurePreserving_siteAction (measurePreserving_neg hρ x) (e (.inl x)) (e (.inr x)))
  exact h.comp (ht.comp h.symm)

omit [Fintype X] in
private theorem replicaCoords_action (e : X ⊕ X → Bool) (z : (X → ℝ) × (X → ℝ)) :
    replicaCoords (replicaAction e z) = signAction e (replicaCoords z) := by
  funext j
  rcases j with x | x
  all_goals
    cases h₁ : e (.inl x) <;> cases h₂ : e (.inr x) <;>
      simp [replicaAction, siteAction, replicaCoords, signAction, boolSign, h₁, h₂] <;>
      ring

private theorem diagPart_signAction (J : Matrix X X ℝ) (e : X → Bool) (φ : X → ℝ) : diagPart J (signAction e φ) = diagPart J φ := by
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : e x <;> simp [signAction, boolSign, h]

private theorem diagPart_replicaAction (J : Matrix X X ℝ) (e : X ⊕ X → Bool) (z : (X → ℝ) × (X → ℝ)) :
    diagPart J (replicaAction e z).1 + diagPart J (replicaAction e z).2 = diagPart J z.1 + diagPart J z.2 := by
  simp only [diagPart, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h₁ : e (.inl x) <;> cases h₂ : e (.inr x) <;> simp [replicaAction, siteAction, h₁, h₂, add_comm]

/-! ### Positivity -/

/-- One copy: the weighted integral of a polynomial with nonnegative coefficients in the spins is nonnegative. -/
theorem integral_poly_nonneg {ρ : X → Measure ℝ} [∀ x, SigmaFinite (ρ x)] {J : Matrix X X ℝ} {h : X → ℝ} (hρ : IsEvenSpin ρ) (hJ : IsFerromagnetic J)
    (hh : ∀ x, 0 ≤ h x) (p : MvPolynomial X ℝ≥0) (hi : Integrable (fun φ => evalPos φ p * Real.exp (ferroExponent J h φ)) (Measure.pi ρ)) :
    0 ≤ ∫ φ, evalPos φ p * Real.exp (ferroExponent J h φ) ∂Measure.pi ρ := by
  refine integral_nonneg_of_sign_symmetry signAction (measurePreserving_signAction hρ) id (fun φ => Real.exp (diagPart J φ)) _
    (fun φ => (Real.exp_pos _).le) p (onePoly J h) hi fun e φ => ?_
  rw [ferroExponent_eq hJ hh, diagPart_signAction, Real.exp_add, id_eq]
  ring

/-- Two copies: the weighted integral of a polynomial with nonnegative coefficients in the variables `φ(x)+ψ(x)` and `φ(x)-ψ(x)` is nonnegative. -/
theorem integral_replica_poly_nonneg {ρ : X → Measure ℝ} [∀ x, SigmaFinite (ρ x)] {J : Matrix X X ℝ} {h : X → ℝ} (hρ : IsEvenSpin ρ)
    (hJ : IsFerromagnetic J) (hh : ∀ x, 0 ≤ h x) (p : MvPolynomial (X ⊕ X) ℝ≥0)
    (hi : Integrable (fun z => evalPos (replicaCoords z) p * (Real.exp (ferroExponent J h z.1) * Real.exp (ferroExponent J h z.2)))
      ((Measure.pi ρ).prod (Measure.pi ρ))) :
    0 ≤ ∫ z, evalPos (replicaCoords z) p * (Real.exp (ferroExponent J h z.1) * Real.exp (ferroExponent J h z.2)) ∂(Measure.pi ρ).prod (Measure.pi ρ) := by
  refine integral_nonneg_of_sign_symmetry replicaAction (measurePreserving_replicaAction hρ) replicaCoords
    (fun z => Real.exp (diagPart J z.1 + diagPart J z.2)) _ (fun z => (Real.exp_pos _).le) p (twoPoly J h) hi fun e z => ?_
  rw [← Real.exp_add, ferroExponent_add hJ hh, diagPart_replicaAction, replicaCoords_action, Real.exp_add]
  ring

end Phi44Eps.Proofs.Ginibre
