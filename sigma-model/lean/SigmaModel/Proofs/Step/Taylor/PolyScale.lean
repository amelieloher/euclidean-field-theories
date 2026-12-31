module

public import SigmaModel.Proofs.Step.Taylor.PolyEval
public import SigmaModel.Proofs.Step.Taylor.ClippedFields
public import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-! Exact restoration of a polynomial from the scaled tangent legs (L2081). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical PolynomialSums

/-- Move the read field to the origin zero. -/
@[expose] noncomputable def originLegs {n : ℕ} (X : StepData) (Y : Lattice) (V : Config Lattice n) :
    Leg Lattice Lattice → Amb n := X.legs Y V 0 ∘ Leg.mapOut (· + Y)

private theorem originLegs_out {n : ℕ} (X : StepData) (Y : Lattice) (V : Config Lattice n)
    (x : Lattice) :
    originLegs X Y V (.out x) =
      X.eps⁻¹ • tangAt (Periods.plane.extend (clipped X Y V)) (toPlane Y)
        (toPlane Y + toPlane x) := by
  change X.legs Y V 0 (.out (x + Y)) = _
  rw [clipped_leg]
  simp [tangAt, Periods.extend, Periods.plane, LocSiteSums.toLattice_add,
    LocSiteSums.toLattice_toPlane, add_comm]

/-- The atom of degree twice h is exactly the corresponding tangential spin polynomial. -/
theorem gramAtom_scaled {n h : ℕ} (X : StepData) (Y : Lattice) (V : Config Lattice n)
    (sym : Finset (Bool × Bool × Bool)) (r : Fin h → Site 0 0 × Site 0 0)
    (hg : 0 < X.eps) :
    X.eps ^ (2 * h) * (gramAtom sym r).eval (originLegs X Y V) =
      polyTermOn sym r (toPlane Y) (Periods.plane.extend (clipped X Y V)) := by
  let Q := Periods.plane.extend (clipped X Y V)
  let o := toPlane Y
  let T := fun x => tangAt Q o (o + x)
  have hleg (x : Site 0 0) : originLegs X Y V (.out (toLattice x)) = X.eps⁻¹ • T x := by
    rw [originLegs_out]
    have hx : toPlane (toLattice x) = x := by rcases x with ⟨x,y⟩; rfl
    simp [T, Q, o, hx]
  have hu (i : Fin 2) :
      originLegs X Y V (.out (unitStep i)) = X.eps⁻¹ • T (step 0 0 i) := by
    rw [← show toLattice (step 0 0 i) = unitStep i by
      fin_cases i <;> ext j <;> fin_cases j <;> rfl]
    exact hleg _
  have huv (i : Fin 2) :
      originLegs X Y V (.out (-unitStep i)) = X.eps⁻¹ • T (-step 0 0 i) := by
    rw [← show toLattice (-step 0 0 i) = -unitStep i by
      fin_cases i <;> ext j <;> fin_cases j <;> rfl]
    exact hleg _
  have hp (γ : Bool × Bool × Bool) :
      (∏ i, inner ℝ (originLegs X Y V (.out (toLattice (sqMap γ (r i).1))))
        (originLegs X Y V (.out (toLattice (sqMap γ (r i).2))))) =
        X.eps⁻¹ ^ (2 * h) * ∏ i, inner ℝ (T (sqMap γ (r i).1))
          (T (sqMap γ (r i).2)) := by
    simp only [hleg, real_inner_smul_left, real_inner_smul_right]
    have hmul (i : Fin h) :
        X.eps⁻¹ * (X.eps⁻¹ * inner ℝ (T (sqMap γ (r i).1)) (T (sqMap γ (r i).2))) =
          X.eps⁻¹ ^ 2 * inner ℝ (T (sqMap γ (r i).1)) (T (sqMap γ (r i).2)) := by ring
    simp only [hmul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul]
  rw [gramAtom_eval]
  simp only [hp, ← Finset.mul_sum, hu, huv, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hg.le), mul_pow, ← mul_add, ← Finset.mul_sum]
  unfold polyTermOn unitSquare
  change X.eps ^ (2 * h) *
    (X.eps⁻¹ ^ (2 * h) * (∑ γ ∈ sym, ∏ i,
      inner ℝ (T (sqMap γ (r i).1)) (T (sqMap γ (r i).2))) / sym.card -
      compensation r * (X.eps⁻¹ ^ 2 * (∑ i : Fin 2,
      (‖T (step 0 0 i)‖ ^ 2 + ‖T (-step 0 0 i)‖ ^ 2)) / 4)) = _
  rw [show X.eps⁻¹ ^ (2 * h) = (X.eps ^ (2 * h))⁻¹ by rw [inv_pow]]
  by_cases hh : h = 1
  · subst h
    simp only [compensation, ite_true, mul_one, T, sub_eq_add_neg]
    field_simp
    ring
  · simp only [compensation, hh, ite_false, zero_mul, sub_zero, T]
    field_simp
    ring

end SigmaModel.ModelTaylorAux

