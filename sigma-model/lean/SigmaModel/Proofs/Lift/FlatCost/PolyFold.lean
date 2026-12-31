module

public import SigmaModel.Proofs.Lift.FlatCost.PolyTermFold
public import SigmaModel.Proofs.Lift.FlatCost.PolySupport

/-! Extract the order-one inverse-stiffness terms of LiftFlatPoly (L3892–L3896). -/

@[expose] public section

open MvPolynomial

namespace SigmaModel.LiftFlat

noncomputable section

theorem poly_order_mem {p : ℕ × ℕ} (hp : p ∈ polyOrders) :
    (p.1 = 1 ∧ p.2 ≤ 2) ∨ (p.1 = 2 ∧ p.2 ≤ 3) := by
  simp only [polyOrders, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

def polyDisplacements (h : ℕ) : Finset (Fin h → Site 0 0 × Site 0 0) :=
  retainedDisplacements h ((1 + Real.log D.strength) ^ 5)

def polyCoef (p : ℕ × ℕ) (r : Fin p.2 → Site 0 0 × Site 0 0) : ℝ :=
  D.rules.poly D.level p.1 p.2 r

def leadingAt (x : Fine D) : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ :=
  ∑ p ∈ polyOrders, if p.1 = 1 then ∑ r ∈ polyDisplacements D p.2,
    C (polyCoef D p r) * ∑ c, C (componentCoeff r c) * polyLeading D x r c else 0

def polyPiece (p : ℕ × ℕ) (r : Fin p.2 → Site 0 0 × Site 0 0) (R : ℝ)
    (e : Sph n) (x : Fine D) (c : PolyComponent) (q : D.CommonCoords) : ℝ :=
  let S := polySlice D R e x r c q
  if p.1 = 1 then R ^ (2 * p.2 + 2) * correctedPairProduct S
    else R ^ (2 * p.2) * scaledPairProduct S

def polyErrorAt (R : ℝ) (e : Sph n) (x : Fine D) (q : D.CommonCoords) : ℝ :=
  ∑ p ∈ polyOrders, ∑ r ∈ polyDisplacements D p.2, ∑ c,
    (D.strength⁻¹ ^ 2 * polyCoef D p r * componentCoeff r c) *
      polyPiece D p r R e x c q

theorem leadingAt_degree (x : Fine D) : (leadingAt D x).totalDegree ≤ 4 := by
  classical
  apply degree_sum_le
  intro p hp
  by_cases h : p.1 = 1
  · rw [ite_eq_left h]
    apply degree_sum_le
    intro r _
    apply (degree_C_mul_le _ _).trans
    apply degree_sum_le
    intro c _
    have hh : p.2 ≤ 2 := by
      rcases poly_order_mem hp with he | he
      · exact he.2
      · omega
    exact (degree_C_mul_le _ _).trans ((polyLeading_degree D x r c).trans (by omega))
  · rw [ite_eq_right h]
    simp

private theorem noise_factor {b : ℝ} (hb : 0 < b) (R : ℝ) (j h : ℕ) :
    b ^ ((h : ℤ) - j) * ((spinNoise b * R) ^ 2) ^ h = (b⁻¹) ^ j * R ^ (2 * h) := by
  rw [mul_pow (spinNoise b) R, spinNoise_sq hb.le, mul_pow, pow_mul, zpow_sub₀ hb.ne']
  simp only [zpow_natCast, div_eq_mul_inv, inv_pow]
  have hcancel : b ^ h * (b ^ h)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hb.ne')
  linear_combination (b ^ j)⁻¹ * (R ^ 2) ^ h * hcancel

theorem poly_piece_eq (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    (r : Fin p.2 → Site 0 0 × Site 0 0) (R : ℝ) (e : Sph n) (x : Fine D)
    (c : PolyComponent) (q : D.CommonCoords)
    (hR : 0 < R) (hR' : R ≤ Real.log D.strength ^ 60) (hs : 0 < Real.log D.strength)
    (hb : 0 < D.strength) (hgR : |spinNoise D.strength| * R ≤ 1 / 64)
    (hw : (n + 1 : ℝ) * ‖q.1‖ ≤ R) (hz : (n + 1 : ℝ) * ‖q.2‖ ≤ R) :
    D.strength ^ ((p.2 : ℤ) - p.1) * ((spinNoise D.strength * R) ^ 2) ^ p.2 *
        scaledPairProduct (polySlice D R e x r c q) =
      (if p.1 = 1 then D.strength⁻¹ *
        D.evalCommon (polyLeading D x r c) (q.1, D.chart.flatCoords e q.1 q.2) else 0) +
      D.strength⁻¹ ^ 2 * polyPiece D p r R e x c q := by
  rw [noise_factor hb]
  rcases poly_order_mem hp with he | he
  · have ht : (polySlice D R e x r c q).1 = (spinNoise D.strength * R) ^ 2 := by
      simp [polySlice, sliceAt, sliceMap_apply]
    rw [he.1, pow_one, scaledPairProduct_eq, ht, ite_eq_left rfl,
      polyLeading_read D R e x r c q hR hR' hs hb hgR hw hz, polyPiece, ite_eq_left he.1,
      mul_pow (spinNoise D.strength) R, spinNoise_sq hb.le, pow_add]
    ring
  · rw [ite_eq_right (show p.1 ≠ 1 by omega), polyPiece,
      ite_eq_right (show p.1 ≠ 1 by omega), he.1, zero_add]
    ring

theorem poly_fold_eq (hsym : D.rules.sym = Finset.univ)
    (e : Sph n) (q : D.CommonCoords) {R : ℝ}
    (hR : 0 < R) (hR' : R ≤ Real.log D.strength ^ 60) (hs : 0 < Real.log D.strength)
    (hb : 0 < D.strength) (hgR : |spinNoise D.strength| * R ≤ 1 / 64)
    (hw : (n + 1 : ℝ) * ‖q.1‖ ≤ R) (hz : (n + 1 : ℝ) * ‖q.2‖ ≤ R) :
    let v := D.commonRead e q
    let ξ := D.chart.flatCoords e q.1 q.2
    LiftActionPart.value D .poly v.1 v.2 =
      D.strength⁻¹ * ∑ x, D.evalCommon (leadingAt D x) (q.1, ξ) +
        ∑ x, polyErrorAt D R e x q := by
  classical
  intro v ξ
  simp only [LiftActionPart.value, spinActionFold, spinActionMain, add_sub_cancel_left, hsym]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he (p : ℕ × ℕ) :
      (∑' r : Fin p.2 → Site 0 0 × Site 0 0,
        if (∑ i, (euclNorm (toLattice (r i).1) + euclNorm (toLattice (r i).2))) ≤
          (1 + Real.log D.strength) ^ 5 then
          D.rules.poly D.level p.1 p.2 r * polyTermOn Finset.univ r
            (toPlane ((liftAux L D.strength).per 0 |>.lift x))
            (fun y => v.1 ((liftAux L D.strength).per 0 |>.proj (toLattice y)))
        else 0) =
        ∑ r ∈ polyDisplacements D p.2, polyCoef D p r * polyTermOn Finset.univ r
          (toPlane ((liftAux L D.strength).per 0 |>.lift x))
          (fun y => v.1 ((liftAux L D.strength).per 0 |>.proj (toLattice y))) := by
    rw [tsum_eq_sum (s := polyDisplacements D p.2)]
    · exact Finset.sum_congr rfl fun r hr => ite_eq_left (mem_retainedDisplacements.mp hr)
    · exact fun r hr => ite_eq_right (fun h => hr (mem_retainedDisplacements.mpr h))
  simp only [leadingAt, polyErrorAt, LiftStepData.evalCommon, map_sum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [he p]
  by_cases hp₁ : p.1 = 1
  · simp only [hp₁, ite_true, map_sum, map_mul, eval_C]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [polyTerm_read D R e x r q hR hR' hs hb hgR hw hz]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h := poly_piece_eq D p hp r R e x c q hR hR' hs hb hgR hw hz
    simp only [hp₁, ite_true, LiftStepData.evalCommon] at h
    dsimp only [ξ]
    linear_combination polyCoef D p r * componentCoeff r c * h
  · simp only [ite_eq_right hp₁, map_zero, mul_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [polyTerm_read D R e x r q hR hR' hs hb hgR hw hz]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h := poly_piece_eq D p hp r R e x c q hR hR' hs hb hgR hw hz
    rw [ite_eq_right hp₁, zero_add] at h
    linear_combination polyCoef D p r * componentCoeff r c * h

end

end SigmaModel.LiftFlat
