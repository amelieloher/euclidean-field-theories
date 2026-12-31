module

public import SigmaModel.Proofs.Drift.TorusIntegrals.Chart
public import SigmaModel.Proofs.Drift.TorusIntegrals.Energy
public import SigmaModel.Proofs.Obs.Gaussian.Coordinates
public import SigmaModel.Proofs.Exp.FreeChart.Integral
import all SigmaModel.Proofs.Exp.FreeChart.Integral
public import SigmaModel.Proofs.Bg.Gauss2.Pinned.Integral
import all SigmaModel.Proofs.Bg.Gauss2.Pinned.Integral

/-! Tangent and longitudinal energy at the pin (LocPinLower, L3159–L3173). -/

public section

open Finset
open scoped Matrix Kronecker

namespace SigmaModel.LocPin

open DriftTorus GaussianCoordinates FreeChartIntegral

theorem tangent_norm_le {I : Type} {n : ℕ} (e : Sph n)
    (z : TangentIndex I n → ℝ) (i : I) {r : ℝ} (hr : 0 ≤ r)
    (hz : ∀ j, |z (i,j)| ≤ r) :
    ‖tangentFields (fun _ : I => e) z i‖ ≤ (n : ℝ) * r := by
  rw [tangentFields, LinearIsometryEquiv.norm_map]
  have h := EuclideanSpace.norm_sq_eq (unflatten z i)
  have hsq : ‖unflatten z i‖ ^ 2 ≤ ((n : ℝ) * r) ^ 2 := by
    rw [h]
    calc
      _ ≤ ∑ _ : Fin (n - 1), r ^ 2 := by
        apply sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (abs_nonneg _) (hz j) 2
      _ ≤ _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
          exact_mod_cast (Nat.sub_le n 1 |>.trans (Nat.le_self_pow (by decide) n))
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hn (sq_nonneg r)
  exact le_of_sq_le_sq hsq (by positivity)

theorem graph_deficit {n : ℕ} (e : Sph n) (v : Bg.SpinTangent e)
    {R : ℝ} (hR : R ≤ 1) (hv : ‖v‖ ≤ R) :
    |√(1 - ‖v‖ ^ 2) - 1| ≤ R ^ 2 := by
  have hs : 0 ≤ 1 - ‖v‖ ^ 2 := by
    nlinarith [norm_nonneg v, hv.trans hR]
  have h := Real.sq_sqrt hs
  have h₁ := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg ‖v‖))
  have h₂ : 1 - ‖v‖ ^ 2 ≤ √(1 - ‖v‖ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg (1 - ‖v‖ ^ 2))]
  rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg v) hv 2]

theorem chartSpin_chord {n : ℕ} (e : Sph n) (v : Bg.SpinTangent e)
    {R : ℝ} (hR : R ≤ 1) (hv : ‖v‖ ≤ R) :
    ‖(chartSpin e (v : Amb n) : Amb n) - e‖ ≤ 2 * R := by
  rw [chartSpin_tangent_val, ite_eq_left (hv.trans hR)]
  have he : ‖(e : Amb n)‖ = 1 := by simp
  rw [show Bg.spinGraphChart e v - (e : Amb n) =
    (√(1 - ‖v‖ ^ 2) - 1) • (e : Amb n) + (v : Amb n) by
      unfold Bg.spinGraphChart
      rw [sub_smul, one_smul]
      abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, he, mul_one]
  change |√(1 - ‖v‖ ^ 2) - 1| + ‖v‖ ≤ 2 * R
  nlinarith [graph_deficit e v hR hv, norm_nonneg v, mul_le_mul_of_nonneg_left hR
    ((norm_nonneg v).trans hv)]

private theorem graph_shift_inner {n : ℕ} (e : Sph n) (u v : Bg.SpinTangent e) :
    inner ℝ (Bg.spinGraphChart e u - (e : Amb n)) (Bg.spinGraphChart e v - (e : Amb n)) =
      inner ℝ (u : Amb n) (v : Amb n) +
        (√(1 - ‖u‖ ^ 2) - 1) * (√(1 - ‖v‖ ^ 2) - 1) := by
  have he : ‖(e : Amb n)‖ = 1 := by simp
  simp only [inner_sub_left, inner_sub_right, Bg.spinGraphChart,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    tangent_inner_zero, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  rw [show inner ℝ (u : Amb n) (e : Amb n) = 0 from
    (real_inner_comm _ _).trans (tangent_inner_zero e u)]
  ring

private theorem tangent_inner_coords {I : Type} {n : ℕ} (e : Sph n)
    (z : TangentIndex I n → ℝ) (x y : I) :
    inner ℝ (tangentFields (fun _ : I => e) z x : Amb n)
      (tangentFields (fun _ : I => e) z y : Amb n) =
      ∑ j : Fin (n - 1), z (x,j) * z (y,j) := by
  rw [← Submodule.coe_inner]
  simp only [tangentFields, LinearIsometryEquiv.inner_map_map,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, unflatten,
    mul_comm]

theorem pinned_chart_energy {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (M : Matrix X X ℝ) (o : X) (e : Sph n) {R C : ℝ}
    (hR1 : R ≤ 1) (hrow : ∀ x, ∑ y, M x y = 0)
    (hcol : ∀ y, ∑ x, M x y = 0) (habs : ∀ x, ∑ y, |M x y| ≤ C)
    (z : TangentIndex (FreeSites o) n → ℝ)
    (hz : ∀ x, ‖tangentFields (fun _ : FreeSites o => e) z x‖ ≤ R) :
    let q := insertPin o e (fun x =>
      chartSpin e (tangentFields (fun _ : FreeSites o => e) z x : Amb n))
    let K := Bg.pinnedMatrix M o ⊗ₖ (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
    kineticGram M (spinGram q) ≤ z ⬝ᵥ (K *ᵥ z) / 2 +
      C * Fintype.card X * R ^ 4 / 2 := by
  intro q K
  let u := tangentFields (fun _ : FreeSites o => e) z
  let a (x : FreeSites o) := √(1 - ‖u x‖ ^ 2) - 1
  have hq (x : FreeSites o) : (q x.val : Amb n) = Bg.spinGraphChart e (u x) := by
    simp only [q, insertPin, dite_eq_left x.property, chartSpin_tangent_val,
      ite_eq_left ((hz x).trans hR1), u]
  have hpin : (q o : Amb n) = e := by simp [q, insertPin]
  have hshift := kineticGram_shift M hrow hcol (fun x => (q x : Amb n)) (e : Amb n)
  change kineticGram M (fun x y => inner ℝ (q x : Amb n) (q y : Amb n)) ≤ _
  rw [← hshift]
  unfold kineticGram
  have hs :
      (∑ x : X, ∑ y : X, M x y *
        inner ℝ ((q x : Amb n) - e) ((q y : Amb n) - e)) =
      ∑ x : FreeSites o, ∑ y : FreeSites o, M x y *
        (inner ℝ (u x : Amb n) (u y : Amb n) + a x * a y) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ o]
    simp only [hpin, sub_self, inner_zero_left, mul_zero, sum_const_zero, zero_add]
    apply sum_congr rfl
    intro x _
    rw [Fintype.sum_eq_add_sum_subtype_ne _ o]
    simp only [hpin, sub_self, inner_zero_right, mul_zero, zero_add]
    exact sum_congr rfl fun y _ => by rw [hq x, hq y, graph_shift_inner]
  rw [hs]
  simp_rw [mul_add, sum_add_distrib]
  have ht :
      (∑ x : FreeSites o, ∑ y : FreeSites o, M x y * inner ℝ (u x : Amb n) (u y : Amb n)) =
        z ⬝ᵥ (K *ᵥ z) := by
    rw [Bg.quadratic_kronecker_one]
    simp_rw [u, tangent_inner_coords, mul_sum]
    simp_rw [sum_comm (s := (univ : Finset (FreeSites o))) (t := (univ : Finset (Fin (n - 1))))]
    apply sum_congr rfl
    intro j _
    simp only [dotProduct, Matrix.mulVec_apply, Bg.pinnedMatrix, Matrix.submatrix_apply,
      Matrix.row, mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [ht, add_div]
  apply add_le_add_right
  have ha (x : FreeSites o) : |a x| ≤ R ^ 2 := graph_deficit e (u x) hR1 (hz x)
  have hC : 0 ≤ C := (sum_nonneg fun y _ => abs_nonneg (M o y)).trans (habs o)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ x : FreeSites o, ∑ y : FreeSites o, |M x y| * R ^ 4 := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, pow_succ' R 3, show R * R ^ 3 = R ^ 2 * R ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (ha x) (ha y) (abs_nonneg _)
        (sq_nonneg R)) (abs_nonneg _)
    _ ≤ ∑ _ : FreeSites o, C * R ^ 4 := by
      refine sum_le_sum fun x _ => ?_
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh := habs x
      rw [Fintype.sum_eq_add_sum_subtype_ne _ o] at hh
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans hh
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, card_univ]
      have hcard : (Fintype.card (FreeSites o) : ℝ) ≤ Fintype.card X := by
        exact_mod_cast Fintype.card_le_of_injective _ Subtype.val_injective
      nlinarith only [mul_le_mul_of_nonneg_right hcard (mul_nonneg hC (by positivity : 0 ≤ R ^ 4))]

end SigmaModel.LocPin
