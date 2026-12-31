module

public import Phi44.Proofs.S8a.Wick.Totals
public import Phi44.Proofs.S8a.Wick.Symmetry
public import Phi44.Proofs.S8a.Wick.Reference
import Mathlib.Tactic.Ring

/-! The numerical coefficients in equations 1726 and 1730 and lines 1927–1929. -/

open Finset Matrix

namespace Phi44.Proofs.StepWick

variable {X : Type*} [Fintype X] {N : ℕ} [NeZero N]

public theorem powerSum_eq (J : Matrix X (TorusSite N) ℝ) (D : Matrix X X ℝ) (p q : ℕ) :
    powerSum J D p q = fun z => ∑ x, ∑ y, D x y * (J *ᵥ z) x ^ p * (J *ᵥ z) y ^ q := by
  funext z
  change (∑ x, ∑ y, D x y * twoPowers (row (J x)) (row (J y)) p q z) = _
  simp only [twoPowers, row_apply, Matrix.mulVec, mul_assoc]

private theorem row_single (u : TorusField N) (i : TorusSite N) :
    row u (Pi.single i 1) = u i := by
  simp [row_apply, dotProduct, Pi.single_apply, mul_ite]

public theorem jet_powerSum_cross (J : Matrix X (TorusSite N) ℝ) (D : Matrix X X ℝ) (hD : D.IsSymm)
    (xs : Fin 2 → TorusSite N) :
    derivEntry 2 (powerSum J D 1 1) 0 xs = 2 * (Jᵀ * D * J) (xs 0) (xs 1) := by
  have hh (x y : X) :
      derivEntry 2 (twoPowers (row (J x)) (row (J y)) 1 1) 0 xs =
        J x (xs 0) * J y (xs 1) + J x (xs 1) * J y (xs 0) := by
    rw [derivEntry, product_linear_second, row_single, row_single, row_single, row_single]
  have hM (a b : TorusSite N) :
      ∑ x, ∑ y, D x y * (J x a * J y b) = (Jᵀ * D * J) a b := by
    rw [sum_comm]
    simp only [Matrix.mul_apply, transpose_apply, sum_mul]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
  have hsym (a b : TorusSite N) : (Jᵀ * D * J) a b = (Jᵀ * D * J) b a := by
    rw [← hM, ← hM, sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hD.apply y x]; ring
  rw [jet_powerSum]
  simp only [hh, mul_add, sum_add_distrib, hM, ← hsym (xs 0) (xs 1)]
  ring

variable {b : ℕ} [NeZero b] {m : ℕ} {ν t : ℝ}

public theorem stepN_as_jet (xs : Fin 4 → TorusSite N) :
    stepN b m N ν t xs = -(9 / 4) * derivEntry 4
      (powerSum (condMean b 0 (m + 1) N ν ((b : ℝ) ^ 2 * t)) (stepDecrease b m N ν t 2) 2 2) 0 xs := by
  rw [powerSum_eq]
  rfl

/-- The two row totals in line 1929, with the normalization of line 1671. -/
public theorem step_totals (hb : 3 ≤ b) (ho : Odd b) (hN : Even N)
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (ht' : (b : ℝ) ^ 2 * t ∈ Set.Ioc (0 : ℝ) 1)
    (g : ℝ)
    (hrow : (condMean b 0 (m + 1) N ν ((b : ℝ) ^ 2 * t) *ᵥ fun _ => 1) =
      fun _ => ((b : ℝ) ^ (m + 1))⁻¹ * (1 + tau b (m + 1) * ((b : ℝ) ^ 2 * t))⁻¹)
    (hP : tensorTotal (quarticProfile b (m + 1) N ν ((b : ℝ) ^ 2 * t)) =
      ((1 + ((b : ℝ) ^ 2 * t) * tau b (m + 1))⁻¹) ^ 4) :
    let J := condMean b 0 (m + 1) N ν ((b : ℝ) ^ 2 * t)
    let D := stepDecrease b m N ν t 2
    let d := (1 + ((b : ℝ) ^ 2 * t) * tau b (m + 1))⁻¹
    matrixTotal (Matrix.of fun x y =>
        (quadraticScale b m * (ν ^ 2 * g / 4)) *
          (12 * derivEntry 2 (powerSum J D 0 2) 0 ![x, y])) =
      1 / 3 * (b : ℝ) ^ 2 * g * betaCoef b m N ν t * d ^ 2 ∧
    betaCoef b m N ν t =
      9 * ν ^ 2 * (((b ^ (m + 1) * N : ℕ) : ℝ) ^ 4)⁻¹ * ∑ x, ∑ y, D x y := by
  intro J D d
  let c := ((b : ℝ) ^ (m + 1))⁻¹ * d
  have hJ (x : TorusSite (b ^ (m + 1 - 0) * N)) : row (J x) (fun _ => 1) = c := by
    rw [row_apply]
    change (J *ᵥ fun _ => 1) x = c
    have hh := congrFun hrow x
    simpa only [J, c, d, mul_comm (tau b (m + 1))] using hh
  have htr (a : TorusSite N) :
      ∃ e : TorusSite (b ^ (m + 1 - 0) * N) ≃ TorusSite (b ^ (m + 1 - 0) * N),
      (∀ x y, J (e x) (y + a) = J x y) ∧ (∀ x y, D (e x) (e y) = D x y) :=
    ⟨_, step_translation hb ho hN hν ht ht' 2 a⟩
  have hfour := powerSum_total J D 3 2 2 rfl c hJ htr
  have htwo := powerSum_total J D 1 0 2 rfl c hJ htr
  have hNtotal : tensorTotal (stepN b m N ν t) =
      -(9 / 4) * tensorTotal (derivEntry 4 (powerSum J D 2 2) 0) := by
    unfold tensorTotal
    rw [mul_sum]
    exact sum_congr rfl fun xs _ => stepN_as_jet (Fin.cons 0 xs)

  have hd : d ≠ 0 := by
    unfold d
    apply inv_ne_zero
    have htau : 0 ≤ tau b (m + 1) := by unfold tau; positivity
    exact (add_pos_of_pos_of_nonneg one_pos (mul_nonneg ht'.1.le htau)).ne'
  have hb₀ : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  have hn₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hc : c ^ 4 * ((N : ℝ) ^ 4)⁻¹ =
      d ^ 4 * (((b ^ (m + 1) * N : ℕ) : ℝ) ^ 4)⁻¹ := by
    simp only [c, Nat.cast_mul, Nat.cast_pow, mul_pow, inv_pow, mul_inv]
    ring
  have hβ : betaCoef b m N ν t =
      9 * ν ^ 2 * (((b ^ (m + 1) * N : ℕ) : ℝ) ^ 4)⁻¹ * ∑ x, ∑ y, D x y := by
    change tensorTotal (quarticProfile b (m + 1) N ν ((b : ℝ) ^ 2 * t)) = d ^ 4 at hP
    rw [betaCoef, hNtotal, hP]
    change -(ν ^ 2 / 6) * (-(9 / 4) * tensorTotal (derivEntry 4 (powerSum J D 2 2) 0)) / d ^ 4 = _
    rw [hfour]
    norm_num [Nat.factorial]
    rw [show (24 : ℝ) * c ^ 4 * ((N : ℝ) ^ 4)⁻¹ = 24 * (d ^ 4 *
      (((b ^ (m + 1) * N : ℕ) : ℝ) ^ 4)⁻¹) by rw [← hc]; ring]
    field_simp
    push_cast
    ring
  refine ⟨?_, hβ⟩
  change (∑ y : TorusSite N, (quadraticScale b m * (ν ^ 2 * g / 4)) *
      (12 * derivEntry 2 (powerSum J D 0 2) 0 ![0, y])) = _
  rw [← mul_sum, ← mul_sum, ← tensorTotal_two, htwo, hβ]
  norm_num [Nat.factorial]
  simp only [quadraticScale, c, pow_succ (b : ℝ) m, mul_pow]
  field_simp
  ring

end Phi44.Proofs.StepWick
