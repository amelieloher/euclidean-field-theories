module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scale factors in the spin pairings

The spin energy is measured in units of the testing length.
The cutoff term costs the inverse taper width. At level (i),
the factor in the gradient estimate cancels the reciprocal
length in the projection formula.
-/

namespace Phi44.Proofs.TwoGrad

/-- Compare the localized energy with the generator estimate
at the testing length and the profile cutoff derivative. -/
public theorem cutoff_scaled_energy {r s u H G Q U : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hu : 0 < u)
    (hH : 0 ≤ H) (hG : 0 ≤ G) (hQ : 0 ≤ Q) (hU : 0 ≤ U)
    (hEn : s * Real.sqrt Q ≤ H) (hGrad : Real.sqrt U ≤ G) :
    r * Real.sqrt (2 * Q + 24 * (u ^ 2 * s)⁻¹ ^ 2 * U) ≤
      (r / s) * (2 * H + 5 * (G / u ^ 2)) := by
  have hsqrt : Real.sqrt Q ≤ H / s := (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hEn)
  have hQ' : Q ≤ (H / s)^2 := by
    simpa only [Real.sq_sqrt hQ] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  have hU' : U ≤ G ^ 2 := by
    simpa only [Real.sq_sqrt hU] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hGrad 2
  let a := H / s
  let b := G * (u ^ 2 * s)⁻¹
  have hB : 0 ≤ b := by dsimp only [b]; positivity
  have hA : 0 ≤ a := by dsimp only [a]; positivity
  have hEn' : 2 * Q + 24 * (u ^ 2 * s)⁻¹ ^ 2 * U ≤ (2 * a + 5 * b)^2 := by
    calc
      _ ≤ 2 * a ^ 2 + 24 * (u ^ 2 * s)⁻¹ ^ 2 * G ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hQ' (by norm_num))
          (mul_le_mul_of_nonneg_left hU' (by positivity))
      _ = 2 * a ^ 2 + 24 * b ^ 2 := by dsimp only [b]; ring
      _ ≤ _ := by nlinarith only [sq_nonneg a, sq_nonneg b, mul_nonneg hA hB]
  calc
    _ ≤ r * Real.sqrt ((2 * a + 5 * b)^2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEn') hr
    _ = _ := by
      rw [Real.sqrt_sq (by positivity)]
      dsimp only [a,b]
      field_simp [hu.ne',hs.ne']

/-- The two energy summands in (5219) bound the divergence
term and the form-replacement term in (5226). -/
public theorem cut_energy_pairing_le {r A B E D J K : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hE : 0 ≤ E) (_hD : 0 ≤ D) (hJ : 0 ≤ J) (_hK : 0 ≤ K)
    (hCut : r ^ 2 * A + B ≤ E) (hResidual : Real.sqrt D ≤ r * J)
    (hGrad : Real.sqrt K ≤ r * J) :
    Real.sqrt A * Real.sqrt D + r⁻¹ * Real.sqrt B * Real.sqrt K ≤ 2 * J * Real.sqrt E := by
  have hA' : Real.sqrt A * r ≤ Real.sqrt E := by
    rw [mul_comm, ← Real.sqrt_sq hr.le, ← Real.sqrt_mul (sq_nonneg r)]
    exact Real.sqrt_le_sqrt ((le_add_of_nonneg_right hB).trans hCut)
  have hB' : Real.sqrt B ≤ Real.sqrt E := Real.sqrt_le_sqrt
    ((le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hA)).trans hCut)
  calc
    _ ≤ Real.sqrt A * (r * J) + r⁻¹ * Real.sqrt B * (r * J) :=
      add_le_add (mul_le_mul_of_nonneg_left hResidual (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left hGrad (by positivity))
    _ = (Real.sqrt A * r) * J + Real.sqrt B * J := by field_simp
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_right hA' hJ)
      (mul_le_mul_of_nonneg_right hB' hJ)).trans_eq (by ring)

/-- Compare the normalized mean with inverse mobility at
the shorter length. -/
public theorem corrector_mobility_error {a u r n : ℝ} (ha : 1 ≤ a) (hn : 0 ≤ n) :
    |1 - u * (a + r ^ 2 * n)⁻¹| ≤ |a - u| + r ^ 2 * n := by
  have hP : 0 ≤ r ^ 2 * n := mul_nonneg (sq_nonneg _) hn
  have hA : 1 ≤ a + r ^ 2 * n := ha.trans (le_add_of_nonneg_right hP)
  have hA₀ : 0 < a + r ^ 2 * n := zero_lt_one.trans_le hA
  have hEq : 1 - u * (a + r ^ 2 * n)⁻¹ = ((a - u) + r ^ 2 * n) / (a + r ^ 2 * n) := by
    field_simp
    ring
  rw [hEq, abs_div, abs_of_nonneg hA₀.le]
  exact (div_le_self (abs_nonneg _) hA).trans
    ((abs_add_le ..).trans_eq (by rw [abs_of_nonneg hP]))

end Phi44.Proofs.TwoGrad
