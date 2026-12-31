module

public import Phi44Eps.Proofs.S17.Upper.Weighted
public import Phi44Eps.Proofs.S16.MobilityBounds.HeatSums
import Phi44Eps.Proofs.S16.FirstMoment.SpinMean
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-! # Static convolution estimates in the upper junction

The test in line 7397 has weighted square bounded by `C R^{2α}|u|²`.
The static contribution at short lengths, line 7433, is bounded by
`C Λ s^{2α}|u|²`. The positive kernels at both lengths have uniformly
bounded exponential moments on scale `R`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.Upper

open MobilityBounds

variable {M : ObsModel}

private theorem matrix_mul_nonneg {A B : M.Mat} (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ x y, 0 ≤ B x y) :
    ∀ x y, 0 ≤ (A * B) x y := fun x y => sum_nonneg fun z _ => mul_nonneg (hA x z) (hB z y)

private theorem mulVec_mono {A : M.Mat} (hA : ∀ x y, 0 ≤ A x y) {v w : M.Fld} (h : v ≤ w) : A *ᵥ v ≤ A *ᵥ w :=
  fun x => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (hA x y)

private theorem mulVec_nonneg {A : M.Mat} (hA : ∀ x y, 0 ≤ A x y) {u : M.Fld} (hu : 0 ≤ u) : 0 ≤ A *ᵥ u :=
  fun x => sum_nonneg fun y _ => mul_nonneg (hA x y) (hu y)

private theorem smooth_nonneg (r : ℝ) : ∀ x y, 0 ≤ M.smooth r x y := heat_nonneg (by positivity)

private theorem mass_smooth {r a : ℝ} (hr : 2 ≤ r) (ha : 0 ≤ a) (har : a * r ≤ 1) :
    mass a (M.smooth r) ≤ momentConst := by
  have h1 : 1 ≤ r ^ 2 / 2 := by nlinarith only [hr, sq_nonneg (r - 2)]
  have h2 : a * √(r ^ 2 / 2) ≤ 1 := (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt (show r ^ 2 / 2 ≤ r ^ 2 by nlinarith only [sq_nonneg r])).trans_eq (Real.sqrt_sq (by linarith))) ha).trans har
  have h := heat_moment_le M.N h1 h2
  simpa only [mass, ← heat_half, heat_apply_zero, mul_comm] using h

private theorem mass_cov {s a c C : ℝ} (_hs : 0 < s)
    (ha : a ≤ 8 * c / s) (hG : ∀ x, 0 ≤ M.cov (.ofReal s) x 0)
    (hMass : ∑ x, M.cov (.ofReal s) x 0 * Real.exp (8 * c * torusNorm x / s) ≤ C * s ^ M.α) :
    mass a (M.cov (.ofReal s)) ≤ C * s ^ M.α := by
  refine (sum_le_sum fun x _ => ?_).trans hMass
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hG x)
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right ha (FiniteSet.torusNorm_nonneg x)

private theorem mass_sandwich {s r t a c C : ℝ} (hs : 0 < s) (hr : 2 ≤ r) (ht : 2 ≤ t)
    (ha : 0 ≤ a) (har : a * r ≤ 1) (hat : a * t ≤ 1) (has : a ≤ 8 * c / s)
    (hG : ∀ x, 0 ≤ M.cov (.ofReal s) x 0)
    (hMass : ∑ x, M.cov (.ofReal s) x 0 * Real.exp (8 * c * torusNorm x / s) ≤ C * s ^ M.α) :
    mass a (M.smooth r * M.cov (.ofReal s) * M.smooth t) ≤ (momentConst ^ 2 * C) * s ^ M.α := by
  have hK := isConv_heat (N := M.N) (r ^ 2 / 2)
  have hG' := isConv_cov M (.ofReal s)
  have hG0 (x y : TorusSite M.N) : 0 ≤ M.cov (.ofReal s) x y := by rw [hG']; exact hG _
  have hp := mass_cov hs has hG hMass
  have h1 := hK.mass_mul_le (fun x => smooth_nonneg r x 0) hG ha
  have hn : 0 ≤ mass a (M.cov (.ofReal s)) := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hG x)
  have h2 : mass a (M.smooth r * M.cov (.ofReal s)) ≤ momentConst * (C * s ^ M.α) :=
    h1.trans (mul_le_mul (mass_smooth hr ha har) hp hn momentConst_pos.le)
  have h3 := (hK.mul hG').mass_mul_le (fun x => matrix_mul_nonneg (smooth_nonneg r) hG0 x 0) (fun x => smooth_nonneg t x 0) ha
  refine (h3.trans (mul_le_mul h2 (mass_smooth ht ha hat) ?_ ?_)).trans_eq (by ring)
  · exact sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (smooth_nonneg t x 0)
  · exact (sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (matrix_mul_nonneg (smooth_nonneg r) hG0 x 0)).trans h2

/-- The nonnegative test vector of line 7397 obeys the required weighted
square estimate. The constant is independent of the two lengths. -/
theorem wave_bound {R r c C : ℝ} (hR : 2 ≤ R) (hr : 2 ≤ r) (hrR : r ≤ R)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (_hC : 0 ≤ C)
    (hG : ∀ x, 0 ≤ M.cov (.ofReal R) x 0)
    (hMass : ∑ x, M.cov (.ofReal R) x 0 * Real.exp (8 * c * torusNorm x / R) ≤ C * R ^ M.α)
    (u : M.Fld) (hu : 0 ≤ u) (x₀ : TorusSite M.N)
    (hsupp : ∀ x, u x ≠ 0 → torusNorm (x - x₀) ≤ R) :
    let b' := M.smooth r *ᵥ (M.cov (.ofReal R) *ᵥ (M.smooth R *ᵥ u))
    0 ≤ b' ∧ starNormSq (c / 8) R x₀ b' ≤
      (momentConst ^ 2 * C) ^ 2 * Real.exp (c / 4) * R ^ (2 * M.α) * sqNorm u := by
  dsimp only
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  let A := M.smooth r * M.cov (.ofReal R) * M.smooth R
  have hR0 : 0 < R := by linarith
  have ha : 0 ≤ (c / 8) / R := by positivity
  have haar : (c / 8) / R * r ≤ 1 := by
    calc _ ≤ (c / 8) / R * R := mul_le_mul_of_nonneg_left hrR ha
      _ = c / 8 := div_mul_cancel₀ _ hR0.ne'
      _ ≤ 1 := by linarith
  have haaR : (c / 8) / R * R ≤ 1 := by rw [div_mul_cancel₀ _ hR0.ne']; linarith
  have hc' : (c / 8) / R ≤ 8 * c / R := div_le_div_of_nonneg_right (by linarith) hR0.le
  have hA := ((isConv_heat (N := M.N) (r ^ 2 / 2)).mul (isConv_cov M (.ofReal R))).mul (isConv_heat (R ^ 2 / 2))
  have hG0 (x y : TorusSite M.N) : 0 ≤ M.cov (.ofReal R) x y := by rw [isConv_cov M]; exact hG _
  have hA0 : ∀ x y, 0 ≤ A x y := matrix_mul_nonneg (matrix_mul_nonneg (smooth_nonneg r) hG0) (smooth_nonneg R)
  have hAm : mass ((c / 8) / R) A ≤ (momentConst ^ 2 * C) * R ^ M.α :=
    mass_sandwich hR0 hr hR ha haar haaR hc' hG hMass
  have hAm0 : 0 ≤ mass ((c / 8) / R) A := sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (hA0 x 0)
  refine ⟨mulVec_nonneg hA0 hu, ?_⟩
  calc
    _ ≤ mass ((c / 8) / R) A ^ 2 * starNormSq (c / 8) R x₀ u := star_convolution (by positivity) hR0 hA hA0 u x₀
    _ ≤ ((momentConst ^ 2 * C) * R ^ M.α) ^ 2 * (Real.exp (2 * (c / 8)) * sqNorm u) :=
      mul_le_mul (pow_le_pow_left₀ hAm0 hAm 2) (star_support (by positivity) hR0 u x₀ hsupp)
        (sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (R ^ M.α), ← Real.rpow_mul hR0.le]
      push_cast
      rw [show 2 * (c / 8) = c / 4 by ring, show M.α * 2 = 2 * M.α by ring]
      ring

/-- The first, static, contribution at short lengths (line 7433). -/
theorem short_static {R s c C D Λ : ℝ} (ha : M.IsAdmissible) (hR : 2 ≤ R) (hs : 2 ≤ s)
    (hsR : s ≤ R) (hc : 0 ≤ c) (hc1 : c ≤ 1) (_hC : 0 ≤ C) (hD : 0 ≤ D) (hΛ : 0 ≤ Λ)
    (_hs₀ : M.s₀ < s) (hG : ∀ x, 0 ≤ M.cov (.ofReal s) x 0)
    (hMass : ∑ x, M.cov (.ofReal s) x 0 * Real.exp (8 * c * torusNorm x / s) ≤ C * s ^ M.α)
    (h u : M.Fld) (hu : 0 ≤ u) (x₀ : TorusSite M.N) (hsupp : ∀ x, u x ≠ 0 → torusNorm (x - x₀) ≤ R)
    (hconv : ∀ ker : M.Fld, 0 ≤ ker → ∀ v : M.Fld,
      M.weightedSq R h x₀ s (fun _ => Matrix.circulant ker *ᵥ v) ≤
        ENNReal.ofReal (D * Λ * kernelNorm c R ker ^ 2 * starNormSq (c / 8) R x₀ v)) :
    M.weightedSq R h x₀ s (fun q => M.smooth s *ᵥ (M.covAt (.ofReal s) q *ᵥ (M.smooth R *ᵥ u))) ≤
      ENNReal.ofReal (D * (momentConst ^ 2 * C) ^ 2 * Real.exp (c / 4) * Λ * s ^ (2 * M.α) * sqNorm u) := by
  have hR0 : 0 < R := by linarith
  have hs0 : 0 < s := by linarith
  let A := M.smooth s * M.cov (.ofReal s) * M.smooth R
  let ker : M.Fld := fun x => A x 0
  have hA := ((isConv_heat (N := M.N) (s ^ 2 / 2)).mul (isConv_cov M (.ofReal s))).mul (isConv_heat (R ^ 2 / 2))
  have hG0 (x y : TorusSite M.N) : 0 ≤ M.cov (.ofReal s) x y := by rw [isConv_cov M]; exact hG _
  have hA0 : ∀ x y, 0 ≤ A x y := matrix_mul_nonneg (matrix_mul_nonneg (smooth_nonneg s) hG0) (smooth_nonneg R)
  have hker : 0 ≤ ker := fun x => hA0 x 0
  have eA : Matrix.circulant ker = A := by ext x y; exact (hA x y).symm
  have hdom (q : M.Fld) : 0 ≤ M.smooth s *ᵥ (M.covAt (.ofReal s) q *ᵥ (M.smooth R *ᵥ u)) ∧
      M.smooth s *ᵥ (M.covAt (.ofReal s) q *ᵥ (M.smooth R *ᵥ u)) ≤ A *ᵥ u := by
    have h1 := mulVec_nonneg (smooth_nonneg R) hu
    refine ⟨mulVec_nonneg (smooth_nonneg s) (mulVec_nonneg (fun x y => (FirstMoment.covAt_bounds ha hs0 q x y).1) h1), ?_⟩
    have h2 : M.covAt (.ofReal s) q *ᵥ (M.smooth R *ᵥ u) ≤ M.cov (.ofReal s) *ᵥ (M.smooth R *ᵥ u) :=
      fun x => sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (FirstMoment.covAt_bounds ha hs0 q x y).2 (h1 y)
    simpa only [A, Matrix.mulVec_mulVec, ← Matrix.mul_assoc] using mulVec_mono (smooth_nonneg s) h2
  have hm := weighted_mono (M := M) (R := R) hs0.le h x₀ (f := fun q => M.smooth s *ᵥ (M.covAt (.ofReal s) q *ᵥ (M.smooth R *ᵥ u))) (g := fun _ => Matrix.circulant ker *ᵥ u) fun q x => by
    rw [eA, abs_of_nonneg ((hdom q).1 x), abs_of_nonneg ((mulVec_nonneg hA0 hu) x)]
    exact (hdom q).2 x
  have hK : kernelNorm c R ker = mass (c / (2 * R)) A := by
    unfold kernelNorm mass ker
    exact sum_congr rfl fun x _ => by rw [div_mul_eq_mul_div, mul_comm]
  have hak : 0 ≤ c / (2 * R) := by positivity
  have har : c / (2 * R) * R ≤ 1 := by
    have e : c / (2 * R) * R = c / 2 := by field_simp
    rw [e]; linarith
  have has : c / (2 * R) * s ≤ 1 := (mul_le_mul_of_nonneg_left hsR hak).trans har
  have ha8 : c / (2 * R) ≤ 8 * c / s := by
    have h1 : c / (2 * R) ≤ c / s := div_le_div_of_nonneg_left hc hs0 (by linarith)
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) hs0.le)
  have hk := mass_sandwich (M := M) hs0 hs hR hak has har ha8 hG hMass
  have hk0 : 0 ≤ kernelNorm c R ker := sum_nonneg fun x _ => mul_nonneg (hker x) (Real.exp_pos _).le
  rw [← hK] at hk
  refine hm.trans ((hconv ker hker u).trans (ENNReal.ofReal_le_ofReal ?_))
  calc _ ≤ D * Λ * ((momentConst ^ 2 * C) * s ^ M.α) ^ 2 * (Real.exp (2 * (c / 8)) * sqNorm u) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0 hk 2) (mul_nonneg hD hΛ))
          (star_support (by positivity) hR0 u x₀ hsupp)
          (sum_nonneg fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (mul_nonneg (mul_nonneg hD hΛ) (sq_nonneg _))
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (s ^ M.α), ← Real.rpow_mul hs0.le]
      push_cast
      rw [show 2 * (c / 8) = c / 4 by ring, show M.α * 2 = 2 * M.α by ring]
      ring

end Phi44Eps.Proofs.Upper
