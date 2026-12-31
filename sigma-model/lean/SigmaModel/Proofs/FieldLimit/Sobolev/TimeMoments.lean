module

public import SigmaModel.Proofs.FieldLimit.Sobolev.Time
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Time supremum bounds for quarter-Hölder moments, L8282–L8287.
Adapted from `SigmaModel/Proofs/Field/Paths/CellPathMoments.lean` in this repository.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.FieldSobolev

open FieldPaths

private theorem grid_moment_bound {p T A B : ℝ}
    (hp : 8 ≤ p) (hT : 0 < T) (hA : 0 ≤ A) (hB : 0 ≤ B) (l : ℕ) :
    let x : ℝ := 2 ^ l
    let y : ℝ := ((l : ℝ) + 1) ^ 2
    let B₀ := B
    let C := 2 ^ p * (2 * B₀ ^ p + A * B ^ p * T ^ (p / 4))
    2 ^ p * ((2 ^ (8 * l) + 1) * (B₀ * y) ^ p +
        A * (B * x) ^ p * (T ^ (p / 4) * (2 ^ (8 * l)) ^ (1 - p / 4))) ≤
      C * x ^ (8 : ℝ) * y ^ p := by
  intro x y B₀ C
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hy : 1 ≤ y := by dsimp [y]; nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hp₀ : 0 ≤ p := by linarith
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have he : (2 : ℝ) ^ (8 * l) = x ^ 8 := by rw [mul_comm 8 l, pow_mul]
  have hgr : x ^ 8 + 1 ≤ 2 * x ^ 8 := by nlinarith [one_le_pow₀ hx (n := 8)]
  have hsmall : x ^ p * (x ^ 8) ^ (1 - p / 4) ≤ 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
    have he' : p + (8 : ℝ) * (1 - p / 4) = 8 - p := by ring
    norm_num at he' ⊢
    rw [he']
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  have hy₁ := Real.one_le_rpow hy hp₀
  have hy₀ : 0 ≤ y := zero_le_one.trans hy
  rw [he, Real.mul_rpow hB₀ hy₀, Real.mul_rpow hB (show 0 ≤ x from zero_le_one.trans hx)]
  have hterm₁ := mul_le_mul_of_nonneg_right hgr (show 0 ≤ B₀ ^ p * y ^ p by positivity)
  have hterm₂ : A * (B ^ p * x ^ p) * (T ^ (p / 4) * (x ^ 8) ^ (1 - p / 4)) ≤
      (A * B ^ p * T ^ (p / 4)) * (x ^ 8 * y ^ p) := by
    calc
      _ = (A * B ^ p * T ^ (p / 4)) * (x ^ p * (x ^ 8) ^ (1 - p / 4)) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hsmall.trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx) hy₁)
  have h := mul_le_mul_of_nonneg_left (add_le_add hterm₁ hterm₂)
    (show (0 : ℝ) ≤ 2 ^ p by positivity)
  dsimp only [C]
  rw [show (8 : ℝ) = (8 : ℕ) by norm_num, Real.rpow_natCast]
  convert h using 1; ring

/-- With (2^{8l}) intervals the modulus contribution is bounded for (p ≥ 8). -/
theorem cell_path_sup (p T B : ℝ) (hp : 8 ≤ p) (hT : 0 < T) (hB : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
      [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
      (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → C(Icc 0 T, H)),
      AEMeasurable Y P → ∀ l : ℕ,
      (∀ t, eLpNorm (fun o => Y o t) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (B * ((l : ℝ) + 1) ^ 2)) →
      (∀ s t, eLpNorm (fun o => Y o t - Y o s) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal ((B * (2 : ℝ) ^ l) * (dist s t) ^ (1 / 4 : ℝ))) →
      eLpNorm Y 2 P ≤ ENNReal.ofReal (M * ((2 : ℝ) ^ (8 / p)) ^ l * (((l : ℝ) + 1) ^ 2)) := by
  have hp₀ : 0 < p := by linarith
  obtain ⟨A, hgrid⟩ := time_grid_moment p (p / 4) hp₀ (by linarith)
  let B₀ := B
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  let D : ℝ := 2 ^ p * (2 * B₀ ^ p + (A : ℝ) * B ^ p * T ^ (p / 4))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D ^ (1 / p), by positivity, ?_⟩
  intro Ω H _ _ _ _ _ P _ Y hY l hvalue hinc
  let x : ℝ := 2 ^ l
  let y : ℝ := ((l : ℝ) + 1) ^ 2
  have hx : 0 < x := by positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have heval (t : Icc 0 T) : AEMeasurable (fun o => Y o t) P :=
    (ContinuousMap.measurable_eval t).comp_aemeasurable hY
  have hv (t : Icc 0 T) : (∫⁻ o, ‖Y o t‖ₑ ^ p ∂P) ≤ ENNReal.ofReal ((B₀ * y) ^ p) := by
    rw [moment_eq_eLpNorm_pow P _ hp₀ (heval t).aestronglyMeasurable,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ B₀ * y) hp₀.le]
    exact ENNReal.rpow_le_rpow ((hvalue t).trans (ENNReal.ofReal_le_ofReal
      (by rfl))) hp₀.le
  have hi (s t : Icc 0 T) : (∫⁻ o, ‖Y o t - Y o s‖ₑ ^ p ∂P) ≤
      ((B * x) ^ p).toNNReal * edist s t ^ (p / 4) := by
    rw [edist_dist]
    rw [moment_eq_eLpNorm_pow P (fun o => Y o t - Y o s) hp₀
      ((heval t).sub (heval s)).aestronglyMeasurable]
    refine (ENNReal.rpow_le_rpow (hinc s t) hp₀.le).trans_eq ?_
    change ENNReal.ofReal ((B * (2 : ℝ) ^ l) * (dist s t) ^ (1 / 4 : ℝ)) ^ p =
      ENNReal.ofReal ((B * (2 : ℝ) ^ l) ^ p) * ENNReal.ofReal (dist s t) ^ (p / 4)
    rw [ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ENNReal.mul_rpow_of_nonneg _ _ hp₀.le,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ B * (2 : ℝ) ^ l) hp₀.le,
      ← ENNReal.rpow_mul]
    rw [show (1 / 4 : ℝ) * p = p / 4 by ring]
  have h := hgrid P hT Y hY _ _ (8 * l) hv hi
  have hb : (∫⁻ o, ‖Y o‖ₑ ^ p ∂P) ≤ ENNReal.ofReal (D * x ^ (8 : ℝ) * y ^ p) := by
    refine h.trans ?_
    have hcast : (↑(2 ^ (8 * l) + 1 : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal ((2 : ℝ) ^ (8 * l) + 1) := by
      push_cast
      rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    have hA : (A : ℝ≥0∞) = ENNReal.ofReal (A : ℝ) := by simp
    change (2 : ℝ≥0∞) ^ p *
      ((↑(2 ^ (8 * l) + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((B₀ * y) ^ p) +
        A * ENNReal.ofReal ((B * x) ^ p) *
          ENNReal.ofReal (T ^ (p / 4) * ((2 : ℝ) ^ (8 * l)) ^ (1 - p / 4))) ≤ _
    rw [hcast, hA, ← ENNReal.ofReal_ofNat 2,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp₀.le]
    repeat rw [← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (grid_moment_bound hp hT A.coe_nonneg hB.le l)
  have he := ENNReal.rpow_le_rpow hb (by positivity : 0 ≤ 1 / p)
  rw [moment_eq_eLpNorm_pow P Y hp₀ hY.aestronglyMeasurable, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp₀.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ D * x ^ (8 : ℝ) * y ^ p)
      (by positivity : 0 ≤ 1 / p)] at he
  have h2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (eLpNorm_le_eLpNorm_of_exponent_le h2).trans (he.trans_eq ?_)
  congr 1
  rw [Real.mul_rpow (by positivity) (show 0 ≤ y ^ p by positivity),
    Real.mul_rpow hD.le (by positivity), ← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le,
    mul_one_div_cancel hp₀.ne', Real.rpow_one]
  have hx' : x ^ (8 * (1 / p)) = ((2 : ℝ) ^ (8 / p)) ^ l := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [hx']

end SigmaModel.FieldSobolev

