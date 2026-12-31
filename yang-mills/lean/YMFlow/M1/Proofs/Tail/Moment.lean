module

public import YMFlow.M1.Proofs.Tail.MomentCore
public import Mathlib.Analysis.Complex.ExponentialBounds
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# (e.moment): the exponential moment of all plaquettes (helper of Tail, Step 1)

`∫ exp((c/2) α Σ_p min{|U(p)|², τ|U(p)|}) dμ ≤ exp(C₁ |Λ| log α)` for the law `μ` with density `e^{-H}`
of an admissible energy, `C₁ = momC …` depending only on the constants.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Tail

open YMFlow

variable {N : ℕ}

/-- The radius `r₀ = min(c/4, 1)`. -/
def rad0 (c : ℝ) : ℝ := min (c / 4) 1

/-- The constant `C₁` of (e.moment). -/
def momC (c Cj2 Clog cs : ℝ) (n : ℕ) : ℝ :=
  |5 + Cj2 * Clog ^ 2 * rad0 c ^ 2 - 4 * Real.log cs - 4 * n * Real.log (rad0 c)| + 2 * n

theorem momC_nonneg (c Cj2 Clog cs : ℝ) (n : ℕ) : 0 ≤ momC c Cj2 Clog cs n := by
  unfold momC; positivity

theorem rad0_pos {c : ℝ} (hc : 0 < c) : 0 < rad0 c := lt_min (by linarith) one_pos

theorem rad0_le_one (c : ℝ) : rad0 c ≤ 1 := min_le_right _ _

theorem four_rad0_le (c : ℝ) : 4 * rad0 c ≤ c := by
  have := min_le_left (c / 4) 1
  unfold rad0; linarith

/-- The real inequality behind the lower bound of the denominator. -/
theorem denom_real {c Cj2 Clog cs α : ℝ} (n card : ℕ) (hc : 0 < c) (hcs : 0 < cs)
    (hα : 3 ≤ α) :
    Real.exp (card - momC c Cj2 Clog cs n * card * Real.log α) ≤
      (cs * (rad0 c / Real.sqrt α) ^ n) ^ (4 * card) *
        Real.exp (-(card * (Cj2 * Clog ^ 2 * rad0 c ^ 2) + ((4 * card : ℕ) : ℝ))) := by
  have hr₀ := rad0_pos hc
  have hα0 : 0 < α := by linarith
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hq : 0 < cs * (rad0 c / Real.sqrt α) ^ n := mul_pos hcs (pow_pos (div_pos hr₀ hs) n)
  have hlq : Real.log (cs * (rad0 c / Real.sqrt α) ^ n) =
      Real.log cs + n * (Real.log (rad0 c) - Real.log α / 2) := by
    rw [Real.log_mul hcs.ne' (pow_pos (div_pos hr₀ hs) n).ne', Real.log_pow,
      Real.log_div hr₀.ne' hs.ne', Real.log_sqrt hα0.le]
  rw [← Real.exp_log (pow_pos hq (4 * card)), Real.log_pow, hlq, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hL := Lib.Gaussian.one_le_log hα
  set L := Real.log α
  set P := 5 + Cj2 * Clog ^ 2 * rad0 c ^ 2 - 4 * Real.log cs - 4 * n * Real.log (rad0 c) with hP
  have hm : momC c Cj2 Clog cs n = |P| + 2 * n := rfl
  rw [hm]
  have h1 : 0 ≤ (card : ℝ) * (|P| * L - P) := by
    apply mul_nonneg (Nat.cast_nonneg _)
    nlinarith [abs_nonneg P, le_abs_self P]
  push_cast
  nlinarith [h1]

/-- (e.moment) for one admissible energy. -/
theorem moment_core {c C : ℝ} {Cj : ℕ → ℝ} {L : ℕ+} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
    (d : AdmissibleData N c C Cj L α H) (hN : 0 < N)
    (hprod : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hinvabs : ∀ V : SU N, absSU V⁻¹ = absSU V) {Clog : ℝ} (hClog : 0 ≤ Clog)
    (hlog : ∀ V : SU N, ∃ A : Lie N, expSU A = V ∧ ‖A‖ ≤ Clog * absSU V) {cs : ℝ} (hcs : 0 < cs)
    (hball : ∀ r : ℝ, 0 < r → r ≤ 2 →
      ENNReal.ofReal (cs * r ^ (N ^ 2 - 1)) ≤ haarSU N {V | absSU V ≤ r})
    (hinv : (haarSU N).map (·⁻¹) = haarSU N) (hCj0 : 0 ≤ Cj 0) (hCj2 : 0 ≤ Cj 2)
    (μ : Measure (Field (Torus L) (SU N))) [IsProbabilityMeasure μ]
    (hμ : μ = (haarField L).withDensity fun U => ENNReal.ofReal (Real.exp (-H U))) :
    ∫⁻ U, ENNReal.ofReal (Real.exp (c / 2 * α * psum d.τ U)) ∂μ ≤
      ENNReal.ofReal (Real.exp (momC c (Cj 2) Clog cs (N ^ 2 - 1) *
        (Fintype.card (Pt (Torus L)) : ℝ) * Real.log α)) := by
  haveI := isProbabilityMeasure_haarField N L
  have hc : 0 < c := d.W.c_pos
  have hα3 := d.three_le
  have hα0 : 0 < α := by linarith
  set card := Fintype.card (Pt (Torus L)) with hcard
  set C₁ := momC c (Cj 2) Clog cs (N ^ 2 - 1) with hC₁
  set r₀ := rad0 c with hr₀def
  have hr₀ : 0 < r₀ := rad0_pos hc
  have hs1 : 1 ≤ Real.sqrt α := by rw [Real.one_le_sqrt]; linarith
  have hr : 0 < r₀ / Real.sqrt α := div_pos hr₀ (by linarith)
  have hr2 : r₀ / Real.sqrt α ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [rad0_le_one c]
  have hH : Measurable H := d.continuous.measurable
  set E1 := ENNReal.ofReal (Real.exp (-H 1)) with hE1
  -- the density, split at the flat field
  have hsplit : ∀ (U : Field (Torus L) (SU N)) (x : ℝ),
      ENNReal.ofReal (Real.exp (-H U)) * ENNReal.ofReal (Real.exp x) =
        E1 * ENNReal.ofReal (Real.exp (x - (H U - H 1))) := by
    intro U x
    rw [hE1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  have hgm : Measurable fun U : Field (Torus L) (SU N) =>
      ENNReal.ofReal (Real.exp (c / 2 * α * psum d.τ U)) := by
    apply ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul ?_))
    unfold psum
    refine Finset.measurable_sum _ fun p _ => ?_
    have hp : Measurable fun U : Field (Torus L) (SU N) => absSU (hol U p) := by
      apply Lib.Gaussian.measurable_absSU.comp
      unfold hol
      fun_prop
    exact (hp.pow_const 2).min (measurable_const.mul hp)
  have hdm : Measurable fun U : Field (Torus L) (SU N) => ENNReal.ofReal (Real.exp (-H U)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hH.neg)
  -- the numerator
  have hnum : ∫⁻ U, ENNReal.ofReal (Real.exp (c / 2 * α * psum d.τ U)) ∂μ ≤
      E1 * ENNReal.ofReal (Real.exp card) := by
    rw [hμ, lintegral_withDensity_eq_lintegral_mul _ hdm hgm]
    calc _ ≤ ∫⁻ _U, E1 * ENNReal.ofReal (Real.exp card) ∂haarField L := by
          refine lintegral_mono fun U => ?_
          show ENNReal.ofReal (Real.exp (-H U)) *
            ENNReal.ofReal (Real.exp (c / 2 * α * psum d.τ U)) ≤ _
          rw [hsplit]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (numer_le d U))) _
      _ = E1 * ENNReal.ofReal (Real.exp card) := by simp
  -- the normalisation
  have hnorm : E1 * ∫⁻ U, ENNReal.ofReal (Real.exp (-(H U - H 1))) ∂haarField L = 1 := by
    have hm : Measurable fun U : Field (Torus L) (SU N) =>
        ENNReal.ofReal (Real.exp (-(H U - H 1))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (hH.sub measurable_const).neg)
    calc E1 * ∫⁻ U, ENNReal.ofReal (Real.exp (-(H U - H 1))) ∂haarField L
        = ∫⁻ U, E1 * ENNReal.ofReal (Real.exp (-(H U - H 1))) ∂haarField L :=
          (lintegral_const_mul _ hm).symm
      _ = ∫⁻ U, ENNReal.ofReal (Real.exp (-H U)) ∂haarField L := by
          refine lintegral_congr fun U => ?_
          have := hsplit U 0
          rw [Real.exp_zero, ENNReal.ofReal_one, mul_one, zero_sub] at this
          exact this.symm
      _ = μ Set.univ := by
          rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = 1 := measure_univ
  -- the denominator
  have hden := denom_lower d hN hprod hinvabs hClog hlog hinv hCj0 hCj2 hr₀ (four_rad0_le c)
  have hball' := hball _ hr hr2
  have hB : ENNReal.ofReal (Real.exp (card - C₁ * card * Real.log α)) ≤
      haarField L (smallSet (N := N) L (r₀ / Real.sqrt α)) *
        ENNReal.ofReal (Real.exp (-((card : ℝ) * (Cj 2 * Clog ^ 2 * r₀ ^ 2) +
          Fintype.card (Link (Torus L))))) := by
    rw [haarField_smallSet, card_link]
    have hq : 0 ≤ cs * (r₀ / Real.sqrt α) ^ (N ^ 2 - 1) := by positivity
    calc ENNReal.ofReal (Real.exp (card - C₁ * card * Real.log α))
        ≤ ENNReal.ofReal ((cs * (r₀ / Real.sqrt α) ^ (N ^ 2 - 1)) ^ (4 * card) *
            Real.exp (-((card : ℝ) * (Cj 2 * Clog ^ 2 * r₀ ^ 2) + ((4 * card : ℕ) : ℝ)))) :=
          ENNReal.ofReal_le_ofReal (denom_real (N ^ 2 - 1) card hc hcs hα3)
      _ = ENNReal.ofReal (cs * (r₀ / Real.sqrt α) ^ (N ^ 2 - 1)) ^ (4 * card) *
            ENNReal.ofReal (Real.exp (-((card : ℝ) * (Cj 2 * Clog ^ 2 * r₀ ^ 2) +
              ((4 * card : ℕ) : ℝ)))) := by
          rw [ENNReal.ofReal_mul (pow_nonneg hq _), ENNReal.ofReal_pow hq]
      _ ≤ _ := by gcongr
  -- combine
  have hE1x : E1 * ENNReal.ofReal (Real.exp (card - C₁ * card * Real.log α)) ≤ 1 := by
    rw [← hnorm]; gcongr; exact hB.trans hden
  rw [hE1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ENNReal.ofReal_le_one] at hE1x
  have hx := Real.exp_le_one_iff.mp hE1x
  refine hnum.trans ?_
  rw [hE1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith

end YMFlow.M1.Tail
