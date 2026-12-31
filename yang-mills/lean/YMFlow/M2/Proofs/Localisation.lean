module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Proofs.Localisation.Tail
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import YMFlow.Lib.Taylor.Taylor16

/-!
# l.localisation (Lemma 10.3, 10-contraction.tex:81-103)

Part (i): `Localisation/PartI.lean` (`Bound`, `Far`, `Local`, from the main estimate of
`Localisation/Sums.lean` and the support lemmas of `Localisation/Vanish.lean`). Part (ii):
`Localisation/PartII.lean`. Part (iii): `Tail` in `Localisation/Tail.lean` (Gaussian tails in
`Localisation/Gauss.lean`); `Moment` below, with the measurability of the row norm from
`Localisation/Meas.lean` (the terms are `C³` in their coordinates, `Localisation/Smooth.lean`, by the
local logarithm of `Localisation/Log.lean`).
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory

namespace YMFlow.M2.Proofs.Localisation

open YMFlow YMFlow.M2

variable {N : ℕ}

private theorem ofReal_sq_le (x : ℝ) : ENNReal.ofReal x ^ 2 ≤ ENNReal.ofReal (x ^ 2) := by
  rcases le_total 0 x with h | h
  · rw [ENNReal.ofReal_pow h]
  · rw [ENNReal.ofReal_of_nonpos h]; simp

private theorem rpow_sq {β : ℝ} (hβ : 0 ≤ β) (x : ℝ) : (β ^ x) ^ 2 = β ^ (x * 2) := by
  rw [Real.rpow_mul hβ, Real.rpow_two]

/-- The final arithmetic of `Moment`. -/
private theorem moment_arith {β CB' CU' CT' u w' ε₁ : ℝ} (hβ : 1 ≤ β) (hε₁ : 0 < ε₁)
    (hw' : 2 * CB' + 2 * u ≤ w') :
    ENNReal.ofReal (CB' ^ 2 * β ^ (CB' * 2)) * ENNReal.ofReal (CT' * β ^ (-w')) +
        ENNReal.ofReal (CU' ^ 2 * β ^ ((-u + ε₁ / 2) * 2)) ≤
      ENNReal.ofReal ((CU' ^ 2 + CB' ^ 2 * max CT' 0) * β ^ (-(2 * u) + ε₁)) := by
  have hβ0 : 0 < β := by linarith
  have hp : 0 ≤ β ^ (-(2 * u) + ε₁) := Real.rpow_nonneg hβ0.le _
  have hm : 0 ≤ CB' ^ 2 * max CT' 0 * β ^ (-(2 * u) + ε₁) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (le_max_right _ _)) hp
  rw [← ENNReal.ofReal_mul (by positivity),
    show (CU' ^ 2 + CB' ^ 2 * max CT' 0) * β ^ (-(2 * u) + ε₁) =
      CU' ^ 2 * β ^ (-(2 * u) + ε₁) + CB' ^ 2 * max CT' 0 * β ^ (-(2 * u) + ε₁) by ring,
    ENNReal.ofReal_add (by positivity) hm, add_comm]
  refine add_le_add (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) (ENNReal.ofReal_le_ofReal ?_)
  · congr 2; ring
  · have e : CB' ^ 2 * β ^ (CB' * 2) * (CT' * β ^ (-w')) =
        CB' ^ 2 * CT' * β ^ (CB' * 2 + -w') := by
      rw [Real.rpow_add hβ0]; ring
    rw [e, mul_assoc (CB' ^ 2), mul_assoc (CB' ^ 2) (max CT' 0)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg CB')
    refine mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hβ (by linarith))
      (Real.rpow_nonneg hβ0.le _) (le_max_right _ _)

variable {ε : ℝ} {K : Construction N ε}

theorem moment : Localisation.Moment N ε K := by
  intro u cdec Cdec C2 C3 D hD ε₁ hε₁
  set CB' := CB cdec Cdec D
  set w' := max 0 (2 * CB' + 2 * u)
  set CU' := CU cdec Cdec u C2 (D + 2) (ε₁ / 2)
  refine ⟨CU' ^ 2 + CB' ^ 2 * max (CT N w') 0,
    fun Dt m hm l' hl e A hA Ω₀ _ P Z Γ hP hZ hΓ => ?_⟩
  have hβ3 := Dt.hyp.three_le m hm
  have hβ1 : 1 ≤ Dt.βs m := by linarith
  have hβ0 : 0 < Dt.βs m := by linarith
  haveI := hP
  have hZm : Measurable fun ω => A + Z ω :=
    measurable_pi_lambda _ fun l => measurable_const.add ((measurable_pi_apply l).comp hZ.1)
  refine ⟨((Lib.Taylor.measurable_wlRowNorm (Dt.R m) hl e D).comp hZm).aemeasurable, ?_⟩
  set G := {ω | ENNReal.ofReal (Real.log (Dt.βs m) ^ (D + 2)) < weightedSup (A + Z ω) e (D + 2)}
  set b₁ := ENNReal.ofReal (CB' ^ 2 * Dt.βs m ^ (CB' * 2))
  set b₂ := ENNReal.ofReal (CU' ^ 2 * Dt.βs m ^ ((-u + ε₁ / 2) * 2))
  have hpt : ∀ ω, wlRowNorm (Dt.R m) l' (A + Z ω) e D ^ 2 ≤ G.indicator (fun _ => b₁) ω + b₂ := by
    intro ω
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω]
      have h := wlRowNorm_le_CB (Dt.R m) Dt.hyp.cdec_pos Dt.hyp.Cdec_pos (Dt.hyp.decay m hm) hβ1 hl
        (A + Z ω) e (by linarith : (0 : ℝ) ≤ D)
      calc _ ≤ ENNReal.ofReal (CB' * Dt.βs m ^ CB') ^ 2 := pow_le_pow_left₀ zero_le h 2
        _ ≤ ENNReal.ofReal ((CB' * Dt.βs m ^ CB') ^ 2) := ofReal_sq_le _
        _ = b₁ := by rw [mul_pow, rpow_sq hβ0.le]
        _ ≤ b₁ + b₂ := le_self_add
    · rw [Set.indicator_of_notMem hω, zero_add]
      have hw : weightedSup (A + Z ω) e (D + 2) ≤ ENNReal.ofReal (Real.log (Dt.βs m) ^ (D + 2)) :=
        not_lt.1 hω
      have h := (wlRowNorm_mono (Dt.R m) (A + Z ω) e (by linarith : D ≤ D + 2)).trans
        (weightedU_core Dt hm hl (by linarith) (by positivity : 0 < ε₁ / 2) e (A + Z ω) hw)
      calc _ ≤ ENNReal.ofReal (CU' * Dt.βs m ^ (-u + ε₁ / 2)) ^ 2 := pow_le_pow_left₀ zero_le h 2
        _ ≤ ENNReal.ofReal ((CU' * Dt.βs m ^ (-u + ε₁ / 2)) ^ 2) := ofReal_sq_le _
        _ = b₂ := by rw [mul_pow, rpow_sq hβ0.le]
  calc ∫⁻ ω, wlRowNorm (Dt.R m) l' (A + Z ω) e D ^ 2 ∂P
      ≤ ∫⁻ ω, (G.indicator (fun _ => b₁) ω + b₂) ∂P := lintegral_mono hpt
    _ = ∫⁻ ω, G.indicator (fun _ => b₁) ω ∂P + b₂ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ b₁ * P G + b₂ := by gcongr; exact lintegral_indicator_const_le G b₁
    _ ≤ b₁ * ENNReal.ofReal (CT N w' * Dt.βs m ^ (-w')) + b₂ := by
        gcongr
        exact tail_core hβ3 hD (le_max_left _ _) hA hP hZ hΓ
    _ ≤ _ := moment_arith hβ1 hε₁ (le_max_right _ _)

/-- **l.localisation** (Lemma 10.3). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    _root_.YMFlow.M2.Localisation.Stmt N ε K := fun _ _ _ =>
  ⟨bound, far, local_, weighted, weightedU, tail, moment⟩

end YMFlow.M2.Proofs.Localisation
