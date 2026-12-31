module

public import Phi44.Defs.S12.Setup
import Phi44.Proofs.S1314.TwoGrad.Tower
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The transfer error in Step 1

The tower law rewrites the first gradient in (e.difference) as the
gradient of the expectation of the intermediate conditional mean.
The factor `√σ` then turns the right hand side of (T1) into a
fourth-root bound, as at paper line 5256.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs.TwoGrad

/-- Decompose the gradient difference into the two pairings at the
intermediate observation and the error controlled by (T1). -/
public theorem gradDifference_split (C : ObservationChain) (i d : ℕ)
    (hj : i + 1 + d ≤ C.M) (α : ℝ)
    (F : TorusField (C.side 0) → ℂ) (GF : TorusField (C.side 0) → TorusSite (C.side 0) → ℂ)
    (Gi : TorusField (C.side i) → TorusSite (C.side i) → ℂ) :
    let j := i + 1 + d
    let ℓi := (C.b : ℝ) ^ i
    let ℓj := (C.b : ℝ) ^ j
    let A := C.condExpUpField (i + 1) (d + 1) (by omega)
      (fun ψ y => ∑ x, (C.blockSum (i + 1) (d + 1) (by omega) y x : ℂ) * Gi ψ x)
    let G₂ := C.spinsToField j hj
      (fun ψ y => ∑ x, (C.spinBlockSum j hj y x : ℂ) * GF ψ x)
    ∀ φ y, C.gradDifference j hj α F GF φ y =
      (ℓi⁻¹ : ℂ) * A φ y - (α : ℂ) * G₂ φ y +
        (ℓi⁻¹ : ℂ) * ((↑(ℓi / ℓj) : ℂ) *
          classicalGrad (C.condExpUp (i + 1) (d + 1) (by omega)
            (C.spinsTo i (by omega) F)) φ y - A φ y) := by
  dsimp only
  intro φ y
  have he := spinsTo_split C i d hj F
  unfold ObservationChain.gradDifference
  rw [he]
  have hb : (0 : ℝ) < C.b := by exact_mod_cast C.b_pos
  have hi : ((C.b : ℝ) ^ i) ≠ 0 := (pow_pos hb i).ne'
  have hscalar : (↑(((C.b : ℝ) ^ i)⁻¹) : ℂ) *
      (↑(((C.b : ℝ) ^ i) / ((C.b : ℝ) ^ (i + 1 + d))) : ℂ) =
      (↑(((C.b : ℝ) ^ (i + 1 + d))⁻¹) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hi, one_mul]
  simp only [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast] at hscalar
  simp only [mul_sub, ← mul_assoc, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hscalar]
  abel_nf
  exact add_comm _ _

/-- The factor on the right of (T1), after the tested-equation bounds
on the gradient and the generator are inserted. Here `V` and `H`
are their squared norms. -/
public theorem transfer_fourth_root_le {σ g V H K : ℝ}
    (hσ : 0 ≤ σ) (hg : 0 ≤ g) (hV : 0 ≤ V) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hv : Real.sqrt σ * Real.sqrt V ≤ K) (hh : Real.sqrt H ≤ K) :
    Real.sqrt σ * (g * V + H) ^ (1 / 4 : ℝ) * V ^ (1 / 4 : ℝ) ≤
      K * (g + σ) ^ (1 / 4 : ℝ) := by
  have hv' : σ * V ≤ K ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt σ * Real.sqrt V) hv 2
    simpa only [mul_pow, Real.sq_sqrt hσ, Real.sq_sqrt hV] using h
  have hh' : H ≤ K ^ 2 := by
    simpa only [Real.sq_sqrt hH] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  have hu : σ * (g * V + H) ≤ K ^ 2 * (g + σ) := by
    calc
      _ = g * (σ * V) + σ * H := by ring
      _ ≤ g * K ^ 2 + σ * K ^ 2 := by gcongr
      _ = _ := by ring
  calc
    _ = (σ * (g * V + H)) ^ (1 / 4 : ℝ) * (σ * V) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow hσ (by positivity : 0 ≤ g * V + H),
        Real.mul_rpow hσ hV, Real.sqrt_eq_rpow,
        show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num,
        Real.rpow_add_of_nonneg hσ (by norm_num) (by norm_num)]
      ring
    _ ≤ (K ^ 2 * (g + σ)) ^ (1 / 4 : ℝ) * (K ^ 2) ^ (1 / 4 : ℝ) :=
      mul_le_mul (Real.rpow_le_rpow (by positivity) hu (by norm_num))
        (Real.rpow_le_rpow (by positivity) hv' (by norm_num)) (by positivity) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (sq_nonneg K) (add_nonneg hg hσ), mul_comm _ ((g + σ) ^ (1 / 4 : ℝ)),
        mul_assoc, ← Real.rpow_add_of_nonneg (sq_nonneg K) (by norm_num) (by norm_num)]
      norm_num only [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hK, mul_comm]

end Phi44.Proofs.TwoGrad
