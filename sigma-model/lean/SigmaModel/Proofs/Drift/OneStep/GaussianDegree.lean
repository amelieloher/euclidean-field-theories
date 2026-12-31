module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SigmaModel.Proofs.Drift.Ward.Jets

/-!
# Highest input degree in `DriftMapOneStepBounds`

L2385 and L2396. Taking the top external derivative of a translated
multilinear diagonal removes the Gaussian shift. The calculation applies
to any probability measure with the required mixed moments.
-/

public section

open MeasureTheory

namespace SigmaModel.DriftMapOneStepBounds

/-- The highest derivative of a translated multilinear diagonal keeps every argument
from the increment. -/
theorem top_shifted_integral_deriv {m : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    (B : E [×m]→L[ℝ] ℝ) (v : Fin m → E) (z : Ω → Fin m → E)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hInt : ∀ s : Finset (Fin m), Integrable (fun a => B (s.piecewise v (z a))) μ) :
    iteratedDeriv m (fun t : ℝ => ∫ a, B (t • v + z a) ∂μ) 0 =
      (m.factorial : ℝ) * B v := by
  classical
  let c (s : Finset (Fin m)) := ∫ a, B (s.piecewise v (z a)) ∂μ
  have hterm (s : Finset (Fin m)) (a : Ω) (t : ℝ) :
      B (s.piecewise (t • v) (z a)) = t ^ s.card * B (s.piecewise v (z a)) := by
    have hargs : s.piecewise (t • v) (z a) =
        fun i => (if i ∈ s then t else 1) • s.piecewise v (z a) i := by
      funext i
      by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
    rw [hargs, B.map_smul_univ]
    simp only [Finset.prod_ite_mem_eq, Finset.prod_const, smul_eq_mul]
  have hfun : (fun t : ℝ => ∫ a, B (t • v + z a) ∂μ) =
      fun t => ∑ s : Finset (Fin m), t ^ s.card * c s := by
    funext t
    simp_rw [B.map_add_univ, hterm]
    rw [integral_finsetSum _ (fun s _ => (hInt s).const_mul _)]
    exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _
  rw [hfun, iteratedDeriv_fun_sum (fun s _ => by fun_prop)]
  have hpow (s : Finset (Fin m)) :
      iteratedDeriv m (fun t : ℝ => t ^ s.card * c s) 0 =
        (if m = s.card then (s.card.factorial : ℝ) else 0) * c s := by
    have heq : (fun t : ℝ => t ^ s.card * c s) = fun t => c s * t ^ s.card :=
      funext fun t => mul_comm _ _
    rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    split_ifs <;> simp [mul_comm]
  simp_rw [hpow]
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin m))]
  · simp [c]
  · intro s _ hs
    have hn : m ≠ s.card := fun h => hs
      (s.card_eq_iff_eq_univ.mp (h.symm.trans (Fintype.card_fin m).symm))
    simp [hn]
  · simp


private theorem diagonal_derivative {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} (hf : ContDiffAt ℝ m f 0)
    (v : E) : iteratedFDeriv ℝ m f 0 (fun _ => v) =
      iteratedDeriv m (fun t : ℝ => f (t • v)) 0 := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have h := DriftWard.iterated_linear_precomp L (x := (0 : ℝ)) (j := m)
    (by simpa only [map_zero] using hf)
  have hE := congrArg (fun A : ℝ [×m]→L[ℝ] ℝ => A (fun _ => 1)) h
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] at hE
  simpa [L, Function.comp_def] using hE.symm

/-- At top degree the translated expectation has the same Fréchet jet as
the untranslated diagonal. -/
theorem top_shifted_integral_fderiv {m : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ω]
    (B : E [×m]→L[ℝ] ℝ) (z : Ω → Fin m → E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hInt : ∀ v (s : Finset (Fin m)),
      Integrable (fun a => B (s.piecewise (fun _ => v) (z a))) μ)
    (hf : ContDiffAt ℝ ⊤ (fun v : E => ∫ a, B ((fun _ => v) + z a) ∂μ) 0) :
    iteratedFDeriv ℝ m (fun v : E => ∫ a, B ((fun _ => v) + z a) ∂μ) 0 =
      iteratedFDeriv ℝ m (fun v : E => B (fun _ => v)) 0 := by
  let f (v : E) := ∫ a, B ((fun _ => v) + z a) ∂μ
  let g (v : E) := B (fun _ => v)
  have hg : ContDiffAt ℝ ⊤ g 0 := by
    let L : E →L[ℝ] (Fin m → E) :=
      ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E
    exact (B.contDiff.comp L.contDiff).contDiffAt
  have hfg : DriftWard.diagonalTerm (iteratedFDeriv ℝ m f 0) =
      DriftWard.diagonalTerm (iteratedFDeriv ℝ m g 0) := by
    funext v
    unfold DriftWard.diagonalTerm
    congr 1
    rw [diagonal_derivative (hf.of_le le_top) v]
    have he := top_shifted_integral_deriv B (fun _ => v) z μ (hInt v)
    change iteratedDeriv m (fun t : ℝ => f (t • v)) 0 = _ at he
    rw [he]
    change _ = (iteratedFDeriv ℝ m (fun v : E => B (fun _ => v)) 0) (fun _ => v)
    rw [B.iteratedFDeriv_comp_diagonal]
    simp [nsmul_eq_mul, Fintype.card_perm]
  change iteratedFDeriv ℝ m f 0 = iteratedFDeriv ℝ m g 0
  rw [← DriftWard.iterated_diagonalTerm_same hf, hfg, DriftWard.iterated_diagonalTerm_same hg]

end SigmaModel.DriftMapOneStepBounds
