module

public import Phi44.Proofs.P1.OU.CorrectorPositivity
public import Phi44.Proofs.P1.OU.CorrectorBilinear
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Phi44.Proofs.S1314.Analytic.TorusForm

/-!
# Resolvent coercivity for translation sectors

The norm of a single component of a phased vector in a translation sector
equals its averaged vector norm. Testing the equation with the vector itself
therefore gives the scalar component estimate used in paper line 4971.
-/

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Phi44.Proofs

variable {L : ℕ} [NeZero L]

/-- Translation combined with a complex phase of unit norm preserves each
component's Gibbs `L²` norm. -/
public theorem ou_corrector_component_norm (mass g : ℝ)
    (u : TorusField L → TorusSite L → ℂ) (c : TorusSite L → ℂ)
    (hu : ∀ x, MemLp (fun φ => u φ x) 2 (torusGibbs L mass g)) (hc : ∀ x, ‖c x‖ = 1)
    (hSector : ∀ x, ∀ᵐ φ ∂torusGibbs L mass g,
      u φ x = c x * torusShift L x (fun ψ => u ψ 0) φ)
    (x : TorusSite L) :
    lpNorm (fun φ => u φ x) 2 (torusGibbs L mass g) =
      lpNorm (fun φ => u φ 0) 2 (torusGibbs L mass g) := by
  let μ := torusGibbs L mass g
  let S := fun (φ : TorusField L) y => φ (y + x)
  let F := fun φ => u φ 0
  have hS : MeasurePreserving S μ μ := measurePreserving_torusGibbs_shift mass g x
  have hm := (hu 0).comp_measurePreserving hS
  have he : eLpNorm (fun φ => u φ x) 2 μ = eLpNorm (F ∘ S) 2 μ := by
    refine eLpNorm_congr_norm_ae (hu x).aestronglyMeasurable hm.aestronglyMeasurable ?_
    filter_upwards [hSector x] with φ hφ
    rw [hφ, norm_mul, hc x, one_mul]
    rfl
  change lpNorm (fun φ => u φ x) 2 μ = lpNorm F 2 μ
  rw [← toReal_eLpNorm, ← toReal_eLpNorm,
    he, eLpNorm_comp_measurePreserving (hu 0).aestronglyMeasurable hS]

omit [NeZero L] in
private theorem ou_lpNorm_eq_norm_toLp {μ : Measure (TorusField L)}
    {u : TorusField L → ℂ} (hu : MemLp u 2 μ) : lpNorm u 2 μ = ‖hu.toLp u‖ := by
  rw [Lp.norm_toLp, toReal_eLpNorm]

/-- A component bound for the unnormalized resolvent. For a solution whose
components have equal norms, any uniform bound on the component norms of
its forcing gives the corresponding bound on one solution component. -/
public theorem ou_corrector_resolvent_component_le (mass g : ℝ) (hg : 0 < g)
    {r : ℝ} (hr : 0 < r)
    {u : TorusField L → TorusSite L → ℂ} {U : TorusSite L → TorusField L → TorusSite L → ℂ}
    (hu : HVecDomain (torusGibbs L mass g) u U)
    (hNorm : ∀ x, lpNorm (fun φ => u φ x) 2 (torusGibbs L mass g) =
      lpNorm (fun φ => u φ 0) 2 (torusGibbs L mass g))
    (f : TorusField L → TorusSite L → ℂ)
    (hf : ∀ x, MemLp (fun φ => f φ x) 2 (torusGibbs L mass g))
    (B : ℝ) (hB : ∀ x, lpNorm (fun φ => f φ x) 2 (torusGibbs L mass g) ≤ B)
    (heq : hForm (torusGibbs L mass g) mass g u U u U +
        ((r ^ 2)⁻¹ : ℝ) * l2InnerField (torusGibbs L mass g) u u =
      l2InnerField (torusGibbs L mass g) u f) :
    lpNorm (fun φ => u φ 0) 2 (torusGibbs L mass g) ≤ r ^ 2 * B := by
  let μ := torusGibbs L mass g
  let N := lpNorm (fun φ => u φ 0) 2 μ
  let n : ℝ := Fintype.card (TorusSite L)
  let s := (r ^ 2)⁻¹
  have hn : 0 < n := by
    change 0 < (Fintype.card (TorusSite L) : ℝ)
    exact_mod_cast Fintype.card_pos (α := TorusSite L)
  have hN : 0 ≤ N := lpNorm_nonneg
  have hLp (x : TorusSite L) := (hu x).1.1
  have hSelf : (l2InnerField μ u u).re = n * N ^ 2 := by
    rw [ou_l2InnerField_eq_sum hLp hLp, Complex.re_sum]
    calc
      _ = ∑ _x : TorusSite L, N ^ 2 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [ou_l2Inner_eq_inner (hLp x) (hLp x)]
        change RCLike.re ⟪(hLp x).toLp _, (hLp x).toLp _⟫_ℂ = N ^ 2
        rw [← norm_sq_eq_re_inner, ← ou_lpNorm_eq_norm_toLp (hLp x), hNorm]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hPair : (l2InnerField μ u f).re ≤ n * (N * B) := by
    rw [ou_l2InnerField_eq_sum hLp hf, Complex.re_sum]
    calc
      _ ≤ ∑ _x : TorusSite L, N * B := by
        apply Finset.sum_le_sum
        intro x _
        rw [ou_l2Inner_eq_inner (hLp x) (hf x)]
        apply ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
        rw [← ou_lpNorm_eq_norm_toLp (hLp x), ← ou_lpNorm_eq_norm_toLp (hf x), hNorm]
        exact mul_le_mul_of_nonneg_left (hB x) hN
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hEnergy := ou_corrector_form_nonneg mass g hg u U hu
  have hRe := congrArg Complex.re heq
  change (hForm μ mass g u U u U).re + ((s : ℂ) * l2InnerField μ u u).re =
    (l2InnerField μ u f).re at hRe
  rw [Complex.re_ofReal_mul, hSelf] at hRe
  have hle : n * (s * N ^ 2) ≤ n * (N * B) := by
    rw [mul_left_comm n s]
    linarith only [hRe, hEnergy, hPair]
  have hcore := le_of_mul_le_mul_left hle hn
  change N ≤ r ^ 2 * B
  by_cases hnz : N = 0
  · rw [hnz]
    exact mul_nonneg (sq_nonneg r) (lpNorm_nonneg.trans (hB 0))
  · have hh : N * (s * N) ≤ N * B := by convert hcore using 1; ring
    have hh' := le_of_mul_le_mul_left hh (lt_of_le_of_ne hN (Ne.symm hnz))
    have hh'' := mul_le_mul_of_nonneg_left hh' (sq_nonneg r)
    simpa only [s, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul] using hh''

end Phi44.Proofs
