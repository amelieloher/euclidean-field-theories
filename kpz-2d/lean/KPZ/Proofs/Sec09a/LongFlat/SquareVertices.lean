module

public import KPZ.Defs.Sec09a.Setting
import KPZ.Proofs.Foundations.Convexity.SemiconvexCube
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import KPZ.Proofs.Common.GaussianKernels

/-!
# Vertex estimates for the upper forecasts

The height at a point of a unit square is bounded by the maximum over its vertices plus one,
as used to mark squares in Step 2 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace KPZ.LongFlat

/-- The vertex indexed by two choices of lower or upper coordinate. -/
def unitSquareVertex (z : Fin 2 → ℤ) (e : Fin 2 → Bool) : Plane :=
  latticePoint fun i => z i + if e i then 1 else 0

/-- The height with one endpoint fixed at zero. -/
@[expose] noncomputable def oneEndHeight {Ω : Type*} [MeasurableSpace Ω] (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (s t : ℝ) (right : Bool) (x : Plane) (ω : Ω) : ℝ :=
  if right then twoEndedHeight η d v ξ s t 0 x ω else twoEndedHeight η d v ξ s t x 0 ω

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

private theorem heightSemiconvex (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {s t : ℝ} (hst : s + 2 ≤ t) (ω : Ω) :
    ConvexOn ℝ Set.univ (fun z : Plane × Plane =>
      twoEndedHeight η d v ξ s t z.1 z.2 ω + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) / 2) := by
  have h := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ s t hst).2.2.1 ω
  let L : (Plane × Plane) →ₗ[ℝ] Plane := LinearMap.snd ℝ Plane Plane - LinearMap.fst ℝ Plane Plane
  have hL (z : Plane × Plane) : L z = z.2 - z.1 := rfl
  have hpos : 0 < t - s := by linarith
  have hnorm : ConvexOn ℝ Set.univ (fun x : Plane => ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have hsub : ConvexOn ℝ Set.univ (fun z : Plane × Plane =>
      (2 * (t - s))⁻¹ * ‖L z‖ ^ 2 + -Real.log (2 * Real.pi * (t - s))⁻¹) := by
    have hh := ((hnorm.comp_linearMap L).smul (show 0 ≤ (2 * (t - s))⁻¹ by positivity))
    have hh' : ConvexOn ℝ Set.univ (fun z : Plane × Plane => (2 * (t - s))⁻¹ * ‖L z‖ ^ 2) :=
      hh
    exact hh'.add (convexOn_const _ convex_univ)
  convert h.add hsub using 1
  funext z
  simp only [Pi.add_apply, hL, KPZ.log_heatKernel_inv hpos, div_eq_mul_inv]
  ring

private theorem convexOneEndCoordinates (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {s t : ℝ} (hst : s + 2 ≤ t) (ω : Ω) (right : Bool) :
    ConvexOn ℝ Set.univ (fun w : Fin 2 → ℝ =>
      oneEndHeight η d v ξ s t right (WithLp.toLp 2 w) ω + (∑ i, w i ^ 2) / 2) := by
  let L : (Fin 2 → ℝ) →ₗ[ℝ] Plane := ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).toLinearMap
  have hL (w : Fin 2 → ℝ) : L w = WithLp.toLp 2 w := rfl
  have hn (w : Fin 2 → ℝ) : ‖(WithLp.toLp 2 w : Plane)‖ ^ 2 = ∑ i, w i ^ 2 :=
    EuclideanSpace.real_norm_sq_eq _
  have h := heightSemiconvex (η := η) hd hv hξ hst ω
  cases right
  · have hh := h.comp_linearMap (L.prod (0 : (Fin 2 → ℝ) →ₗ[ℝ] Plane))
    simpa only [oneEndHeight, Bool.false_eq_true, ↓reduceIte, Function.comp_def,
      LinearMap.prod_apply, Function.prod_apply, hL, LinearMap.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, hn, Set.preimage_univ, WithLp.ofLp_zero, Pi.zero_apply, Finset.sum_const_zero] using hh
  · have hh := h.comp_linearMap ((0 : (Fin 2 → ℝ) →ₗ[ℝ] Plane).prod L)
    simpa only [oneEndHeight, ↓reduceIte, Function.comp_def, LinearMap.prod_apply, Function.prod_apply, hL,
      LinearMap.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, hn,
      Set.preimage_univ, WithLp.ofLp_zero, Pi.zero_apply, Finset.sum_const_zero] using hh

/-- The two end choices obey the same vertex bound. -/
theorem oneEndHeightLeVertex (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {s t : ℝ} (hst : s + 2 ≤ t) (right : Bool) (x : Plane) (ω : Ω) :
    ∃ e : Fin 2 → Bool, oneEndHeight η d v ξ s t right x ω ≤
      oneEndHeight η d v ξ s t right (unitSquareVertex (squareIndex 0 x) e) ω + 1 := by
  let f : (Fin 2 → ℝ) → ℝ := fun w => oneEndHeight η d v ξ s t right (WithLp.toLp 2 w) ω
  let z := squareIndex 0 x
  let a : Fin 2 → ℝ := fun i => (z i : ℝ) + 1 / 2
  have hx (i : Fin 2) : |x i - a i| ≤ 1 / 2 := by
    have hzi : z i = ⌊x i⌋ := by simp [z, squareIndex]
    dsimp only [a]
    rw [hzi]
    exact abs_le.2 ⟨by linarith only [Int.floor_le (x i)],
      by linarith only [Int.lt_floor_add_one (x i)]⟩
  let fV (e : Fin 2 → Bool) := f (fun i => a i + if e i then (1 / 2 : ℝ) else -(1 / 2))
  obtain ⟨e, he⟩ := exists_eq_ciSup_of_finite (f := fV)
  have hc := (Foundations.semiconvexCube 2 f (convexOneEndCoordinates (η := η) hd hv hξ hst ω right)
    (1 / 2) (by norm_num) a (WithLp.ofLp x) hx).1
  change f (WithLp.ofLp x) ≤ (⨆ e, fV e) + (2 : ℕ) * (1 / 2 : ℝ) ^ 2 / 2 at hc
  rw [← he] at hc
  have hvertex : WithLp.toLp 2 (fun i => a i + if e i then (1 / 2 : ℝ) else -(1 / 2)) =
      unitSquareVertex z e := by
    apply congrArg (WithLp.toLp 2)
    funext i
    change a i + (if e i then (1 / 2 : ℝ) else -(1 / 2)) =
      ((z i + if e i then 1 else 0 : ℤ) : ℝ)
    cases e i
    · simp [a]
    · simp [a]
      ring
  change oneEndHeight η d v ξ s t right x ω ≤
    oneEndHeight η d v ξ s t right
      (WithLp.toLp 2 (fun i => a i + if e i then (1 / 2 : ℝ) else -(1 / 2))) ω +
      (2 : ℕ) * (1 / 2 : ℝ) ^ 2 / 2 at hc
  rw [hvertex] at hc
  exact ⟨e, hc.trans (by linarith)⟩

end KPZ.LongFlat
