module

public import Phi44Eps.Defs.P1b.DynamicExponentDefs
public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.S5.FreeInequalities.Linear
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The second moments of `X_v` for `v ∈ ℓ¹(ℤ³)`

* `integral_pairing`: `𝔼[X_v X_w] = ∑_{x,y} v(x) w(y) 𝔼[φ(x)φ(y)]` for a law with bounded second moments.
* `tendsto_pairing`: dominated convergence for these sums (`paper/phi44eps.tex`, e.vol.l1, line 5464).
* `fieldPairing_periodize`: `v` acts on the torus through its periodisation (line 5457).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LocalLimits

/-- The spins are in `L²` and their second moments are at most `M`. -/
@[expose] def SecondMomentsLe (μ : Measure Field) (M : ℝ) : Prop := ∀ x, MemLp (fun φ : Field => φ x) 2 μ ∧ ∫ φ, φ x ^ 2 ∂μ ≤ M

variable {μ : Measure Field} {M : ℝ} {v w : Field}

private theorem product (h : SecondMomentsLe μ M) (x y : Site) : Integrable (fun φ : Field => φ x * φ y) μ ∧ ∫ φ, ‖φ x * φ y‖ ∂μ ≤ M := by
  have hi : Integrable (fun φ : Field => φ x * φ y) μ := (h x).1.integrable_mul (h y).1
  have hs := ((h x).1.integrable_sq.add (h y).1.integrable_sq).div_const 2
  refine ⟨hi, (integral_mono hi.norm hs fun φ => ?_).trans ?_⟩
  · simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    nlinarith only [sq_nonneg (|φ x| - |φ y|), sq_abs (φ x), sq_abs (φ y)]
  · simp only [Pi.add_apply]
    rw [integral_div, integral_add (h x).1.integrable_sq (h y).1.integrable_sq]
    linarith only [(h x).2, (h y).2]

private theorem abs_pairMoment_le (h : SecondMomentsLe μ M) (x y : Site) : |pairMoment μ x y| ≤ M :=
  (norm_integral_le_integral_norm _).trans (product h x y).2

/-- The second moments of `X_v` as sums over pairs of sites. -/
theorem integral_pairing [IsProbabilityMeasure μ] (h : SecondMomentsLe μ M) (hv : Summable fun x => |v x|) (hw : Summable fun x => |w x|) :
    ∫ φ, fieldPairing v φ * fieldPairing w φ ∂μ = ∑' p : Site × Site, v p.1 * w p.2 * pairMoment μ p.1 p.2 := by
  have hterm (φ : Field) (p : Site × Site) : v p.1 * φ p.1 * (w p.2 * φ p.2) = v p.1 * w p.2 * (φ p.1 * φ p.2) := by ring
  have hae : ∀ᵐ φ ∂μ, fieldPairing v φ * fieldPairing w φ = ∑' p : Site × Site, v p.1 * w p.2 * (φ p.1 * φ p.2) := by
    filter_upwards [(linearObservables μ M v inferInstance h hv).1, (linearObservables μ M w inferInstance h hw).1] with φ h1 h2
    simp only [← hterm φ]
    exact tsum_mul_tsum_of_summable_norm h1 h2
  rw [integral_congr_ae hae, ← integral_tsum_of_summable_integral_norm (F := fun (p : Site × Site) (φ : Field) => v p.1 * w p.2 * (φ p.1 * φ p.2))
    (fun p => (product h p.1 p.2).1.const_mul _)]
  · simp only [integral_const_mul]
    rfl
  · refine ((hv.mul_of_nonneg hw (fun _ => abs_nonneg _) fun _ => abs_nonneg _).mul_right M).of_nonneg_of_le (fun p => integral_nonneg fun _ => norm_nonneg _) fun p => ?_
    simp only [norm_mul (v p.1 * w p.2)]
    rw [integral_const_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (product h p.1 p.2).2 (by positivity)

/-- **Dominated convergence for the second moments of `X_v`.** -/
theorem tendsto_pairing {ι : Type*} {l : Filter ι} {μs : ι → Measure Field} [IsProbabilityMeasure μ] (hs : ∀ᶠ i in l, IsProbabilityMeasure (μs i) ∧ SecondMomentsLe (μs i) M)
    (h : SecondMomentsLe μ M) (hlim : ∀ x y, Tendsto (fun i => pairMoment (μs i) x y) l (𝓝 (pairMoment μ x y))) (hv : Summable fun x => |v x|) (hw : Summable fun x => |w x|) :
    Tendsto (fun i => ∫ φ, fieldPairing v φ * fieldPairing w φ ∂μs i) l (𝓝 (∫ φ, fieldPairing v φ * fieldPairing w φ ∂μ)) := by
  rw [integral_pairing h hv hw]
  have h1 : Tendsto (fun i => ∑' p : Site × Site, v p.1 * w p.2 * pairMoment (μs i) p.1 p.2) l (𝓝 (∑' p : Site × Site, v p.1 * w p.2 * pairMoment μ p.1 p.2)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun p : Site × Site => |v p.1| * |w p.2| * M)
      ((hv.mul_of_nonneg hw (fun _ => abs_nonneg _) fun _ => abs_nonneg _).mul_right M) (fun p => (hlim p.1 p.2).const_mul _) (hs.mono fun i hi p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_pairMoment_le hi.2 _ _) (by positivity)
  refine h1.congr' (hs.mono fun i hi => ?_)
  have := hi.1
  exact (integral_pairing hi.2 hv hw).symm

/-- A summable function acts on a field on the torus through its periodisation. -/
theorem fieldPairing_periodize (n : ℕ) [NeZero n] (hv : Summable fun x => |v x|) (φ : TorusField n) : fieldPairing (periodize n v) φ = fieldPairing v fun x => φ (torusProj n x) := by
  have h1 : Summable fun x => v x * φ (torusProj n x) := by
    refine .of_norm_bounded (hv.mul_right (∑ z, |φ z|)) fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun z => |φ z|) (fun _ _ => abs_nonneg _) (mem_univ _)) (abs_nonneg _)
  have h2 := (h1.hasSum.tsum_fiberwise (torusProj n)).tsum_eq
  rw [fieldPairing, fieldPairing, ← h2]
  refine tsum_congr fun z => ?_
  rw [periodize, ← tsum_mul_right]
  exact tsum_congr fun x => by rw [show torusProj n x = z from x.2]

end Phi44Eps.Proofs.LocalLimits
