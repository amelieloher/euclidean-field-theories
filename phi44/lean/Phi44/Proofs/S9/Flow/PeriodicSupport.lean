module

public import Phi44.Proofs.S9.Flow.PeriodicScore
public import Phi44.Defs.Fnd.Defs
import Phi44.Proofs.S9.Flow.ShiftSupport
import Phi44.Proofs.S7.RefZ4Limit.Kernels
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import all Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Full support after the last block noise

A periodic unit-site shift converges to the corresponding lattice
unit-site shift in the weighted norm. Applying the translation
comparison to all single-site shifts gives full support at any
positive level (paper line 2946).
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs

private theorem weighted_add {N : ℕ} [NeZero N] {w : Site → ℝ}
    (hw : Summable (fun i => |w i|)) (f g : TorusField N) :
    criticalFlow_periodicField w hw (f + g) =
      criticalFlow_periodicField w hw f + criticalFlow_periodicField w hw g := by
  apply Subtype.ext
  funext i
  change w i * (f (refZ4Reduce N i) + g (refZ4Reduce N i)) =
    w i * f (refZ4Reduce N i) + w i * g (refZ4Reduce N i)
  rw [mul_add]

private theorem periodic_shift_limit {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    (hN : Tendsto N atTop atTop) {w : Site → ℝ} (hw : Summable (fun i => |w i|))
    (i : Site) (hwi : w i ≠ 0) (d : ℝ) :
    Tendsto (fun n => criticalFlow_periodicField w hw
      (Pi.single (refZ4Reduce (N n) i) (d / w i) : TorusField (N n))) atTop
      (𝓝 (lp.single 1 i d)) := by
  let v (n : ℕ) := criticalFlow_periodicField w hw
    (Pi.single (refZ4Reduce (N n) i) (d / w i) : TorusField (N n))
  let u : (lp (fun _ : Site => ℝ) 1) := lp.single 1 i d
  let E (n : ℕ) (j : Site) : (lp (fun _ : Site => ℝ) 1) := lp.single 1 j (v n j)
  let e (j : Site) : (lp (fun _ : Site => ℝ) 1) := lp.single 1 j (u j)
  have he (j : Site) : ∀ᶠ n in atTop, refZ4Reduce (N n) j = refZ4Reduce (N n) i ↔ j = i := by
    filter_upwards [refZ4_eventually_coord j hN, refZ4_eventually_coord i hN] with n hj hi
    exact ⟨fun h => by rw [← refZ4_torusLift_reduce j hj, ← refZ4_torusLift_reduce i hi, h],
      congrArg (refZ4Reduce (N n))⟩
  have ht (j : Site) : Tendsto (fun n => E n j) atTop (𝓝 (e j)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he j] with n hn
    dsimp only [E, e]
    congr 1
    change u j = w j * (Pi.single (refZ4Reduce (N n) i) (d / w i) : TorusField (N n))
      (refZ4Reduce (N n) j)
    by_cases h : j = i
    · subst j
      rw [Pi.single_eq_same, mul_div_cancel₀ _ hwi]
      exact lp.single_apply_self (E := fun _ : Site => ℝ) 1 i d
    · rw [Pi.single_eq_of_ne (fun h' => h (hn.mp h')), mul_zero]
      exact lp.single_apply_ne (E := fun _ : Site => ℝ) 1 i d h
  have hB := hw.mul_right |d / w i|
  have hE (n : ℕ) (j : Site) : ‖E n j‖ ≤ |w j| * |d / w i| := by
    rw [show E n j = lp.single 1 j (v n j) from rfl, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1),
      Real.norm_eq_abs]
    change |w j * (Pi.single (refZ4Reduce (N n) i) (d / w i) : TorusField (N n))
      (refZ4Reduce (N n) j)| ≤ _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    by_cases h : refZ4Reduce (N n) j = refZ4Reduce (N n) i
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, abs_zero]
      exact abs_nonneg _
  have hv (n : ℕ) : ∑' j, E n j = v n :=
    (lp.hasSum_single (show (1 : ℝ≥0∞) ≠ ⊤ from ENNReal.one_ne_top) (v n)).tsum_eq
  have hu : ∑' j, e j = u :=
    (lp.hasSum_single (show (1 : ℝ≥0∞) ≠ ⊤ from ENNReal.one_ne_top) u).tsum_eq
  simpa only [hv, hu] using tendsto_tsum_of_dominated_convergence hB ht (.of_forall hE)

variable [MeasurableSpace (lp (fun _ : Site => ℝ) 1)] [BorelSpace (lp (fun _ : Site => ℝ) 1)]

/-- The weak limit of periodized observations with independent standard
Gaussian noise has full support in the weighted field space. -/
public theorem criticalFlow_periodicNoise_support {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    (hN : Tendsto N atTop atTop) {w : Site → ℝ} (hw : Summable (fun i => |w i|))
    (hw₀ : ∀ i, w i ≠ 0) {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (η : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (η n)]
    (L : ∀ n, X n → TorusField (N n)) (hL : ∀ n, Measurable (L n))
    {μ : ℕ → ProbabilityMeasure (lp (fun _ : Site => ℝ) 1)} {ξ : ProbabilityMeasure (lp (fun _ : Site => ℝ) 1)}
    (hμ : Tendsto μ atTop (𝓝 ξ))
    (hmap : ∀ n, (μ n : Measure (lp (fun _ : Site => ℝ) 1)) =
      ((η n).prod (stdGaussianField (TorusSite (N n)))).map
        (fun p => criticalFlow_periodicField w hw (L n p.1 + p.2))) :
    (ξ : Measure (lp (fun _ : Site => ℝ) 1)).IsOpenPosMeasure := by
  apply criticalFlow_support_of_singleShifts ξ
  intro x hx i d
  let F (n : ℕ) (p : X n × TorusField (N n)) := criticalFlow_periodicField w hw (L n p.1 + p.2)
  have hF (n : ℕ) : Measurable (F n) := (criticalFlow_periodicField_continuous hw).measurable.comp
    (((hL n).comp measurable_fst).add measurable_snd)
  apply criticalFlow_noiseSupport_shift (F := F) hF hμ hmap (periodic_shift_limit hN hw i (hw₀ i) d)
    (fun n => refZ4Reduce (N n) i) (d / w i) _ hx
  intro n y z
  change criticalFlow_periodicField w hw (L n y + (z + Pi.single _ _)) =
    criticalFlow_periodicField w hw (L n y + z) + criticalFlow_periodicField w hw (Pi.single _ _)
  rw [← add_assoc, weighted_add]

end Phi44.Proofs
