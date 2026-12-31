module

public import KPZ.Defs.HelfferSjostrand
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean

/-!
# The supremum norm on periodic heights

Point evaluation and integration on the space of continuous periodic heights.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.PeriodicHeight

variable {l : ℝ≥0∞}

/-- Two periodic heights agree if they agree at every point. -/
@[ext] theorem ext {g h : PeriodicHeight l} (e : ∀ x, g.1 x = h.1 x) : g = h :=
  Subtype.ext (BoundedContinuousFunction.ext e)

/-- The underlying height has the stated period lattice. -/
theorem isPeriodic (g : PeriodicHeight l) : IsPeriodic l g.1 := g.2

private theorem toPeriodic_of_exists {f : Plane → ℝ}
    (hf : ∃ g : PeriodicHeight l, ⇑g.1 = f) : ⇑(toPeriodic l f).1 = f := by
  classical
  rw [toPeriodic, dite_eq_left hf]
  exact hf.choose_spec

/-- Conversion preserves the values of a continuous periodic function. -/
theorem toPeriodic_apply (hl : 0 < l) (hlt : l < ⊤) {f : Plane → ℝ}
    (hc : Continuous f) (hp : IsPeriodic l f) (x : Plane) : (toPeriodic l f).1 x = f x := by
  let h : Height := ⟨f, hc⟩
  obtain ⟨C, hC⟩ := Foundations.Tools.bounded_of_periodic hl hlt (h := h) hp
  let b := BoundedContinuousFunction.mkOfBound h (2 * C) (fun x y => by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith only [hC x, hC y]))
  exact congrFun (toPeriodic_of_exists ⟨⟨b, hp⟩, rfl⟩) x

/-- Conversion is the identity on the periodic space. -/
@[simp] theorem toPeriodic_coe (g : PeriodicHeight l) : toPeriodic l g.1 = g :=
  ext (congrFun (toPeriodic_of_exists ⟨g, rfl⟩))

/-- The continuous-map representative of a converted periodic height is the original height. -/
theorem toContinuousMap_toPeriodic (hl : 0 < l) (hlt : l < ⊤) {h : Height}
    (hp : IsPeriodic l h) : (toPeriodic l h).1.toContinuousMap = h :=
  ContinuousMap.ext (toPeriodic_apply hl hlt h.continuous hp)

/-- Evaluating a function of the height is independent of the periodic representative. -/
theorem onTorus_toPeriodic (hl : 0 < l) (hlt : l < ⊤) (Φ : Height → ℝ) {h : Height}
    (hp : IsPeriodic l h) : onTorus l Φ (toPeriodic l h) = Φ h :=
  congrArg Φ (toContinuousMap_toPeriodic hl hlt hp)

/-- The supremum norm is bounded exactly when all point values satisfy the bound. -/
theorem norm_le_iff {g : PeriodicHeight l} {C : ℝ} (hC : 0 ≤ C) :
    ‖g‖ ≤ C ↔ ∀ x, |g.1 x| ≤ C := by
  change ‖g.1‖ ≤ C ↔ _
  simpa only [Real.norm_eq_abs] using
    (BoundedContinuousFunction.norm_le (f := g.1) hC)

/-- A point value is bounded by the supremum norm. -/
theorem abs_apply_le_norm (g : PeriodicHeight l) (x : Plane) : |g.1 x| ≤ ‖g‖ :=
  (norm_le_iff (norm_nonneg g)).mp le_rfl x

/-- Evaluation at a point as a continuous linear functional. -/
@[expose] def evalCLM (x : Plane) : PeriodicHeight l →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => g.1 x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun g => by
        change ‖g.1 x‖ ≤ 1 * ‖g‖
        simpa only [Real.norm_eq_abs, one_mul] using abs_apply_le_norm g x)

@[simp] theorem evalCLM_apply (x : Plane) (g : PeriodicHeight l) : evalCLM x g = g.1 x := rfl

/-- Every periodic height is integrable against a finite measure. -/
theorem integrable (μ : Measure Plane) [IsFiniteMeasure μ] (g : PeriodicHeight l) :
    Integrable (fun x => g.1 x) μ :=
  (integrable_const ‖g‖).mono' g.1.continuous.aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (abs_apply_le_norm g x))

private theorem integral_bound (μ : Measure Plane) [IsFiniteMeasure μ] (g : PeriodicHeight l) :
    ‖∫ x, g.1 x ∂μ‖ ≤ μ.real Set.univ * ‖g‖ := by
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (abs_apply_le_norm g x))

/-- Integration against a finite measure as a continuous linear functional. -/
def integralCLM (μ : Measure Plane) [IsFiniteMeasure μ] : PeriodicHeight l →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ x, g.1 x ∂μ
      map_add' := fun g h => integral_add (integrable μ g) (integrable μ h)
      map_smul' := fun c g => integral_smul c (fun x => g.1 x) }
    (μ.real Set.univ) (integral_bound μ)

@[simp] theorem integralCLM_apply (μ : Measure Plane) [IsFiniteMeasure μ]
    (g : PeriodicHeight l) : integralCLM μ g = ∫ x, g.1 x ∂μ := by
  unfold integralCLM
  rfl

variable {g h : Height}

/-- Converting periodic heights preserves differences. -/
theorem toPeriodic_sub (hl : 0 < l) (hlt : l < ⊤) (hg : IsPeriodic l g) (hh : IsPeriodic l h) :
    toPeriodic l (g - h : Height) = toPeriodic l g - toPeriodic l h := by
  apply ext
  intro x
  have hp : IsPeriodic l (g - h : Height) := fun z hz y => by
    change g (y + z) - h (y + z) = g y - h y
    rw [hg z hz y, hh z hz y]
  change (toPeriodic l (g - h : Height)).1 x = (toPeriodic l g).1 x - (toPeriodic l h).1 x
  rw [toPeriodic_apply hl hlt (g - h).continuous hp,
    toPeriodic_apply hl hlt g.continuous hg, toPeriodic_apply hl hlt h.continuous hh]
  rfl

end KPZ.PeriodicHeight
