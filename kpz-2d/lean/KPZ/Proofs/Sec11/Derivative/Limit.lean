module

public import KPZ.Statements.Sec11.Derivative
public import KPZ.Statements.Sec11.Existence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Order.Compact

/-! # The minimum of the derivative rate on a closed disk

The height update gives nonnegativity. Compactness gives attainment and the
continuity needed for the joint continuous mapping argument.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace KPZ.DerivativeProof

private theorem rate_continuous (Z : Landscape × LimitHeight) (d : DerivativeDisk) :
    Continuous (derivativeRate Z d) := by
  unfold derivativeRate landscapeValue
  fun_prop

/-- The limiting rate is nonnegative and its minimum over the observing disk is attained. -/
public theorem ae_rate_minimum (h3 : strong_limit_exists_and_fixed_time_properties.Stmt)
    {η : Mollifier} {Cw : ℝ} (hCw : 1 ≤ Cw)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} {S : ℕ → StationaryScale η Cw}
    (hS : StrongLimitAlong P Z S) (d : DerivativeDisk) :
    ∀ᵐ ω ∂P, (∀ x : Plane, 0 ≤ derivativeRate (Z ω) d x) ∧
      IsLeast (derivativeRate (Z ω) d '' Metric.closedBall d.center d.radius)
        (sInf (derivativeRate (Z ω) d '' Metric.closedBall d.center d.radius)) := by
  have h := (h3 η Cw hCw).2 Ω P Z ⟨S, hS⟩ |>.2.2.1
    d.times.1.1 d.times.1.2 d.times.2
  filter_upwards [h] with ω hω
  refine ⟨fun x => ?_, ?_⟩
  · have hx := (hω d.endpoint).1 x
    unfold derivativeRate
    linarith
  · exact ((isCompact_closedBall d.center d.radius).image (rate_continuous (Z ω) d)).isLeast_sInf
      (Nonempty.image _ ⟨d.center, Metric.mem_closedBall_self d.radius_pos.le⟩)

/-- The compact minimum as a function of the three prelimit or limit slices. -/
@[expose] public noncomputable def sliceMinimum (d : DerivativeDisk)
    (L : KernelSlice) (hs ht : Height) : ℝ :=
  sInf ((fun x => ht d.endpoint - hs x - L (x, d.endpoint)) ''
    Metric.closedBall d.center d.radius)

/-- The compact minimum is continuous jointly in the kernel and height slices. -/
public theorem continuous_sliceMinimum (d : DerivativeDisk) :
    Continuous (fun p : KernelSlice × Height × Height => sliceMinimum d p.1 p.2.1 p.2.2) := by
  unfold sliceMinimum
  apply (isCompact_closedBall d.center d.radius).continuous_sInf
  change Continuous fun p : (KernelSlice × Height × Height) × Plane =>
    p.1.2.2 d.endpoint - p.1.2.1 p.2 - p.1.1 (p.2, d.endpoint)
  fun_prop

/-- The compact minimum read from the slices agrees with the minimum in the statement. -/
public theorem sliceMinimum_limit_eq (Z : Landscape × LimitHeight) (d : DerivativeDisk) :
    sliceMinimum d (kernelSlice Z.1 d.times) (limitHeightSlice Z.2 d.times.1.1)
      (limitHeightSlice Z.2 d.times.1.2) =
      sInf (derivativeRate Z d '' Metric.closedBall d.center d.radius) := rfl

/-- The fields and the corresponding slice minima converge jointly on any finite lists. -/
public theorem tendsto_sliceMinima {η : Mollifier} {Cw : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} {S : ℕ → StationaryScale η Cw}
    (hS : StrongLimitAlong P Z S) {k m j : ℕ} (times : Fin k → OrderedTimes)
    (heightTimes : Fin m → ℝ) (disks : Fin j → DerivativeDisk) :
    TendstoInDistribution
      (fun n (ω : (S n).toKernelScale.Ω) =>
        ((fun i => (S n).toKernelScale.continuousSlice η (times i) ω),
          (fun i => (S n).heightSlice (heightTimes i) ω),
          fun i => sliceMinimum (disks i)
            ((S n).toKernelScale.continuousSlice η (disks i).times ω)
            ((S n).heightSlice (disks i).times.1.1 ω)
            ((S n).heightSlice (disks i).times.1.2 ω))) atTop
      (fun ω => ((fun i => kernelSlice (Z ω).1 (times i)),
        (fun i => limitHeightSlice (Z ω).2 (heightTimes i)),
        fun i => sInf (derivativeRate (Z ω) (disks i) ''
          Metric.closedBall (disks i).center (disks i).radius)))
      (fun n => (S n).toKernelScale.P) P := by
  let t : Fin (k + j) → OrderedTimes := Fin.addCases times (fun i => (disks i).times)
  let u : Fin (m + (j + j)) → ℝ := Fin.addCases heightTimes
    (Fin.addCases (fun i => (disks i).times.1.1) (fun i => (disks i).times.1.2))
  let A := (Fin (k + j) → KernelSlice) × (Fin (m + (j + j)) → Height)
  let B := (Fin k → KernelSlice) × (Fin m → Height) × (Fin j → ℝ)
  let K (p : A) (i : Fin (k + j)) : KernelSlice := p.1 i
  let H (p : A) (i : Fin (m + (j + j))) : Height := p.2 i
  have hK (i : Fin (k + j)) : Continuous fun p => K p i :=
    (continuous_apply i).comp continuous_fst
  have hH (i : Fin (m + (j + j))) : Continuous fun p => H p i :=
    (continuous_apply i).comp continuous_snd
  let F (p : A) : B :=
    ((fun i => K p (Fin.castAdd j i)),
      (fun i => H p (Fin.castAdd (j + j) i)),
      fun i => sliceMinimum (disks i) (K p (Fin.natAdd k i))
        (H p (Fin.natAdd m (Fin.castAdd j i))) (H p (Fin.natAdd m (Fin.natAdd j i))))
  have hF : Continuous F :=
    (continuous_pi fun i => hK (Fin.castAdd j i)).prodMk
      ((continuous_pi fun i => hH (Fin.castAdd (j + j) i)).prodMk
        (continuous_pi fun i => (continuous_sliceMinimum (disks i)).comp
          ((hK (Fin.natAdd k i)).prodMk ((hH (Fin.natAdd m (Fin.castAdd j i))).prodMk
            (hH (Fin.natAdd m (Fin.natAdd j i)))))))
  have hkB : BorelSpace (Fin k → KernelSlice) := Pi.borelSpace
  have hmB : BorelSpace (Fin m → Height) := Pi.borelSpace
  have hjB : BorelSpace (Fin j → ℝ) := Pi.borelSpace
  have hB : BorelSpace B := by dsimp [B]; infer_instance
  simpa only [F, K, H, t, u, Function.comp_def, Prod.fst, Prod.snd, Fin.addCases_left,
    Fin.addCases_right, sliceMinimum_limit_eq] using (hS.2.2 _ _ t u).continuous_comp hF

end KPZ.DerivativeProof
