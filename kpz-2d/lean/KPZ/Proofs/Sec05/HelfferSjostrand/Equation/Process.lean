module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.TangentDrift
public import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Versions
public import KPZ.Proofs.Sec05.HelfferSjostrand.Periodic
import KPZ.Proofs.Foundations.Flow.Primitive
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction

/-!
# The heights used to represent the tangent flow

For a smooth test direction, adding a large constant gives a positive perturbation
of the Cole–Hopf initial value. The solution with the shifted initial height uses
the same noise as the unperturbed solution in (2.2).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.HelfferSjostrand.Equation

open Foundations Foundations.FlowExistence

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {h : Height} {a : PeriodicHeight l}

/-- The two solutions of (2.2), their initial heights and their common noise `W`. -/
public structure TangentPaths (P : Measure Ω) (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace l → Ω → ℝ) (h : Height) (a : PeriodicHeight l) where
  hShift : Height
  smooth : ContDiff ℝ (⊤ : ℕ∞) h
  smoothShift : ContDiff ℝ (⊤ : ℕ∞) hShift
  periodic : IsPeriodic l h
  periodicShift : IsPeriodic l hShift
  positive : ∀ x, 0 < a.1 x + (‖a‖ + 1)
  shift_eq : ∀ x, hShift x = h x + Real.log (a.1 x + (‖a‖ + 1))
  noise : ℝ → Ω → Height
  noise_measurable : ∀ t, Measurable (noise t)
  noise_increment : ∀ s t, s ≤ t → ∀ᵐ ω ∂P, ∀ x,
    noise t ω x - noise s ω x = noiseField η d v ξ s t x ω
  noise_continuous : ∀ᵐ ω ∂P, Continuous (fun p : ℝ × Plane => noise p.1 ω p.2)
  Y : PositiveSolution P l 0 (pairPotential η d v 0) noise (fun q ω => flow η d v ξ 0 q h ω)
  YShift : PositiveSolution P l 0 (pairPotential η d v 0) noise
    (fun q ω => flow η d v ξ 0 q hShift ω)
  trace : ∀ᵐ ω ∂P, Tendsto (fun q => Y.height (q, ω)) (𝓝[>] 0) (𝓝 h)
  traceShift : ∀ᵐ ω ∂P, Tendsto (fun q => YShift.height (q, ω)) (𝓝[>] 0) (𝓝 hShift)

public theorem exists_tangentPaths [IsProbabilityMeasure P] (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    (hp : IsPeriodic l h) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (ha : ContDiff ℝ (⊤ : ℕ∞) (a.1 : Plane → ℝ)) :
    Nonempty (TangentPaths P η d v ξ h a) := by
  obtain ⟨h', hs, hp', hpos, he⟩ := exists_shiftedHeight hh ha hp
  obtain ⟨W, hWm, _, hW, hWr⟩ := noisePrimitive η d v l hd hv hdl hlt Ω P ξ hξ
  obtain ⟨Y, hY⟩ := exists_heightVersion (h := h) hd hv hdl hlt hξ hp hWm hW hWr
  obtain ⟨Y', hY'⟩ := exists_heightVersion (h := h') hd hv hdl hlt hξ hp' hWm hW hWr
  refine ⟨⟨h', hh, hs, hp, hp', hpos, he, W, hWm, hW, ?_, Y, Y', hY, hY'⟩⟩
  filter_upwards [hWr] with ω hω
  exact ((continuous_eval_const (0 : Fin 0 → Plane)).comp (hω.2.2 0)).congr
    fun p => iteratedFDeriv_zero_apply _

namespace TangentPaths

variable (U : TangentPaths P η d v ξ h a)

/-- Both started heights, including their deterministic time-zero values. -/
@[expose] public noncomputable def H := startedHeight U.Y

/-- The shifted height process, with deterministic initial value `hShift`. -/
@[expose] public noncomputable def HShift := startedHeight U.YShift

public theorem H_measurable : Measurable U.H := startedHeight_measurable _

public theorem HShift_measurable : Measurable U.HShift := startedHeight_measurable _

public theorem H_smooth (p : ℝ × Ω) : ContDiff ℝ (⊤ : ℕ∞) (U.H p) :=
  startedHeight_smooth U.smooth _ _

public theorem HShift_smooth (p : ℝ × Ω) : ContDiff ℝ (⊤ : ℕ∞) (U.HShift p) :=
  startedHeight_smooth U.smoothShift _ _

public theorem H_periodic (p : ℝ × Ω) : IsPeriodic l (U.H p) :=
  startedHeight_periodic U.periodic _ _

public theorem HShift_periodic (p : ℝ × Ω) : IsPeriodic l (U.HShift p) :=
  startedHeight_periodic U.periodicShift _ _

public theorem H_ae (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, U.H (t, ω) = flow η d v ξ 0 t h ω := by
  rcases ht.eq_or_lt with rfl | ht
  · exact ae_of_all _ fun ω => by
      simp only [H, startedHeight, lt_irrefl, ite_false, FlowProof.flow_diagonal]
  · simpa only [H, startedHeight, ht, ite_true] using U.Y.ae_eq t ht

public theorem HShift_ae (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, U.HShift (t, ω) = flow η d v ξ 0 t U.hShift ω := by
  rcases ht.eq_or_lt with rfl | ht
  · exact ae_of_all _ fun ω => by
      simp only [HShift, startedHeight, lt_irrefl, ite_false, FlowProof.flow_diagonal]
  · simpa only [HShift, startedHeight, ht, ite_true] using U.YShift.ae_eq t ht

/-- The spatial derivatives of both heights through order two, used to evaluate the height and
tangent drifts. -/
@[expose] public noncomputable def jets (p : ℝ × Ω) : PairJets l :=
  (jetsOn l (U.H p), jetsOn l (U.HShift p))

public theorem jets_measurable : Measurable U.jets :=
  ((measurable_jetsOn l).comp U.H_measurable).prodMk
    ((measurable_jetsOn l).comp U.HShift_measurable)

public theorem jets_continuousOn (ω : Ω) : ContinuousOn (fun t => U.jets (t, ω)) (Ioi 0) := by
  apply ContinuousOn.prodMk
  · apply continuousOn_jetsOn (fun t _ => U.H_smooth (t, ω))
    intro j _
    apply (U.Y.jets_continuous ω j).congr
    intro p hp
    simp only [H, startedHeight, show 0 < p.1 from hp.1, ite_true]
  · apply continuousOn_jetsOn (fun t _ => U.HShift_smooth (t, ω))
    intro j _
    apply (U.YShift.jets_continuous ω j).congr
    intro p hp
    simp only [HShift, startedHeight, show 0 < p.1 from hp.1, ite_true]

/-- At each time the ratio is the tangent direction plus its constant shift. -/
public theorem ae_ratio_tangent [IsProbabilityMeasure P] (hTang : FlowTangent.Stmt)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤)
    (hξ : IsRegularWhiteNoise l ξ P) (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, ∀ x, heightRatio U.H U.HShift t ω x =
        (flowTangent η d v ξ 0 t h ω a).1 x + (‖a‖ + 1) ∧
      heightRatio U.H U.HShift t ω x ≤ 2 * ‖a‖ + 1 := by
  have htang := (hTang η d v l hd hv hdl hlt Ω P ξ hξ 0 t ht).1
  filter_upwards [U.H_ae t ht, U.HShift_ae t ht, htang] with ω hH hH' hj x
  have hjh := hj h U.periodic
  have he := (hjh.2.2.2 a (‖a‖ + 1) U.hShift U.positive U.shift_eq x).symm
  have hw : heightRatio U.H U.HShift t ω x =
      (flowTangent η d v ξ 0 t h ω a).1 x + (‖a‖ + 1) := by
    unfold heightRatio
    rw [hH, hH']
    exact he
  refine ⟨hw, ?_⟩
  have hb := (ContinuousLinearMap.le_opNorm (flowTangent η d v ξ 0 t h ω) a).trans
    (mul_le_of_le_one_left (norm_nonneg a) hjh.2.1)
  have hc := (abs_le.mp (PeriodicHeight.abs_apply_le_norm
    (flowTangent η d v ξ 0 t h ω a) x)).2.trans hb
  rw [hw]
  linarith only [hc]

end TangentPaths

end KPZ.HelfferSjostrand.Equation
