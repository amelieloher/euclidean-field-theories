module

public import KPZ.Proofs.Foundations.Flow.Existence.Version
import KPZ.Proofs.Foundations.Flow.Existence.InitialContinuity
import KPZ.Proofs.Foundations.Flow.Existence.InitialTrace
import KPZ.Proofs.Closed.FoundationsFlowBasic
import KPZ.Proofs.Closed.FoundationsFlowSmoothing
import KPZ.Proofs.Closed.FoundationsFlowWeak
import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.TangentPath

/-!
# Versions of the height and tangent processes in (2.4)

The two solutions of (2.2) use the same continuous noise `W`. Their spatial derivatives are
jointly continuous in space and time at positive times.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Laplacian Topology

namespace KPZ.HelfferSjostrand.Equation

open Foundations Foundations.FlowExistence

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {W : ℝ → Ω → Height} {h : Height}

/-- Extend the positive-time height process to its deterministic initial value. -/
@[expose] public noncomputable def startedHeight
    (Y : PositiveSolution P l 0 (pairPotential η d v 0) W
      (fun q ω => flow η d v ξ 0 q h ω)) (p : ℝ × Ω) : Height :=
  if 0 < p.1 then Y.height p else h

public theorem startedHeight_measurable
    (Y : PositiveSolution P l 0 (pairPotential η d v 0) W
      (fun q ω => flow η d v ξ 0 q h ω)) :
    Measurable (startedHeight Y) :=
  Y.measurable_height.ite (measurableSet_lt measurable_const measurable_fst) measurable_const

public theorem startedHeight_smooth (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (Y : PositiveSolution P l 0 (pairPotential η d v 0) W
      (fun q ω => flow η d v ξ 0 q h ω)) (p : ℝ × Ω) :
    ContDiff ℝ (⊤ : ℕ∞) (startedHeight Y p) := by
  unfold startedHeight
  split
  · exact Y.smooth _
  · exact hh

public theorem startedHeight_periodic (hh : IsPeriodic l h)
    (Y : PositiveSolution P l 0 (pairPotential η d v 0) W
      (fun q ω => flow η d v ξ 0 q h ω)) (p : ℝ × Ω) :
    IsPeriodic l (startedHeight Y p) := by
  unfold startedHeight
  split
  · exact Y.periodic _
  · exact hh

public theorem exists_heightVersion [IsProbabilityMeasure P]
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hh : IsPeriodic l h)
    (hWm : ∀ t, Measurable (W t))
    (hW : ∀ r t, r ≤ t → ∀ᵐ ω ∂P, ∀ x, W t ω x - W r ω x = noiseField η d v ξ r t x ω)
    (hWr : ∀ᵐ ω ∂P, (∀ t, IsPeriodic l (W t ω)) ∧ (∀ t, ContDiff ℝ (⊤ : ℕ∞) (W t ω)) ∧
      ∀ j, Continuous (fun p : ℝ × Plane => iteratedFDeriv ℝ j (W p.1 ω) p.2)) :
    ∃ Y : PositiveSolution P l 0 (pairPotential η d v 0) W
      (fun q ω => flow η d v ξ 0 q h ω),
      ∀ᵐ ω ∂P, Tendsto (fun q => Y.height (q, ω)) (𝓝[>] 0) (𝓝 h) := by
  have hind : Indep (MeasurableSpace.comap (fun _ : Ω => h) inferInstance)
      (noiseSigma ξ (Ici 0 ×ˢ univ)) P := by
    rw [MeasurableSpace.comap_const]
    exact indep_bot_left _
  obtain ⟨Y⟩ := exists_positiveSolution flowWeak flowSmoothing flowBasic hd hv hdl hlt
    hξ measurable_const (ae_of_all _ fun _ => hh) hind W hWm hW hWr
  refine ⟨Y, ?_⟩
  let q (n : ℕ) := (1 / 4 : ℝ) ^ n
  have hq (n : ℕ) : 0 < q n := by unfold q; positivity
  have hqt : Tendsto q atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have htrace := ae_uniform_initial_trace (η := η) flowBasic hd hv hdl hlt hξ
    0 (fun _ => h) (ae_of_all _ fun _ => hh)
  have hYeq := ae_all_iff.2 fun n => Y.ae_eq (q n) (hq n)
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  filter_upwards [htrace, hYeq, hWr, Y.equation] with ω ht he hw hye
  exact tendsto_initial_of_uniform_trace hl hlt hh (fun t _ => Y.periodic (t, ω))
    (fun t _ => Y.smooth (t, ω)) (Y.jets_continuous ω) hw.1 hw.2.1 hw.2.2 hye
    hq hqt (fun ε hε => (ht ε hε).mono fun n hn x => by
      rw [he n]
      simpa only [zero_add] using hn x)

private theorem kpzDrift_joint_continuous {s c : ℝ} {Y : ℝ → Height}
    (hJ : ∀ j, ContinuousOn (fun p : ℝ × Plane => iteratedFDeriv ℝ j (Y p.1) p.2)
      (Ioi s ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × Plane => kpzDrift c (Y p.1) p.2) (Ioi s ×ˢ univ) := by
  have hLap : ContinuousOn (fun p : ℝ × Plane => (Δ (Y p.1 : Plane → ℝ)) p.2)
      (Ioi s ×ˢ univ) := by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact continuousOn_finsetSum _ fun i _ =>
      (continuous_eval_const _).comp_continuousOn (hJ 2)
  have hGrad : ContinuousOn (fun p : ℝ × Plane => ‖fderiv ℝ (Y p.1) p.2‖)
      (Ioi s ×ˢ univ) := by
    simpa only [norm_iteratedFDeriv_one] using (hJ 1).norm
  exact ((hLap.add (hGrad.pow 2)).sub (continuousOn_const (c := c))).div_const 2

/-- The spatial drift process associated with an arbitrary height process. -/
@[expose] public noncomputable def heightDrift (c : ℝ) (H : ℝ × Ω → Height)
    (q : ℝ) (ω : Ω) (x : Plane) : ℝ :=
  kpzDrift c (H (q, ω)) x

/-- The exponential of the difference of the two heights. -/
@[expose] public noncomputable def heightRatio (H H' : ℝ × Ω → Height)
    (q : ℝ) (ω : Ω) (x : Plane) : ℝ :=
  Real.exp (H' (q, ω) x - H (q, ω) x)

private theorem exp_of_two_equations {U V D E N : ℝ → ℝ}
    (hD : ContinuousOn D (Ioi 0)) (hE : ContinuousOn E (Ioi 0))
    (hU : ∀ s t, 0 < s → 0 < t → U t = U s + (∫ q in s..t, D q) + (N t - N s))
    (hV : ∀ s t, 0 < s → 0 < t → V t = V s + (∫ q in s..t, E q) + (N t - N s))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Real.exp (V t - U t) - Real.exp (V s - U s) =
      ∫ q in s..t, Real.exp (V q - U q) * (E q - D q) := by
  refine exp_difference_increment (U := V - U) (K := E - D) (hE.sub hD) ?_ hs ht
  intro r q hr hq
  have hsub : [[r, q]] ⊆ Ioi (0 : ℝ) := fun _ h => (lt_min hr hq).trans_le h.1
  simp only [Pi.sub_apply]
  rw [intervalIntegral.integral_sub (hE.mono hsub).intervalIntegrable
    (hD.mono hsub).intervalIntegrable, hU r q hr hq, hV r q hr hq]
  ring

private theorem drift_continuous_eval (c : ℝ) {Y : ℝ → Height}
    (hJ : ∀ j, ContinuousOn (fun p : ℝ × Plane => iteratedFDeriv ℝ j (Y p.1) p.2)
      (Ioi 0 ×ˢ univ)) (x : Plane) :
    ContinuousOn (fun t => kpzDrift c (Y t) x) (Ioi 0) := by
  let f (t : ℝ) : ℝ × Plane := (t, x)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have hm : MapsTo f (Ioi 0) (Ioi 0 ×ˢ univ) := fun _ hq => ⟨hq, mem_univ _⟩
  change ContinuousOn ((fun p : ℝ × Plane => kpzDrift c (Y p.1) p.2) ∘ f) (Ioi 0)
  exact (kpzDrift_joint_continuous (c := c) (Y := Y) hJ).comp hf.continuousOn hm

/-- Almost surely, for all `s, t > 0`, the common noise cancels in the difference between the two
height equations. Thus `e^{H'_t - H_t} - e^{H'_s - H_s} = ∫_s^t e^{H'_q - H_q} (K(H'_q) -
K(H_q)) dq`, with `K` the drift of (2.2). -/
public theorem ae_exp_increment {h' : Height}
    (Y : PositiveSolution P l 0 (pairPotential η d v 0) W
      (fun q ω => flow η d v ξ 0 q h ω))
    (Y' : PositiveSolution P l 0 (pairPotential η d v 0) W
      (fun q ω => flow η d v ξ 0 q h' ω)) :
    ∀ᵐ ω ∂P, ∀ s t, 0 < s → 0 < t → ∀ x,
      heightRatio Y.height Y'.height t ω x - heightRatio Y.height Y'.height s ω x =
        ∫ q in s..t, heightRatio Y.height Y'.height q ω x *
          (heightDrift (pairPotential η d v 0) Y'.height q ω x -
            heightDrift (pairPotential η d v 0) Y.height q ω x) := by
  refine (Y.equation.and Y'.equation).mono fun ω he s t hs ht x => ?_
  let c := pairPotential η d v 0
  exact exp_of_two_equations
    (U := fun t => Y.height (t, ω) x) (V := fun t => Y'.height (t, ω) x)
    (N := fun t => W t ω x) (D := fun t => heightDrift c Y.height t ω x)
    (E := fun t => heightDrift c Y'.height t ω x)
    (drift_continuous_eval c (Y := fun t => Y.height (t, ω)) (Y.jets_continuous ω) x)
    (drift_continuous_eval c (Y := fun t => Y'.height (t, ω)) (Y'.jets_continuous ω) x)
    (fun r q hr hq => he.1 r q hr hq x) (fun r q hr hq => he.2 r q hr hq x) hs ht

end KPZ.HelfferSjostrand.Equation
