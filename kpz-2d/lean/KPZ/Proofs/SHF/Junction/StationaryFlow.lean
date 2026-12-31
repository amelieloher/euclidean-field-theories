module

public import KPZ.Statements.Foundations.Kernel
public import KPZ.Defs.StationaryLaw
import KPZ.Proofs.Foundations.Flow.Basic.Reconstruction
import KPZ.Proofs.Foundations.Flow.Basic.Versions
import KPZ.Proofs.Foundations.Flow.Basic.Kernels

/-!
# Corollary 3.3(ii) of the SHF paper: the flow as a kernel integral

`paper-shf/sections/03-junction.tex:172–175` uses (e.FK): for `s < t`, almost surely, for every
periodic height `h` and almost every `y`, `e^{H_t(y)} = ∫ K^{[s,t]}_{s,t}(x, y) e^{h(x)} dx` with
`H_t = flow s t h` (`stat_ae_flow_exp`, a copy of the private `ae_planar_flow_exp` of
`KPZ/Proofs/Foundations/Flow/Mass/Representation.lean`, from `Foundations.FlowBasic`). Also: a
stationary solution is periodic at all times after any given time, almost surely
(`stat_ae_periodic`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.SHF

open Foundations Foundations.FlowProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {ξ : NoiseSpace l → Ω → ℝ} {s t : ℝ}

/-- **The flow as a kernel integral** (copy of `ae_planar_flow_exp`): almost surely, for every
periodic `h`, for almost every `y`, `e^{flow s t h (y)} = ∫ K^{[s,t]}_{s,t}(x, y) e^{h(x)} dx`. -/
public theorem stat_ae_flow_exp (h : FlowBasic.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (hst : s < t) :
    ∀ᵐ ω ∂P, ∀ h : Height, IsPeriodic l h →
      ∀ᵐ z ∂(volume : Measure Plane), ENNReal.ofReal (Real.exp (flow η d v ξ s t h ω z)) =
        ∫⁻ x, transitionKernel η d v ξ (Icc s t) s t x z ω *
          ENNReal.ofReal (Real.exp (h x)) := by
  have hl := (ENNReal.ofReal_pos.2 hd).trans_le hdl
  obtain ⟨K, hKm, hpt, hreg⟩ :=
    (h η d v l hd hv hdl hlt Ω P ξ hξ s t hst.le).2.2.2.2.2 hst
  have hplan := measurable_planar (η := η) hd hv hl hξ.measurable_uncurry s t
  have hsec :=
    ae_section (μ := volume.prod (volume.restrict (cell l)))
      (F := fun p => torusKernel η d v ξ s t (p.1.2, p.1.1) p.2)
      (G := fun p => ENNReal.ofReal (K p.2 (p.1.2, p.1.1)))
      ((measurable_torus hplan).comp
        (f := fun p : (Plane × Plane) × Ω => ((p.1.2, p.1.1), p.2))
        ((measurable_swap.comp measurable_fst).prodMk measurable_snd))
      (hKm.comp (f := fun p : (Plane × Plane) × Ω => (p.2, (p.1.2, p.1.1)))
        (measurable_snd.prodMk (measurable_swap.comp measurable_fst))).ennreal_ofReal
      (fun q => hpt (q.2, q.1))
  refine (hsec.and hreg).mono ?_
  rintro ω ⟨hω, hK⟩ g hg
  have hsliceEq := Measure.ae_ae_of_ae_prod
    (p := fun q => torusKernel η d v ξ s t (q.2, q.1) ω =
      ENNReal.ofReal (K ω (q.2, q.1))) hω
  refine hsliceEq.mono ?_
  intro z hz
  rw [hK.2.2 g hg z]
  change ENNReal.ofReal (kernelMass l (K ω) g z) = _
  rw [mass_lintegral hl hlt hK.1 hK.2.1]
  have hplanω : Measurable (fun p : Plane × Plane =>
      transitionKernel η d v ξ (Icc s t) s t p.1 p.2 ω) :=
    Measurable.of_uncurry_right
      (f := fun p : Plane × Plane => fun w => transitionKernel η d v ξ (Icc s t) s t p.1 p.2 w)
      hplan
  have hslice : Measurable (fun x => transitionKernel η d v ξ (Icc s t) s t x z ω) :=
    Measurable.of_uncurry_right
      (f := fun x z => transitionKernel η d v ξ (Icc s t) s t x z ω) hplanω
  have hper (x : Plane) (a : lattice l) :
      ENNReal.ofReal (Real.exp (g (x + (a : Plane)))) = ENNReal.ofReal (Real.exp (g x)) := by
    rw [hg a a.2 x]
  have hperiod := lintegral_periodic hl hslice g.continuous.measurable.exp.ennreal_ofReal hper
  refine Eq.trans ?_ hperiod.symm
  exact lintegral_congr_ae (hz.mono fun x hx =>
    congrArg (fun u : ℝ≥0∞ => u * ENNReal.ofReal (Real.exp (g x))) hx.symm)

omit [IsProbabilityMeasure P] in
/-- A stationary solution is almost surely periodic at all times after `u`. -/
public theorem stat_ae_periodic {H : ℝ → Ω → Height} (hH : IsStationarySolution η d v ξ P H)
    (u : ℝ) : ∀ᵐ ω ∂P, ∀ r, u ≤ r → IsPeriodic l (H r ω) := by
  have hn : -((⌈-u⌉₊ : ℕ) : ℝ) ≤ u := by linarith [Nat.le_ceil (-u)]
  filter_upwards [(hH.solves ⌈-u⌉₊).periodic] with ω hω r hr
  exact hω r (hn.trans hr)

end KPZ.SHF
