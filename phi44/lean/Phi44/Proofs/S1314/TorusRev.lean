module

public import Phi44.Statements.S1314.DynLimit
import Phi44.Proofs.S1314.TorusRev.DriverLaw
import Phi44.Proofs.S1314.TorusRev.W13D.PathReversal
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.Invariance
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup2.BrownianL2

/-!
# The torus Langevin dynamics started from the Gibbs measure is stationary and reversible

Paper line 4452: "On the tuned torus of depth `M`, (e.langevin) with the mass `λ_M` is a finite system
with smooth coefficients, and its solution started from the Gibbs measure is stationary and
reversible."

Proof. Every solution `φ` (`IsTorusLangevinSolution`) is, path by path, the gradient diffusion
`dX = −∇H(X) dt + √2 dB` of the torus energy `H` driven by its own driver `B`
(`toLp_eq_gradientDiffusionPath`), and the pair `(φ(0), B)` has the law `μ ⊗ W` (white noise,
initial field independent of the noise; `map_initial_driverPath`). For `μ` the Gibbs measure
`e^{-H}/Z`, the transition kernels of this diffusion preserve `μ` and are reversible for it
(`Infra.semigroupBrownian_invariant`, `Infra.semigroupBrownian_reversible`: the generator is
symmetric on `L²(e^{-H})`), and the Markov property turns this into the reversibility of the path
segments (`W13D.diffLaw_segment_reversal`). The hypotheses `TorusLangevinExists.Stmt` and
`TorusLangevinUniqueLaw.Stmt` are not needed: the argument identifies the law of every solution
directly.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Phi44.Proofs

open TorusRev

private theorem map_eq_of_ae_comp {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} {Z : Ω → β} (hZ : AEMeasurable Z P) {Q : Measure β}
    (hPQ : P.map Z = Q) {H : β → γ} (hH : Measurable H) {f : Ω → γ} (hf : f =ᵐ[P] H ∘ Z) :
    P.map f = Q.map H := by
  rw [Measure.map_congr hf, ← AEMeasurable.map_map_of_aemeasurable hH.aemeasurable hZ, hPQ]

public theorem torusLangevinStationaryReversible_of (_h1 : TorusLangevinExists.Stmt)
    (_h2 : TorusLangevinUniqueLaw.Stmt) : TorusLangevinStationaryReversible.Stmt := by
  intro L _ mass g hg Ω _ P _ ξ φ hsol
  -- the potential, its Gibbs law and the transition kernels
  set Ψ := torusPot L mass g
  have hΨ := contDiff_torusPot (L := L) mass g
  have hess := torusPot_hess (L := L) mass g hg.le
  have hZ := integrable_exp_neg_torusPot (L := L) mass g hg
  set ν := Infra.HelfferSjostrand.gibbs Ψ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hZ
  have hν : ν = (torusGibbs L mass g).map (WithLp.toLp 2) := gibbs_torusPot mass g
  have hinv := Infra.semigroupBrownian_invariant Ψ hΨ (-mass) hess hZ
  have hrev := Infra.semigroupBrownian_reversible Ψ hΨ (-mass) hess hZ
  set W := Wiener.wienerMeasure (TorusSite L)
  set Q := ν.prod W
  set D := W13D.diffPath Ψ hΨ (-mass) hess
  have hD : Measurable D := W13D.measurable_diffPath Ψ hΨ (-mass) hess
  -- the initial field and the driver
  set Z : Ω → TorusE L × Wiener.WienerPath (TorusSite L) :=
    fun ω => (WithLp.toLp 2 (φ 0 ω), driverPath mass g φ ω)
  have hZm : AEMeasurable Z P :=
    ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hsol.initial_law.aemeasurable).prodMk
      (aemeasurable_driverPath hsol)
  have hPZ : P.map Z = Q := by
    rw [map_initial_driverPath hsol, ← hν]
  -- the pathwise identification
  have hpath : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → φ t ω = WithLp.ofLp (D (Z ω) t.toNNReal) := by
    filter_upwards [hsol.continuous] with ω hω t ht
    have h := toLp_eq_gradientDiffusionPath (m := mass) hg.le hω t.toNNReal
    rw [Real.coe_toNNReal _ ht] at h
    rw [show D (Z ω) t.toNNReal = WithLp.toLp 2 (φ t ω) from h.symm]
  have hEv : ∀ s : ℝ≥0, Measurable fun γ : C(ℝ≥0, TorusE L) => WithLp.ofLp (γ s) :=
    fun s => (PiLp.continuous_ofLp 2 _).measurable.comp (continuous_eval_const s).measurable
  refine ⟨fun t ht => ?_, fun T hT n t ht => ?_⟩
  · -- stationarity of the one-time marginals
    have hH : Measurable fun z => WithLp.ofLp (D z t.toNNReal) := (hEv t.toNNReal).comp hD
    have hf : φ t =ᵐ[P] (fun z => WithLp.ofLp (D z t.toNNReal)) ∘ Z := by
      filter_upwards [hpath] with ω hω using hω t ht
    have hst : Q.map (W13D.diffState Ψ hΨ (-mass) hess t.toNNReal) = ν := by
      refine Measure.ext fun A hA => ?_
      rw [Measure.map_apply (W13D.measurable_diffState Ψ hΨ (-mass) hess _) hA,
        ← lintegral_indicator_one (W13D.measurable_diffState Ψ hΨ (-mass) hess _ hA),
        ← lintegral_indicator_one hA]
      have := W13D.lintegral_diffState Ψ hΨ (-mass) hess ν t.toNNReal (hinv t.toNNReal)
        (g := A.indicator 1) (measurable_one.indicator hA)
      refine (lintegral_congr fun ω => ?_).trans this
      by_cases hω : W13D.diffState Ψ hΨ (-mass) hess t.toNNReal ω ∈ A
      · rw [Set.indicator_of_mem (show ω ∈ _ ⁻¹' A from hω), Set.indicator_of_mem hω]
        rfl
      · rw [Set.indicator_of_notMem (show ω ∉ _ ⁻¹' A from hω), Set.indicator_of_notMem hω]
    refine ⟨(hH.comp_aemeasurable hZm).congr hf.symm, ?_⟩
    rw [map_eq_of_ae_comp hZm hPZ hH hf]
    have e : (fun z => WithLp.ofLp (D z t.toNNReal)) =
        WithLp.ofLp ∘ W13D.diffState Ψ hΨ (-mass) hess t.toNNReal := rfl
    rw [e, ← Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
      (W13D.measurable_diffState Ψ hΨ (-mass) hess _), hst, hν,
      Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
    exact Measure.map_id
  · -- reversibility of the finite-dimensional laws on `[0, T]`
    set d := T.toNNReal
    have hseg := W13D.diffLaw_segment_reversal Ψ hΨ (-mass) hess ν (fun s => hinv s)
      (fun s => hrev s) 0 d
    let Ev : C(ℝ≥0, TorusE L) → (Fin n → TorusField L) :=
      fun γ i => WithLp.ofLp (γ (t i).toNNReal)
    have hEvm : Measurable Ev := measurable_pi_iff.2 fun i => hEv _
    have mF : Measurable (W13D.segFwd (F := TorusE L) 0 d) :=
      (ContinuousMap.continuous_precomp
        (⟨fun u => 0 + min u d, by fun_prop⟩ : C(ℝ≥0, ℝ≥0))).measurable
    have mB : Measurable (W13D.segBwd (F := TorusE L) 0 d) :=
      (ContinuousMap.continuous_precomp
        (⟨fun u => 0 + d - min u d, by fun_prop⟩ : C(ℝ≥0, ℝ≥0))).measurable
    have hle : ∀ i, (t i).toNNReal ≤ d := fun i => Real.toNNReal_le_toNNReal (ht i).2
    have hfwd : (fun ω i => φ (t i) ω) =ᵐ[P] (Ev ∘ W13D.segFwd 0 d ∘ D) ∘ Z := by
      filter_upwards [hpath] with ω hω
      funext i
      simp only [Function.comp_apply, Ev, W13D.segFwd, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, zero_add, min_eq_left (hle i)]
      exact hω _ (ht i).1
    have hbwd : (fun ω i => φ (T - t i) ω) =ᵐ[P] (Ev ∘ W13D.segBwd 0 d ∘ D) ∘ Z := by
      filter_upwards [hpath] with ω hω
      funext i
      simp only [Function.comp_apply, Ev, W13D.segBwd, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, zero_add, min_eq_left (hle i)]
      have hsub : (T - t i).toNNReal = d - (t i).toNNReal := by
        apply NNReal.eq
        rw [NNReal.coe_sub (hle i), Real.coe_toNNReal _ (sub_nonneg.2 (ht i).2),
          Real.coe_toNNReal _ hT, Real.coe_toNNReal _ (ht i).1]
      rw [← hsub]
      exact hω _ (sub_nonneg.2 (ht i).2)
    rw [map_eq_of_ae_comp hZm hPZ (hEvm.comp (mB.comp hD)) hbwd,
      map_eq_of_ae_comp hZm hPZ (hEvm.comp (mF.comp hD)) hfwd,
      ← Measure.map_map hEvm (mB.comp hD), ← Measure.map_map mB hD,
      ← Measure.map_map hEvm (mF.comp hD), ← Measure.map_map mF hD, hseg]

end Phi44.Proofs
