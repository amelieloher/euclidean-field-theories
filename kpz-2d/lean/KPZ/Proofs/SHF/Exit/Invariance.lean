module

public import KPZ.Proofs.SHF.Exit.Local
import KPZ.Proofs.Foundations.Weight
import KPZ.Proofs.Foundations.Weight.Mass
import KPZ.Proofs.Foundations.Maps
import KPZ.Proofs.Foundations.JointLaws

/-!
# Proposition 7.2 of the SHF paper: the exit probability does not depend on the point

"By the invariance under translations" (`paper-shf/sections/07-polymer.tex:110`). The probability
that the path of `K_{0,T}(x,x)` leaves the disk `B̄(x, q)` during `[1, T-1]` is the same for every
`x` (`exitProb_eq`): `Foundations.MassTransform` (spatial translation by `x`, at every sample point)
carries the sampled law from `(0,0)` for `ξ` to the sampled law from `(x,x)` for the translated
noise, which is a white noise (`MapNoise`, `SpaceTimeMaps`); and `Foundations.SampledNoiseLaw`
compares the translated noise with `ξ`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace KPZ.SHF.ExitProof

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ} {η : Mollifier} {d v T : ℝ}

/-- The configuration map `(ω, X) ↦ (ξ(·)(ω), X)` is measurable. -/
private theorem measurable_config {ζ : NoiseSpace ⊤ → Ω → ℝ} (hζ : Measurable (Function.uncurry ζ)) :
    Measurable fun p : Ω × Path => ((fun h => ζ h p.1), p.2) := by
  refine (Measurable.of_eval fun h => ?_).prodMk measurable_snd
  exact (hζ.comp (measurable_const.prodMk measurable_id)).comp measurable_fst

/-- The sampled path of a white noise, from deterministic ends, has the same law of an event of
the path for any two white noises. -/
private theorem sampledLaw_snd_congr (hd : 0 < d) (hv : 0 ≤ v) {ζ ζ' : NoiseSpace ⊤ → Ω → ℝ}
    (hζ : IsWhiteNoise ⊤ ζ P) (hζ' : IsWhiteNoise ⊤ ζ' P) {s t : ℝ} (hst : s < t)
    (z : Plane × Plane) {E : Set Path} (hE : MeasurableSet E) :
    sampledLaw η d v P ζ (Icc (s + 1) (t - 1)) s t (Kernel.const Ω (Measure.dirac z))
        (Prod.snd ⁻¹' E) =
      sampledLaw η d v P ζ' (Icc (s + 1) (t - 1)) s t (Kernel.const Ω (Measure.dirac z))
        (Prod.snd ⁻¹' E) := by
  have hlaw := Foundations.sampledNoiseLaw η d v ⊤ hd hv ENNReal.zero_lt_top Ω P ζ hζ Ω P ζ' hζ'
    (Icc (s + 1) (t - 1)) measurableSet_Icc s t hst (Measure.dirac z) inferInstance 1 measurable_const
  have h1 := congrArg (fun μ : Measure ((NoiseSpace ⊤ → ℝ) × Path) => μ (Prod.snd ⁻¹' E)) hlaw
  rw [Measure.map_apply (measurable_config hζ.measurable_uncurry) (measurable_snd hE),
    Measure.map_apply (measurable_config hζ'.measurable_uncurry) (measurable_snd hE)] at h1
  rw [sampledLaw_eq_pathSampledLaw, sampledLaw_eq_pathSampledLaw]
  exact h1

/-- **Translation invariance of the exit probability.** -/
public theorem exitProb_eq (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P) (hT : 2 ≤ T)
    (x : Plane) (q : ℝ) : exitProb η d v P ξ T x q = exitProb η d v P ξ T 0 q := by
  have hl : (0 : ℝ≥0∞) < ⊤ := ENNReal.zero_lt_top
  have hT0 : (0 : ℝ) < T := by linarith
  let g : C(ℝ, Plane) := ⟨fun r => x + r • (0 : Plane), by fun_prop⟩
  let ξ' := mapNoise (l' := ⊤) (spaceTimeShift ⊤ 0 g) 1 ξ
  have hξ' : IsWhiteNoise ⊤ ξ' P := by
    have h := (spaceTimeMaps ⊤ hl).1 0 g g.continuous.measurable
    exact (mapNoise_isWhiteNoise ⊤ ⊤ (spaceTimeShift ⊤ 0 g) 1 h.1 one_ne_zero
      (by simpa using h.2) Ω P ξ hξ).1
  set E := (DisjointPaths.diskPaths 0 T x q)ᶜ with hEdef
  have hE : MeasurableSet E := (measurableSet_diskPaths _ _ _ _).compl
  let Tm : Path → Path := fun X => Path.clamp 0 T (X.shift 0 g)
  have hTm : Measurable Tm := WeightAux.measurable_shiftPath 0 g _ _
  have hm := ((massTransform η d v ⊤ hd hv hl Ω P ξ hξ.measurable_uncurry
    (Icc 1 (T - 1)) measurableSet_Icc (Metric.isBounded_Icc _ _) 0 T hT0
    (Kernel.const Ω (Measure.dirac (0, 0))) inferInstance 1 measurable_const).1 0 x 0).2
  have hf : Measurable fun p : Plane × Plane => (p.1 + g 0, p.2 + g T) := by fun_prop
  have hg0 : ∀ r, g r = x := fun r => by simp [g]
  have hI : (fun ρ : ℝ => ρ - 0) ⁻¹' Icc (1 : ℝ) (T - 1) = Icc 1 (T - 1) := by
    ext r
    simp
  rw [Kernel.map_const _ hf, Measure.map_dirac' hf, hI, hg0, hg0] at hm
  simp only [zero_add, add_zero, Pi.one_comp] at hm
  -- the event pulled back by the translation is the exit event from the origin
  have hpre : Tm ⁻¹' E = (DisjointPaths.diskPaths 0 T 0 q)ᶜ := by
    ext X
    simp only [hEdef, mem_preimage, mem_compl_iff, DisjointPaths.diskPaths, mem_ofPred_eq,
      Metric.mem_closedBall, dist_eq_norm, sub_zero]
    refine not_congr (forall₂_congr fun r hr => ?_)
    have hr0 : max 0 (min T r) = r := by
      rw [min_eq_right hr.2.2, max_eq_right hr.2.1]
    change ‖(Path.clamp 0 T (X.shift 0 g)) r - x‖ ≤ q ↔ _
    simp only [Path.clamp, Path.shift, ContinuousMap.coe_mk, hr0, sub_zero, hg0, add_sub_cancel_right]
  have hstep : sampledLaw η d v P ξ' (Icc 1 (T - 1)) 0 T (Kernel.const Ω (Measure.dirac (x, x)))
      (Prod.snd ⁻¹' E) = exitProb η d v P ξ T 0 q := by
    rw [sampledLaw_eq_pathSampledLaw, hm, Measure.map_apply (measurable_id.prodMap hTm)
      (measurable_snd hE), exitProb, sampledLaw_eq_pathSampledLaw, ← hpre]
    rfl
  have hcongr := sampledLaw_snd_congr (η := η) hd hv hξ hξ' hT0 (x, x) hE
  simp only [zero_add] at hcongr
  rw [exitProb, ← hstep]
  exact hcongr

end KPZ.SHF.ExitProof
