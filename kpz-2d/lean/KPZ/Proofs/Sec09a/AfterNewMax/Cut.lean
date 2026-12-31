module

import KPZ.Proofs.Common.TwoEndedHeight
public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Sec08.Cuts
import KPZ.Proofs.Sec09a.AfterNewMax.Square
import KPZ.Proofs.Sec08.Cuts
import KPZ.Proofs.Sec08.Cuts.Bridge
import KPZ.Proofs.Sec08.Cuts.Times
import KPZ.Proofs.Foundations.Additivity.Weight
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Maps
import KPZ.Proofs.Foundations.Weight
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Foundations.Measurability.PathMass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Normalization

/-!
# Lemma 9.16: the cut identity with the uniform density on a square

From the proof of Lemma 9.16: "Use the uniform density on the disk in
(8.13). … Markov's inequality at `e^h` gives …", with (8.13) of Lemma 8.7,
`Foundations.CutsJoins.partIdentity`, `k = 1`, cuts `0, s, t`.

`sampled_cut_bound`: under the sampled law `P_*` of `𝔉_t` (`heightSampledLaw`), the event that the
path is in the square at time `s` and `𝔉°_{0,t}(0,0) - 𝔉°_{0,s}(0,Y_s) - 𝔉°_{s,t}(Y_s,0) >
log a² + u` has probability at most `e^{-u}`. The free densities cancel: `q₀(y) =
p_s(y)p_{t-s}(-y)/p_t(0)` is exactly the difference of the free heights.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.AfterNewMax

/-- The cut times `0, s, t`. -/
def cutTimes3 (s t : ℝ) : Fin 3 → ℝ := ![0, s, t]

theorem cutTimes3_spacing {s t : ℝ} (hs : 2 ≤ s) (hst : s + 2 ≤ t) :
    ∀ j : Fin 2, cutTimes3 s t j.castSucc + 2 ≤ cutTimes3 s t j.succ := by
  intro j
  fin_cases j
  · simpa [cutTimes3] using hs
  · simpa [cutTimes3] using hst

theorem cutTimes3_zero (s t : ℝ) : cutTimes3 s t 0 = 0 := by simp [cutTimes3]

theorem cutTimes3_one (s t : ℝ) : cutTimes3 s t 1 = s := by simp [cutTimes3]

theorem cutTimes3_two (s t : ℝ) : cutTimes3 s t 2 = t := by simp [cutTimes3]

theorem cutTimes3_last (s t : ℝ) : cutTimes3 s t (Fin.last (1 + 1)) = t := by simp [cutTimes3]

theorem sampled_cut_bound {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 < v) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {s t : ℝ} (hs : 2 ≤ s) (hst : s + 2 ≤ t) {a : ℝ}
    (ha : 0 < a) (u : ℝ) :
    IsProbabilityMeasure (heightSampledLaw η d v P ξ t) ∧
    (heightSampledLaw η d v P ξ t).map Prod.fst = P ∧
    (∀ᵐ p ∂(heightSampledLaw η d v P ξ t), p.2 0 = 0 ∧ p.2 t = 0) ∧
    heightSampledLaw η d v P ξ t
      {p | p.2 s ∈ closedSquare (0 : Plane) a ∧ Real.log (a ^ 2) + u <
        freeHeight η d v ξ 0 t 0 0 p.1 -
          (freeHeight η d v ξ 0 s 0 (p.2 s) p.1 + freeHeight η d v ξ s t (p.2 s) 0 p.1)} ≤
      ENNReal.ofReal (Real.exp (-u)) := by
  set Q := heightSampledLaw η d v P ξ t with hQdef
  let r := cutTimes3 s t
  have hr := cutTimes3_spacing hs hst
  have hr' := CutsProof.strictMono_times r hr
  let I := Set.Icc (1 : ℝ) (t - 1)
  let ν := Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))
  have hst0 : 0 + 2 ≤ t := by linarith
  have htime : 0 < t := by linarith
  have hI : MeasurableSet I := measurableSet_Icc
  have hMass := (Foundations.twoEndedConvex η d v ⊤ hd hv.le le_top Ω P ξ hξ.toIsWhiteNoise
    0 t hst0).1
  have hnorm : ∀ᵐ ω ∂P, pathMass η d v ξ I 0 t ν 1 ω ≠ 0 ∧
      pathMass η d v ξ I 0 t ν 1 ω ≠ ⊤ := by
    filter_upwards [hMass] with ω hω
    have hh := hω 0 0
    rw [twoEndedMass, zero_add, mass_eq_pathMass] at hh
    change pathMass η d v ξ I 0 t ν 1 ω = _ at hh
    rw [hh]
    exact ⟨(ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', ENNReal.ofReal_ne_top⟩
  have hQ : Q = pathSampledLaw η d v P ξ I 0 t ν 1 :=
    sampledLaw_eq_pathSampledLaw _ _ _ _ _ _
  obtain ⟨hprob, hfst, K, hK, hfiber, hKQ⟩ :=
    (pathMassMeasurability η d v ⊤ hd hv.le le_top Ω P ξ hξ 0 t htime I hI
      ν inferInstance 1 measurable_one).2 hnorm
  refine ⟨hQ ▸ hprob, hQ ▸ hfst, ?_⟩
  let : IsMarkovKernel K := hK
  have hkbase (ω : Ω) : (bridgeKernel 0 t ∘ₖ ν) ω = bridge 0 t 0 0 := by
    rw [Kernel.comp_apply, Kernel.const_apply, Measure.dirac_bind (bridgeKernel 0 t).measurable,
      Foundations.Measurability.bridgeKernel_apply]
  have hrQ : Q = P ⊗ₘ K := hQ.trans hKQ
  have hends : ∀ᵐ p ∂Q, p.2 0 = 0 ∧ p.2 t = 0 := by
    rw [hrQ]
    apply Measure.ae_compProd_of_ae_ae
    · exact (measurableSet_eq_fun ((ContinuousMap.measurable_eval 0).comp measurable_snd)
          measurable_const).inter
        (measurableSet_eq_fun ((ContinuousMap.measurable_eval t).comp measurable_snd)
          measurable_const)
    · filter_upwards [hfiber] with ω hω
      rw [hω, hkbase]
      apply Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _)
      filter_upwards [CutsProof.ae_cutPositions r hr' 0 0] with X hX
      exact ⟨(hX 0).symm, (hX (Fin.last 2)).symm⟩
  refine ⟨hends, ?_⟩
  have hqm : Measurable[(cutSigma ξ r).prod inferInstance]
      (Function.uncurry (fun (_ : Ω) => squareDensity a)) := by
    let : MeasurableSpace Ω := cutSigma ξ r
    exact (measurable_squareDensity a).comp measurable_snd
  have hcut := (cutsJoins_partIdentity η d v ⊤ hd hv le_top Ω P ξ hξ 1 le_rfl r hr 0 0).2.1
    (fun _ => squareDensity a) hqm (ae_of_all _ fun _ => lintegral_squareDensity ha) Set.univ
    MeasurableSet.univ
  rw [Set.univ_prod_univ, Measure.restrict_univ, measure_univ] at hcut
  have hcut' : (∫⁻ p : Ω × Path, (squareDensity a fun i => p.2 (r i.castSucc.succ)) /
      ENNReal.ofReal (bridgeCutDensity r 0 0 fun i => p.2 (r i.castSucc.succ)) *
        ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ 0 t 0 0 p.1 -
          (twoEndedHeight η d v ξ 0 s (p.2 0) (p.2 s) p.1 +
            twoEndedHeight η d v ξ s t (p.2 s) (p.2 t) p.1))) ∂Q) = 1 := by
    have hr₀ : r 0 = 0 := rfl
    have hr₂ : r (Fin.last (1 + 1)) = t := rfl
    simp_rw [hr₀, hr₂, zero_add] at hcut
    refine Eq.trans (lintegral_congr fun p => ?_) hcut
    rw [Fin.sum_univ_two]
    rfl
  set g : Ω × Path → ℝ≥0∞ := fun p => (squareDensity a fun i : Fin 1 => p.2 (r i.castSucc.succ)) /
      ENNReal.ofReal (bridgeCutDensity r 0 0 fun i : Fin 1 => p.2 (r i.castSucc.succ)) *
        ENNReal.ofReal (Real.exp (twoEndedHeight η d v ξ 0 t 0 0 p.1 -
          (twoEndedHeight η d v ξ 0 s (p.2 0) (p.2 s) p.1 +
            twoEndedHeight η d v ξ s t (p.2 s) (p.2 t) p.1))) with hg
  have hev (x : ℝ) : Measurable fun p : Ω × Path => p.2 x :=
    (ContinuousMap.measurable_eval x).comp measurable_snd
  have hH (s' t' : ℝ) (h' : s' + 2 ≤ t') (x y : ℝ) : Measurable fun p : Ω × Path =>
      twoEndedHeight η d v ξ s' t' (p.2 x) (p.2 y) p.1 :=
    (KPZ.measurable_twoEndedHeight_endpoints η hξ.toIsWhiteNoise hd hv.le s' t' h').comp
      (((hev x).prodMk (hev y)).prodMk measurable_fst)
  have hgm : Measurable g := by
    have h1 : Measurable fun p : Ω × Path => squareDensity a fun i : Fin 1 => p.2 (r i.castSucc.succ) :=
      (measurable_squareDensity a).comp (measurable_pi_iff.2 fun i => hev _)
    have h2 : Measurable fun p : Ω × Path =>
        bridgeCutDensity r 0 0 fun i : Fin 1 => p.2 (r i.castSucc.succ) :=
      (CutsProof.measurable_bridgeCutDensity r 0 0).comp (measurable_pi_iff.2 fun i => hev _)
    have hF0 : Measurable fun p : Ω × Path => twoEndedHeight η d v ξ 0 t 0 0 p.1 :=
      (KPZ.measurable_twoEndedHeight_endpoints η hξ.toIsWhiteNoise hd hv.le 0 t hst0).comp
        ((measurable_const.prodMk measurable_const).prodMk measurable_fst)
    have h3 : Measurable fun p : Ω × Path => twoEndedHeight η d v ξ 0 t 0 0 p.1 -
        (twoEndedHeight η d v ξ 0 s (p.2 0) (p.2 s) p.1 +
          twoEndedHeight η d v ξ s t (p.2 s) (p.2 t) p.1) :=
      hF0.sub ((hH 0 s (by linarith) 0 s).add (hH s t hst s t))
    exact (h1.div (ENNReal.measurable_ofReal.comp h2)).mul
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp h3))
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := Q) hgm.aemeasurable (ENNReal.ofReal (Real.exp u))
  rw [hcut'] at hmarkov
  have hsub : {p : Ω × Path | p.2 s ∈ closedSquare (0 : Plane) a ∧ Real.log (a ^ 2) + u <
        freeHeight η d v ξ 0 t 0 0 p.1 -
          (freeHeight η d v ξ 0 s 0 (p.2 s) p.1 + freeHeight η d v ξ s t (p.2 s) 0 p.1)} ≤ᵐ[Q]
      {p | ENNReal.ofReal (Real.exp u) ≤ g p} := by
    filter_upwards [hends] with p hp hmem
    obtain ⟨hy, hlt⟩ := hmem
    show ENNReal.ofReal (Real.exp u) ≤ g p
    simp only [hg, hp.1, hp.2]
    have hz : (squareDensity a fun i : Fin 1 => p.2 (r i.castSucc.succ)) =
        ENNReal.ofReal (a ^ 2)⁻¹ := Set.indicator_of_mem (show p.2 s ∈ closedSquare 0 a from hy) _
    have hs0 : (0 : ℝ) < s - 0 := by linarith
    have hts : (0 : ℝ) < t - s := by linarith
    have ht0 : (0 : ℝ) < t - 0 := by linarith
    have hHs := KPZ.Foundations.HeightHeat.kernel_pos hs0 (p.2 s - 0)
    have hHt := KPZ.Foundations.HeightHeat.kernel_pos hts (0 - p.2 s)
    have hH0 := KPZ.Foundations.HeightHeat.kernel_pos ht0 ((0 : Plane) - 0)
    have hb : bridgeCutDensity r 0 0 (fun i : Fin 1 => p.2 (r i.castSucc.succ)) =
        heatKernel (s - 0) (p.2 s - 0) * heatKernel (t - s) (0 - p.2 s) /
          heatKernel (t - 0) ((0 : Plane) - 0) := by
      have hsnoc : ∀ z : Fin 1 → Plane, (Fin.snoc z (0 : Plane) : Fin 2 → Plane) 1 = 0 :=
        fun z => by simp [Fin.snoc]
      unfold bridgeCutDensity
      simp [Fin.prod_univ_two, cutPositions, r, cutTimes3, hsnoc]
    have hq0 : 0 < heatKernel (s - 0) (p.2 s - 0) * heatKernel (t - s) (0 - p.2 s) /
          heatKernel (t - 0) ((0 : Plane) - 0) := by positivity
    rw [hz, hb, ← ENNReal.ofReal_div_of_pos hq0, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold freeHeight at hlt
    set X := twoEndedHeight η d v ξ 0 t 0 0 p.1 -
      (twoEndedHeight η d v ξ 0 s 0 (p.2 s) p.1 + twoEndedHeight η d v ξ s t (p.2 s) 0 p.1)
      with hX
    have ha2 : 0 < a ^ 2 := by positivity
    have hlog : u ≤ Real.log ((a ^ 2)⁻¹ / (heatKernel (s - 0) (p.2 s - 0) *
        heatKernel (t - s) (0 - p.2 s) / heatKernel (t - 0) ((0 : Plane) - 0)) * Real.exp X) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_div (by positivity)
        (by positivity), Real.log_inv, Real.log_exp, Real.log_div (by positivity) hH0.ne',
        Real.log_mul hHs.ne' hHt.ne']
      linarith
    exact (Real.le_log_iff_exp_le (by positivity)).1 hlog
  have hmeas : Q {p | ENNReal.ofReal (Real.exp u) ≤ g p} * ENNReal.ofReal (Real.exp u) ≤ 1 := by
    rw [mul_comm]; exact hmarkov
  calc _ ≤ Q {p | ENNReal.ofReal (Real.exp u) ≤ g p} := measure_mono_ae hsub
    _ ≤ ENNReal.ofReal (Real.exp (-u)) := by
      rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
      exact ENNReal.le_inv_iff_mul_le.2 hmeas

end KPZ.AfterNewMax
