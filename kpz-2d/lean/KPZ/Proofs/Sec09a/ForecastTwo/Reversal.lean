module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Maps
import KPZ.Proofs.Foundations.Weight
import KPZ.Proofs.Foundations.Law.TwoEndedLaw
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.Probability.IdentDistrib

/-!
# Reversal of noise and path in the forecast

The reversal in Step 3 of the proof of Lemma 9.11 acts on the noise and on the
path on the same probability space. Pullbacks in opposite directions
are inverse, so the future σ-field of the original noise is included
in the past σ-field of the reversed noise.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

private abbrev ZeroShift : C(ℝ, Plane) := ⟨fun _ => 0, continuous_const⟩

private theorem pullback_ae_one {S : ℝ × Plane → ℝ × Plane} (hm : Measurable S)
    (hmap : (spaceTimeMeasure ⊤).map S = spaceTimeMeasure ⊤) (f : NoiseSpace ⊤) :
    (noisePullback ⊤ ⊤ S 1 f : ℝ × Plane → ℝ) =ᵐ[spaceTimeMeasure ⊤] fun p => f (S p) := by
  have H₀ : MemLp (fun p => f p) 2 ((spaceTimeMeasure ⊤).map S) := by
    rw [hmap]
    exact Lp.memLp f
  have H := H₀.comp_of_map hm.aemeasurable
  have H' : MemLp (fun p => 1 * f (S p)) 2 (spaceTimeMeasure ⊤) := by
    simp_rw [one_mul]
    exact H
  unfold noisePullback
  rw [dite_eq_left H']
  simpa only [one_mul] using MemLp.coeFn_toLp H'

private theorem pullback_inverse {S T : ℝ × Plane → ℝ × Plane} (hS : Measurable S) (hT : Measurable T)
    (hs : (spaceTimeMeasure ⊤).map S = spaceTimeMeasure ⊤)
    (ht : (spaceTimeMeasure ⊤).map T = spaceTimeMeasure ⊤) (hST : Function.LeftInverse S T)
    (f : NoiseSpace ⊤) :
    noisePullback ⊤ ⊤ T 1 (noisePullback ⊤ ⊤ S 1 f) = f := by
  let g : ℝ × Plane → ℝ := noisePullback ⊤ ⊤ S 1 f
  let f' : ℝ × Plane → ℝ := f
  have H : g =ᵐ[(spaceTimeMeasure ⊤).map T] fun p => f' (S p) := by
    rw [ht]
    exact pullback_ae_one hS hs f
  apply Lp.ext
  filter_upwards [pullback_ae_one hT ht (noisePullback ⊤ ⊤ S 1 f),
    ae_of_ae_map hT.aemeasurable H] with p hp hp'
  change _ = f' p
  rw [hp, show noisePullback ⊤ ⊤ S 1 f (T p) = f' (S (T p)) from hp', hST p]

private theorem pullback_rev_inv (f : NoiseSpace ⊤) :
    noisePullback ⊤ ⊤ spaceTimeReversal 1 (noisePullback ⊤ ⊤ spaceTimeReversal 1 f) = f := by
  have h := (spaceTimeMaps ⊤ (by simp)).2.1
  apply pullback_inverse h.1 h.1 h.2 h.2 _ f
  intro p
  simp only [spaceTimeReversal, neg_neg]

private theorem shift_app (s : ℝ) (p : ℝ × Plane) :
    spaceTimeShift ⊤ s ZeroShift p = (p.1 + s, p.2) := by
  simp [spaceTimeShift, torusRep]

private theorem pullback_shift_inv (N : ℝ) (f : NoiseSpace ⊤) :
    noisePullback ⊤ ⊤ (spaceTimeShift ⊤ N ZeroShift) 1
      (noisePullback ⊤ ⊤ (spaceTimeShift ⊤ (-N) ZeroShift) 1 f) = f := by
  have h := (spaceTimeMaps ⊤ (by simp)).1
  have h1 := h N ZeroShift ZeroShift.continuous.measurable
  have h2 := h (-N) ZeroShift ZeroShift.continuous.measurable
  apply pullback_inverse h2.1 h1.1 h2.2 h1.2 _ f
  intro p
  simp only [shift_app, add_neg_cancel_right]

/-- Reverse a path around `N/2` and stop it at the ends. -/
@[expose] public def forecastTwo_reversePath (N : ℝ) (X : Path) : Path :=
  Path.clamp 0 N (Path.shift N ⟨fun _ => 0, continuous_const⟩ (Path.reverse X))

private theorem measurable_reverse_path (N : ℝ) : Measurable (forecastTwo_reversePath N) :=
  ContinuousMap.measurable_iff_eval.2 fun u => by
    change Measurable fun X : Path => X (-(max 0 (min N u) - N)) + 0
    simpa only [add_zero] using ContinuousMap.measurable_eval (-(max 0 (min N u) - N))

/-- The reversed path is read at the reflected times on the interval. -/
public theorem forecastTwo_reversePath_apply {N k : ℝ} (hk : 0 ≤ k) (hkN : k ≤ N) (X : Path) :
    forecastTwo_reversePath N X k = X (N - k) := by
  change X (-(max 0 (min N k) - N)) + 0 = X (N - k)
  rw [min_eq_right hkN, max_eq_right hk, neg_sub, add_zero]

/-- The reflected noise and sampled bridge, with their joint transport identity. -/
public theorem forecastTwo_reverse_sample {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {η : Mollifier} {d v N : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hN : 0 < N) :
    ∃ ζ : NoiseSpace ⊤ → Ω → ℝ, IsRegularWhiteNoise ⊤ ζ P ∧
      (∀ k : ℝ, noiseSigma ξ (timeSlab k N) ≤ noiseSigma ζ (timeSlab 0 (N - k))) ∧
      Measurable (Prod.map (id : Ω → Ω) (forecastTwo_reversePath N)) ∧
      (heightSampledLaw η d v P ξ N).map (Prod.map id (forecastTwo_reversePath N)) =
        heightSampledLaw η d v P ζ N := by
  let ξ₁ := mapNoise (l := ⊤) (l' := ⊤) spaceTimeReversal 1 ξ
  let ζ := mapNoise (l := ⊤) (l' := ⊤) (spaceTimeShift ⊤ N ZeroShift) 1 ξ₁
  have hR := (spaceTimeMaps ⊤ (by simp)).2.1
  have hT := (spaceTimeMaps ⊤ (by simp)).1 N ZeroShift ZeroShift.continuous.measurable
  have hT' := (spaceTimeMaps ⊤ (by simp)).1 (-N) ZeroShift ZeroShift.continuous.measurable
  have hξ₁ := (mapNoise_isWhiteNoise ⊤ ⊤ spaceTimeReversal 1 hR.1 one_ne_zero
    (by rw [hR.2]; simp) Ω P ξ hξ.toIsWhiteNoise).2.1 hξ
  have hζ := (mapNoise_isWhiteNoise ⊤ ⊤ (spaceTimeShift ⊤ N ZeroShift) 1 hT.1 one_ne_zero
    (by rw [hT.2]; simp) Ω P ξ₁ hξ₁.toIsWhiteNoise).2.1 hξ₁
  refine ⟨ζ, hζ, ?_, measurable_id.prodMap (measurable_reverse_path N), ?_⟩
  · intro k
    let ζ₁ := mapNoise (l := ⊤) (l' := ⊤) (spaceTimeShift ⊤ (-N) ZeroShift) 1 ζ
    have e₁ : ζ₁ = ξ₁ := by
      funext f ω
      change ξ₁ (noisePullback ⊤ ⊤ (spaceTimeShift ⊤ N ZeroShift) 1
        (noisePullback ⊤ ⊤ (spaceTimeShift ⊤ (-N) ZeroShift) 1 f)) ω = ξ₁ f ω
      rw [pullback_shift_inv]
    have e₂ : mapNoise (l := ⊤) (l' := ⊤) spaceTimeReversal 1 ξ₁ = ξ := by
      funext f ω
      change ξ (noisePullback ⊤ ⊤ spaceTimeReversal 1 (noisePullback ⊤ ⊤ spaceTimeReversal 1 f)) ω = ξ f ω
      rw [pullback_rev_inv]
    have hr := (mapNoise_isWhiteNoise ⊤ ⊤ spaceTimeReversal 1 hR.1 one_ne_zero
      (by rw [hR.2]; simp) Ω P ξ₁ hξ₁.toIsWhiteNoise).2.2 (timeSlab k N)
    rw [e₂] at hr
    have hs := (mapNoise_isWhiteNoise ⊤ ⊤ (spaceTimeShift ⊤ (-N) ZeroShift) 1 hT'.1 one_ne_zero
      (by rw [hT'.2]; simp) Ω P ζ hζ.toIsWhiteNoise).2.2 (spaceTimeReversal ⁻¹' timeSlab k N)
    change noiseSigma ζ₁ _ ≤ _ at hs
    rw [e₁] at hs
    have hp : spaceTimeShift ⊤ (-N) ZeroShift ⁻¹' (spaceTimeReversal ⁻¹' timeSlab k N) =
        timeSlab 0 (N - k) := by
      ext p
      simp only [mem_preimage, shift_app, spaceTimeReversal, timeSlab, mem_prod, mem_Icc, mem_univ, and_true]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    rw [hp] at hs
    exact hr.trans hs
  · let ν := Kernel.const Ω (Measure.dirac ((0 : Plane), (0 : Plane)))
    let φ := Prod.map (id : Ω → Ω) Path.reverse
    let g : C(ℝ, Plane) := ⟨fun r => 0 + r • 0, by fun_prop⟩
    let ψ := Prod.map (id : Ω → Ω) (fun X : Path => Path.clamp 0 N (Path.shift N ZeroShift X))
    have hg : g = ZeroShift := by ext r; simp [g, ZeroShift]
    have eν : ν.map Prod.swap = ν := by
      ext ω B hB
      rw [Kernel.map_apply _ measurable_swap, Kernel.const_apply,
        Measure.map_dirac' measurable_swap]
      rfl
    have eI : Neg.neg ⁻¹' Icc (1 : ℝ) (N - 1) = Icc (-N + 1) (-1) := by
      ext r
      simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have H₁ := (massTransform η d v ⊤ hd hv (by simp) Ω P ξ
      hξ.toIsWhiteNoise.measurable_uncurry (Icc 1 (N - 1)) measurableSet_Icc
      (Metric.isBounded_Icc _ _) 0 N hN ν inferInstance 1 measurable_const).2.1.2
    have H₁' : pathSampledLaw η d v P ξ₁ (Icc (-N + 1) (-1)) (-N) 0 ν 1 =
        (pathSampledLaw η d v P ξ (Icc 1 (N - 1)) 0 N ν 1).map φ := by
      have hcomp : (1 : Path → ℝ≥0∞) ∘ Path.reverse = 1 := rfl
      simpa only [ξ₁, φ, eI, eν, neg_zero, hcomp] using H₁
    have H₂ := ((massTransform η d v ⊤ hd hv (by simp) Ω P ξ₁
        hξ₁.toIsWhiteNoise.measurable_uncurry (Icc (-N + 1) (-1)) measurableSet_Icc
        (Metric.isBounded_Icc _ _) (-N) 0 (by linarith) ν inferInstance 1 measurable_const).1
      N 0 0).2
    have eI' : (fun r : ℝ => r - N) ⁻¹' Icc (-N + 1) (-1) = Icc 1 (N - 1) := by
      ext r
      simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have H₂' : pathSampledLaw η d v P ζ (Icc 1 (N - 1)) 0 N ν 1 =
        (pathSampledLaw η d v P ξ₁ (Icc (-N + 1) (-1)) (-N) 0 ν 1).map ψ := by
      have hcomp (T : Path → Path) : (1 : Path → ℝ≥0∞) ∘ T = 1 := rfl
      simpa [ζ, ψ, ZeroShift, eI', neg_add_cancel, hcomp, show (fun p : Plane × Plane => p) = id by rfl]
        using H₂
    have hψ : Measurable ψ := measurable_id.prodMap (ContinuousMap.measurable_iff_eval.2 fun u => by
      change Measurable (fun X : Path => X (max 0 (min N u) - N) + 0)
      simpa only [add_zero] using ContinuousMap.measurable_eval (max 0 (min N u) - N))
    have hφ : Measurable φ := measurable_id.prodMap
      (ContinuousMap.measurable_iff_eval.2 fun u => ContinuousMap.measurable_eval (-u))
    unfold heightSampledLaw
    rw [sampledLaw_eq_pathSampledLaw, sampledLaw_eq_pathSampledLaw,
      H₂', H₁',
      Measure.map_map hψ hφ]
    rfl

end KPZ
