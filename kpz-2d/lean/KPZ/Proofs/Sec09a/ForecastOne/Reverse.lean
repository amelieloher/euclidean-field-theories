module

public import KPZ.Defs.Sec09a.Setting
public import Mathlib.Probability.Moments.Variance
import KPZ.Proofs.Foundations.Maps
import KPZ.Proofs.Foundations.Weight
import KPZ.Proofs.Foundations.Weight.Mass
import KPZ.Proofs.Sec09a.ForecastOne.Entropy
import Mathlib.Tactic.Linarith

/-!
# Reversing the fixed-end sampled law

The time reversal in Step 3 of the proof of Lemma 9.11 acts on the same
sample point, changes the noise by pullback, and carries the sampled path.
The old future slab becomes the new past slab.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace KPZ.ForecastOne

private theorem pullback_ae {S : ℝ × Plane → ℝ × Plane}
    (hS : MeasurePreserving S (spaceTimeMeasure ⊤) (spaceTimeMeasure ⊤)) (f : NoiseSpace ⊤) :
    noisePullback ⊤ ⊤ S 1 f =ᵐ[spaceTimeMeasure ⊤] (fun p => f (S p)) := by
  classical
  have hm : MemLp (fun p => 1 * f (S p)) 2 (spaceTimeMeasure ⊤) := by
    have hh := (Lp.memLp f).comp_measurePreserving hS
    simpa only [one_mul, Function.comp_def] using hh
  rw [noisePullback, dite_eq_left hm]
  simpa only [one_mul] using hm.coeFn_toLp

private theorem pullback_comp {S T : ℝ × Plane → ℝ × Plane}
    (hS : MeasurePreserving S (spaceTimeMeasure ⊤) (spaceTimeMeasure ⊤))
    (hT : MeasurePreserving T (spaceTimeMeasure ⊤) (spaceTimeMeasure ⊤)) (f : NoiseSpace ⊤) :
    noisePullback ⊤ ⊤ S 1 (noisePullback ⊤ ⊤ T 1 f) = noisePullback ⊤ ⊤ (T ∘ S) 1 f := by
  apply Lp.ext
  have h := pullback_ae hT f
  have hp : ∀ᵐ p ∂(spaceTimeMeasure ⊤).map S, (noisePullback ⊤ ⊤ T 1 f) p = f (T p) := by
    rw [hS.map_eq]
    exact h
  filter_upwards [pullback_ae hS (noisePullback ⊤ ⊤ T 1 f), ae_of_ae_map hS.aemeasurable hp,
    pullback_ae (hT.comp hS) f] with p hp₁ hp₂ hp₃
  exact hp₁.trans (hp₂.trans hp₃.symm)

private theorem noisePullback_id (f : NoiseSpace ⊤) : noisePullback ⊤ ⊤ id 1 f = f :=
  Lp.ext (pullback_ae (MeasurePreserving.id _) f)

private theorem maps_preserve (N : ℝ) :
    MeasurePreserving spaceTimeReversal (spaceTimeMeasure ⊤) (spaceTimeMeasure ⊤) ∧
    MeasurePreserving (spaceTimeShift ⊤ N (0 : C(ℝ, Plane)))
      (spaceTimeMeasure ⊤) (spaceTimeMeasure ⊤) := by
  have h := spaceTimeMaps ⊤ (by simp)
  have hr := h.2.1
  have hs := h.1 N (0 : C(ℝ, Plane)) (ContinuousMap.continuous _).measurable
  exact ⟨⟨hr.1, hr.2⟩, ⟨hs.1, hs.2⟩⟩

private theorem shift_reverse (N : ℝ) :
    spaceTimeShift ⊤ N (0 : C(ℝ, Plane)) ∘ spaceTimeReversal = fun p => (N - p.1, p.2) := by
  funext p
  simp only [Function.comp_apply, spaceTimeShift, spaceTimeReversal, ContinuousMap.zero_apply,
    add_zero, sub_eq_add_neg, add_comm, torusRep, ENNReal.toReal_top, lt_self_iff_false, dite_eq_right not_false]

private theorem regular_map {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {T : ℝ × Plane → ℝ × Plane}
    (hT : MeasurePreserving T (spaceTimeMeasure ⊤) (spaceTimeMeasure ⊤)) :
    IsRegularWhiteNoise ⊤ (mapNoise T 1 ξ) P :=
  (mapNoise_isWhiteNoise ⊤ ⊤ T 1 hT.measurable one_ne_zero (by simpa using hT.map_eq)
    Ω P ξ hξ.toIsWhiteNoise).2.1 hξ

private theorem noiseSigma_reverse {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {N : ℝ} (R : ℝ × Plane → ℝ × Plane) (hR : R = fun p => (N - p.1, p.2))
    (hRm : MeasurePreserving R (spaceTimeMeasure ⊤) (spaceTimeMeasure ⊤)) (k : ℝ) :
    noiseSigma ξ (timeSlab (N - k) N) ≤ noiseSigma (mapNoise (l' := ⊤) R 1 ξ) (timeSlab 0 k) := by
  let ξ' : NoiseSpace ⊤ → Ω → ℝ := mapNoise R 1 ξ
  have hξ' := regular_map hξ hRm
  have hRR : R ∘ R = id := by
    rw [hR]
    funext p
    simp only [Function.comp_apply, id_eq, sub_sub_cancel, Prod.mk.eta]
  have hξeq : mapNoise (l' := ⊤) R 1 ξ' = ξ := by
    funext f ω
    change ξ (noisePullback ⊤ ⊤ R 1 (noisePullback ⊤ ⊤ R 1 f)) ω = ξ f ω
    rw [pullback_comp hRm hRm, hRR, noisePullback_id]
  have hset : R ⁻¹' timeSlab (N - k) N = timeSlab 0 k := by
    rw [hR]
    ext p
    simp only [timeSlab, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have he := (mapNoise_isWhiteNoise ⊤ ⊤ R 1 hRm.measurable one_ne_zero
    (by simpa using hRm.map_eq) Ω P ξ' hξ'.toIsWhiteNoise).2.2 (timeSlab (N - k) N)
  rwa [hξeq, hset] at he

/-- Reflection of a sampled zero-to-zero bridge and its noise about time `N/2`. -/
public theorem reverse_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (η : Mollifier) {d v N : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hN : 2 ≤ N) :
    ∃ (ξ' : NoiseSpace ⊤ → Ω → ℝ) (T : Path → Path),
      IsRegularWhiteNoise ⊤ ξ' P ∧ Measurable T ∧
      (∀ X r, 0 ≤ r → r ≤ N → T X r = X (N - r)) ∧
      (∀ r, noiseSigma ξ (timeSlab (N - r) N) ≤ noiseSigma ξ' (timeSlab 0 r)) ∧
      heightSampledLaw η d v P ξ' N =
        (heightSampledLaw η d v P ξ N).map (Prod.map id T) ∧
      variance (twoEndedHeight η d v ξ' 0 N 0 0) P =
        variance (twoEndedHeight η d v ξ 0 N 0 0) P := by
  let g : C(ℝ, Plane) := 0
  let S := spaceTimeShift ⊤ N g
  let R := S ∘ spaceTimeReversal
  let ξ₁ : NoiseSpace ⊤ → Ω → ℝ := mapNoise spaceTimeReversal 1 ξ
  let ξ₂ : NoiseSpace ⊤ → Ω → ℝ := mapNoise S 1 ξ₁
  obtain ⟨hrev, hshift⟩ := maps_preserve N
  have hR : MeasurePreserving R (spaceTimeMeasure ⊤) (spaceTimeMeasure ⊤) := hshift.comp hrev
  have hξ₁ : IsRegularWhiteNoise ⊤ ξ₁ P := regular_map hξ hrev
  have hξ₂ : IsRegularWhiteNoise ⊤ ξ₂ P := regular_map hξ₁ hshift
  have hξ₂eq : ξ₂ = mapNoise (l' := ⊤) R 1 ξ := by
    funext f ω
    change ξ (noisePullback ⊤ ⊤ spaceTimeReversal 1 (noisePullback ⊤ ⊤ S 1 f)) ω =
      ξ (noisePullback ⊤ ⊤ R 1 f) ω
    rw [pullback_comp hrev hshift]
  let I := Set.Icc (1 : ℝ) (N - 1)
  let J := Set.Icc (-N + 1) (-1)
  let ν : Kernel Ω (Plane × Plane) := Kernel.const Ω (Measure.dirac (0, 0))
  let T₀ : Path → Path := fun X => Path.clamp 0 N (X.shift N g)
  let T : Path → Path := T₀ ∘ Path.reverse
  have hpos : 0 < N := by linarith
  have hm₀ : Measurable T₀ := WeightAux.measurable_shiftPath N g 0 N
  have hm : Measurable T := hm₀.comp WeightAux.measurable_reversePath
  refine ⟨ξ₂, T, hξ₂, hm, ?_, ?_, ?_⟩
  · intro X r hr₀ hrN
    change (X (-(max 0 (min N r) - N)) + g (max 0 (min N r) - N)) = X (N - r)
    rw [min_eq_right hrN, max_eq_right hr₀]
    simp only [g, ContinuousMap.zero_apply, add_zero, neg_sub]
  · rw [hξ₂eq]
    exact noiseSigma_reverse hξ R (shift_reverse N) hR
  · have hJ : Neg.neg ⁻¹' I = J := by
      ext r
      simp only [I, J, Set.mem_preimage, Set.mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have hI : (fun r : ℝ => r - N) ⁻¹' J = I := by
      ext r
      simp only [I, J, Set.mem_preimage, Set.mem_Icc]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    have hνR : ν.map Prod.swap = ν := by
      simp only [ν, Kernel.map_const _ measurable_swap, Measure.map_dirac' measurable_swap]
      rfl
    have hνS : (ν.map fun p : Plane × Plane => (p.1 + g (-N), p.2 + g 0)) = ν := by
      have hh : (fun p : Plane × Plane => (p.1 + g (-N), p.2 + g 0)) = id := by
        funext p
        simp only [g, ContinuousMap.zero_apply, add_zero, Prod.mk.eta, id_eq]
      rw [hh, Kernel.map_id]
    have h1 := (massTransform η d v ⊤ hd hv (by simp) Ω P ξ hξ.toIsWhiteNoise.measurable_uncurry I
      measurableSet_Icc (Metric.isBounded_Icc _ _) 0 N hpos ν inferInstance 1 measurable_const).2.1
    have h1' :
        pathMass η d v ξ₁ J (-N) 0 ν 1 = pathMass η d v ξ I 0 N ν 1 ∧
        pathSampledLaw η d v P ξ₁ J (-N) 0 ν 1 =
          (pathSampledLaw η d v P ξ I 0 N ν 1).map (Prod.map id Path.reverse) := by
      simpa only [hJ, hνR, neg_zero, Function.comp_def, Pi.one_def] using h1
    have h2 := (massTransform η d v ⊤ hd hv (by simp) Ω P ξ₁ hξ₁.toIsWhiteNoise.measurable_uncurry J
      measurableSet_Icc (Metric.isBounded_Icc _ _) (-N) 0 (by linarith) ν inferInstance
        1 measurable_const).1 N 0 0
    have hzero : (⟨fun r : ℝ => (0 : Plane) + r • (0 : Plane), by fun_prop⟩ : C(ℝ, Plane)) = g := by
      ext r
      simp only [ContinuousMap.coe_mk, smul_zero, add_zero, g, ContinuousMap.zero_apply]
    have h2' : pathMass η d v ξ₂ I 0 N ν 1 = pathMass η d v ξ₁ J (-N) 0 ν 1 ∧
        pathSampledLaw η d v P ξ₂ I 0 N ν 1 =
          (pathSampledLaw η d v P ξ₁ J (-N) 0 ν 1).map (Prod.map id T₀) := by
      dsimp only at h2
      rw [hzero] at h2
      simpa only [hI, hνS, neg_add_cancel, zero_add, Function.comp_def, Pi.one_def,
        ξ₂, S, T₀] using h2
    have hlaw : heightSampledLaw η d v P ξ₂ N =
        (heightSampledLaw η d v P ξ N).map (Prod.map id T) := by
      simp only [heightSampledLaw, sampledLaw_eq_pathSampledLaw]
      change pathSampledLaw η d v P ξ₂ I 0 N ν 1 =
        (pathSampledLaw η d v P ξ I 0 N ν 1).map (Prod.map id T)
      rw [h2'.2, h1'.2,
        Measure.map_map (measurable_id.prodMap hm₀)
          (measurable_id.prodMap WeightAux.measurable_reversePath)]
      rfl
    have hmass : twoEndedMass η d v ξ₂ 0 N 0 0 = twoEndedMass η d v ξ 0 N 0 0 := by
      funext ω
      rw [twoEndedMass, twoEndedMass, zero_add, mass_eq_pathMass, mass_eq_pathMass]
      exact congrFun (h2'.1.trans h1'.1) ω
    refine ⟨hlaw, variance_congr ?_⟩
    filter_upwards [height_mass_eq_exp (η := η) hd hv hξ₂.toIsWhiteNoise hN,
      height_mass_eq_exp (η := η) hd hv hξ.toIsWhiteNoise hN] with ω h₁ h₂
    have he := h₁.symm.trans ((congrFun hmass ω).trans h₂)
    exact Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le
      (Real.exp_pos _).le).1 he)

end KPZ.ForecastOne
