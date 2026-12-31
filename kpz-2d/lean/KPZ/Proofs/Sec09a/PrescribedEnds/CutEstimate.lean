module

import KPZ.Proofs.Common.SquareIndex
public import KPZ.Proofs.Sec09a.PrescribedEnds.PastedJoin
public import KPZ.Proofs.Sec09a.PrescribedEnds.Tilt
import KPZ.Proofs.Sec09a.PrescribedEnds.Sampling
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Entropy and height bounds at one cut

Integrate the join at a fixed sampled cut, as in the proof of Lemma 9.6.
The two buffer integrals are their common mean and the entropy estimate
controls the join error. The original middle height and displacement retain
their sampled means.
-/

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace KPZ.PrescribedEnds

variable {Ω B : Type} [MeasurableSpace Ω] [MeasurableSpace B]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Measure B} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ} {ξ' : NoiseSpace ⊤ → B → ℝ}
  {η : Mollifier} {d v a b u : ℝ}

/-- The information at one cut, prior to averaging over the cut run. -/
@[expose] public noncomputable def cutInfo (i : ℕ) (μ : Measure Ω)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (a b : ℝ) (X Y : Ω → Plane) : ℝ≥0∞ :=
  condMutualInfo μ (fun p => indexPair i (X p) (Y p))
    (noiseSigma ξ (timeSlab a b)) (noiseSigma ξ (timeSlab 0 a))

private theorem integrate_join {W : Type} [MeasurableSpace W] {M : Measure W}
    [IsProbabilityMeasure M] {F L R G D E : W → ℝ} {K : ℝ}
    (hF : Integrable F M) (hL : Integrable L M) (hR : Integrable R M)
    (hG : Integrable G M) (hD : Integrable D M) (hE : Integrable E M)
    (h : ∀ᵐ p ∂M, L p + R p + G p + D p - K - |E p| ≤ F p) :
    (∫ p, L p ∂M) + (∫ p, R p ∂M) + (∫ p, G p ∂M) + (∫ p, D p ∂M) -
      K - (∫ p, |E p| ∂M) ≤ ∫ p, F p ∂M := by
  let S (p : W) := L p + R p + G p + D p
  have hS : Integrable S M := ((hL.add hR).add hG).add hD
  have hLeft : Integrable (fun p => S p - K - |E p|) M :=
    (hS.sub (integrable_const _)).sub hE.abs
  have hh := integral_mono_ae hLeft hF h
  have he : (∫ p, S p - K - |E p| ∂M) =
      (∫ p, S p ∂M) - K - ∫ p, |E p| ∂M := by
    rw [integral_sub (f := fun p => S p - K) (hS.sub (integrable_const K)) hE.abs,
      integral_sub hS (integrable_const K), integral_const, probReal_univ, one_smul]
  rw [he] at hh
  have hS' : (∫ p, S p ∂M) = (∫ p, L p ∂M) + (∫ p, R p ∂M) +
      (∫ p, G p ∂M) + ∫ p, D p ∂M := by
    unfold S
    rw [integral_add (f := fun p => L p + R p + G p) ((hL.add hR).add hG) hD,
      integral_add (f := fun p => L p + R p) (hL.add hR) hG, integral_add hL hR]
  rwa [hS'] at hh

private theorem measurable_pasted (i : ℕ) (hξ : IsRegularWhiteNoise ⊤ ξ μ)
    (hξ' : IsRegularWhiteNoise ⊤ ξ' P) {X Y : Ω → Plane}
    (hi : Measurable (fun p => indexPair i (X p) (Y p))) :
    Measurable (pastedConfig i a b u ξ ξ' X Y) :=
  measurable_crossingSplice (idx := fun p => indexPair i (X p) (Y p)) i a b u hξ hξ' hi

private theorem klDiv_pasted (i : ℕ) (hξ : IsRegularWhiteNoise ⊤ ξ μ)
    (hξ' : IsRegularWhiteNoise ⊤ ξ' P) {X Y : Ω → Plane}
    (hi : Measurable (fun p => indexPair i (X p) (Y p))) :
    klDiv ((μ.prod P).map (pastedConfig i a b u ξ ξ' X Y)) (P.map (noiseConfig ξ')) ≤
      cutInfo i μ ξ a b X Y :=
  klDiv_crossingSplice (idx := fun p => indexPair i (X p) (Y p)) i a b u hξ hξ' hi

/-- At each fixed cut there is a tilted law with the prescribed ends and the joined mean. -/
public theorem prescribed_cut (h5 : ConcavityTails.partHeight.Stmt) (i : ℕ)
    (hd : 0 < d) (hv : 0 < v) (hu : 2 ≤ u) (hus : u ≤ b - a)
    (hξ : IsRegularWhiteNoise ⊤ ξ μ) (hξ' : IsRegularWhiteNoise ⊤ ξ' P)
    {X Y : Ω → Plane} (hX : Measurable X) (hY : Measurable Y)
    (hi : cutInfo i μ ξ a b X Y ≠ ⊤)
    (hG : Integrable (fun p => freeHeight η d v ξ a b (X p) (Y p) p) μ)
    (hD : Integrable (fun p => ‖Y p - X p‖ ^ 2) μ)
    {K : ℝ} (_hK : 0 < K)
    (hErr : (∫⁻ c, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) *
      |coordinateJoinError η d v ⊤ (joinTimes (b - a) u) 0 0 c|))
      ∂P.map (noiseConfig ξ')) ≤ ENNReal.ofReal K) :
    ∃ P' : Measure B, IsProbabilityMeasure P' ∧ klDiv P' P ≤ cutInfo i μ ξ a b X Y ∧
      Integrable (twoEndedHeight η d v ξ' 0 (b - a + 2 * u) 0 0) P' ∧
      2 * meanHeight η d v P ξ' u + (∫ p, freeHeight η d v ξ a b (X p) (Y p) p ∂μ) +
        (∫ p, ‖Y p - X p‖ ^ 2 ∂μ) / (2 * (b - a)) -
        (4 : ℝ) ^ (i + 1) / u - 2 * Real.log (2 * Real.pi * u) - 1 / 3 -
        4 * ((cutInfo i μ ξ a b X Y).toReal + Real.log K) ≤
          ∫ ω, twoEndedHeight η d v ξ' 0 (b - a + 2 * u) 0 0 ω ∂P' := by
  let s := b - a
  let T := s + 2 * u
  let Z := pastedConfig i a b u ξ ξ' X Y
  let M := μ.prod P
  let Q := M.map Z
  let ν := P.map (noiseConfig ξ')
  let H := coordinateHeight η d v ⊤ 0 T 0 0
  let E := coordinateJoinError η d v ⊤ (joinTimes s u) 0 0
  let idx (p : Ω) := indexPair i (X p) (Y p)
  have hs : 2 ≤ s := hu.trans hus
  have hT : 2 ≤ T := by dsimp [T]; linarith
  have hidx : Measurable idx := ((KPZ.measurable_dyadic_squareIndex i).comp hX).prodMk
    ((KPZ.measurable_dyadic_squareIndex i).comp hY)
  have hZ : Measurable Z := measurable_pasted (a := a) (b := b) (u := u) i hξ hξ' hidx
  let _ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_config hξ'.measurable_uncurry).aemeasurable).2
      inferInstance
  have hkl : klDiv Q ν ≤ cutInfo i μ ξ a b X Y :=
    klDiv_pasted (a := a) (b := b) (u := u) i hξ hξ' hidx
  have hfin : klDiv Q ν ≠ ⊤ := ne_top_of_le_ne_top hi hkl
  have hH : Integrable H Q := integrable_tilt_height (η := η) (Q := Q) h5 hT hξ' hd hv hfin
  have hE : Measurable E := measurable_coordinateJoinError η hd hv.le (by simp) _ _ _
  obtain ⟨hEi, hEmean⟩ := integral_abs_le_of_lintegral_exp (Q := Q) (P := ν) hfin hE (by norm_num : 0 < (1 / 4 : ℝ)) hErr
  obtain ⟨P', hP', hkl', hheight, hmean⟩ := lift_prescribedHeight (η := η) (Q := Q) hT hξ' hd hv.le hfin hH
  refine ⟨P', hP', hkl'.trans hkl, hheight, ?_⟩
  let x (p : Ω) := X p - squareCentre i (squareIndex i (X p))
  let y (p : Ω) := Y p - squareCentre i (squareIndex i (Y p))
  have hx : Measurable x := hX.sub ((measurable_of_countable (squareCentre i)).comp
    ((KPZ.measurable_dyadic_squareIndex i).comp hX))
  have hy : Measurable y := hY.sub ((measurable_of_countable (squareCentre i)).comp
    ((KPZ.measurable_dyadic_squareIndex i).comp hY))
  let L (p : Ω × B) := coordinateHeight η d v ⊤ 0 u 0 (x p.1) (noiseConfig ξ' p.2)
  let R (p : Ω × B) := coordinateHeight η d v ⊤ (u + s) T (y p.1) 0 (noiseConfig ξ' p.2)
  obtain ⟨hL, hLm⟩ : Integrable L M ∧ (∫ p, L p ∂M) = meanHeight η d v P ξ' u := by
    have hh := integral_coordinateBuffer (η := η) (μ := μ) (x := fun _ => 0) (y := x)
      (by linarith : 0 + 2 ≤ u) hd hv.le hξ' measurable_const hx
    simpa only [sub_zero] using hh
  obtain ⟨hR, hRm⟩ : Integrable R M ∧ (∫ p, R p ∂M) = meanHeight η d v P ξ' u := by
    have hh := integral_coordinateBuffer (η := η) (μ := μ) (x := y) (y := fun _ => 0)
      (show u + s + 2 ≤ T by dsimp [T]; linarith) hd hv.le hξ' hy measurable_const
    rwa [show T - (u + s) = u by dsimp [T]; ring] at hh
  let G (p : Ω) := freeHeight η d v ξ a b (X p) (Y p) p
  let D (p : Ω) := ‖Y p - X p‖ ^ 2
  let K' := (4 : ℝ) ^ (i + 1) / u + 2 * Real.log (2 * Real.pi * u) + 1 / 3
  have hp : MeasurePreserving (Prod.fst : Ω × B → Ω) M μ := measurePreserving_fst
  have hJ : ∀ᵐ p ∂M, L p + R p + G p.1 + D p.1 / (2 * s) - K' - |E (Z p)| ≤ H (Z p) := by
    have hh := ae_pasted_join (η := η) i hu hus hd hv hξ hξ' X Y
    filter_upwards [hh] with p hp
    change L p + R p + G p.1 + D p.1 / (2 * s) - (4 : ℝ) ^ (i + 1) / u -
      2 * Real.log (2 * Real.pi * u) - 1 / 3 - |E (Z p)| ≤ H (Z p) at hp
    simpa only [K', sub_sub] using hp
  have hGp : Integrable (fun p : Ω × B => G p.1) M := hp.integrable_comp_of_integrable hG
  have hDp : Integrable (fun p : Ω × B => D p.1) M := hp.integrable_comp_of_integrable hD
  have h := integrate_join (hH.comp_measurable hZ) hL hR hGp
    (hDp.div_const (2 * s)) (hEi.comp_measurable hZ) hJ
  have hGm : (∫ p : Ω × B, G p.1 ∂M) = ∫ p, G p ∂μ := by
    rw [← hp.map_eq] at hG
    rw [← integral_map hp.measurable.aemeasurable hG.aestronglyMeasurable, hp.map_eq]
  have hDm : (∫ p : Ω × B, D p.1 ∂M) = ∫ p, D p ∂μ := by
    rw [← hp.map_eq] at hD
    rw [← integral_map hp.measurable.aemeasurable hD.aestronglyMeasurable, hp.map_eq]
  have hHm : (∫ p, (H ∘ Z) p ∂M) = ∫ c, H c ∂Q :=
    (integral_map hZ.aemeasurable hH.aestronglyMeasurable).symm
  have hEm : (∫ p, |(E ∘ Z) p| ∂M) = ∫ c, |E c| ∂Q :=
    (integral_map hZ.aemeasurable hEi.abs.aestronglyMeasurable).symm
  change (∫ p, L p ∂M) + (∫ p, R p ∂M) + (∫ p : Ω × B, G p.1 ∂M) +
    (∫ p : Ω × B, D p.1 / (2 * s) ∂M) - K' - (∫ p, |(E ∘ Z) p| ∂M) ≤
      ∫ p, (H ∘ Z) p ∂M at h
  change (∫ ω, twoEndedHeight η d v ξ' 0 T 0 0 ω ∂P') = ∫ c, H c ∂Q at hmean
  rw [hLm, hRm, hGm, integral_div, hDm, hEm, hHm, ← hmean] at h
  have hk := ENNReal.toReal_mono hi hkl
  change _ ≤ (cutInfo i μ ξ a b X Y).toReal at hk
  have hErr' : (∫ c, |E c| ∂Q) ≤ 4 * ((cutInfo i μ ξ a b X Y).toReal + Real.log K) := by
    linarith only [hk, hEmean]
  change 2 * meanHeight η d v P ξ' u + (∫ p, G p ∂μ) +
    (∫ p, D p ∂μ) / (2 * s) - (4 : ℝ) ^ (i + 1) / u -
    2 * Real.log (2 * Real.pi * u) - 1 / 3 -
    4 * ((cutInfo i μ ξ a b X Y).toReal + Real.log K) ≤
      ∫ ω, twoEndedHeight η d v ξ' 0 T 0 0 ω ∂P'
  dsimp only [K'] at h
  linarith only [h, hErr']

end KPZ.PrescribedEnds
