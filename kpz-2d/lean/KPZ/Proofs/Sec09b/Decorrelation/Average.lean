module

public import KPZ.Proofs.Sec09b.Decorrelation.Fiber
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.Integration

/-!
# Averaging the localized covariance

Use the product of the exterior and interior laws to freeze the exterior
configuration. Fubini and the disk area estimate give the bound in
the proof of Lemma 9.23.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Decorrelation

public noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ}

theorem memLp_translate {g : Config → ℝ} (hg : Measurable g)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (a b : ℝ) (x : Plane)
    (hi : MemLp (g ∘ noiseConfig ξ) 2 P) :
    MemLp (g ∘ translate a b x ∘ noiseConfig ξ) 2 P := by
  have hm := (measurable_translate a b x).comp (measurable_config hξ.toIsWhiteNoise)
  apply (memLp_map_measure_iff hg.aestronglyMeasurable hm.aemeasurable).1
  rw [map_translate_config hξ]
  exact (memLp_map_measure_iff hg.aestronglyMeasurable
    (measurable_config hξ.toIsWhiteNoise).aemeasurable).2 hi

theorem integral_translate {g : Config → ℝ} (hg : Measurable g)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (a b : ℝ) (x : Plane) :
    (∫ ω, g (translate a b x (noiseConfig ξ ω)) ∂P) = ∫ ω, g (noiseConfig ξ ω) ∂P := by
  change (∫ ω, g ((translate a b x ∘ noiseConfig ξ) ω) ∂P) = _
  rw [← integral_map ((measurable_translate a b x).comp
      (measurable_config hξ.toIsWhiteNoise)).aemeasurable hg.aestronglyMeasurable,
    map_translate_config hξ,
    integral_map (measurable_config hξ.toIsWhiteNoise).aemeasurable hg.aestronglyMeasurable]

omit [IsProbabilityMeasure P] in
theorem integrable_sq {X : Ω → ℝ} (hX : MemLp X 2 P) :
    Integrable (fun ω => X ω ^ 2) P :=
  (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).1 hX

omit [IsProbabilityMeasure P] in
private theorem abs_integral_mul_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ ω, f ω * g ω ∂P| ≤ ((∫ ω, f ω ^ 2 ∂P) + (∫ ω, g ω ^ 2 ∂P)) / 2 := by
  refine abs_integral_le_integral_abs.trans ?_
  have hi : Integrable (fun ω => (f ω ^ 2 + g ω ^ 2) / 2) P :=
    ((integrable_sq hf).add (integrable_sq hg)).div_const (2 : ℝ)
  have he (ω : Ω) : |f ω * g ω| ≤ (f ω ^ 2 + g ω ^ 2) / 2 := by
    rw [abs_mul]
    have hω := two_mul_le_add_sq |f ω| |g ω|
    rw [sq_abs, sq_abs] at hω
    linarith only [hω]
  have h := integral_mono (show Integrable (fun ω => |f ω * g ω|) P from
      (hf.integrable_mul hg).abs) hi he
  rwa [integral_div, integral_add (integrable_sq hf) (integrable_sq hg)] at h

/-- Covariance of an observable and its abruptly translated version. -/
@[expose] def correlation (P : Measure Ω) (ξ : NoiseSpace ⊤ → Ω → ℝ) (a b : ℝ)
    (g : Config → ℝ) (x : Plane) : ℝ :=
  ∫ ω, g (noiseConfig ξ ω) * g (translate a b x (noiseConfig ξ ω)) ∂P

private theorem measurable_correlation {g : Config → ℝ} (hg : Measurable g)
    (hξ : IsWhiteNoise ⊤ ξ P) (a b : ℝ) : Measurable (correlation P ξ a b g) :=
  ((hg.comp ((measurable_config hξ).comp measurable_snd)).mul
    (hg.comp (measurable_shifted_config hξ a b))).stronglyMeasurable.integral_prod_right'.measurable

private theorem abs_correlation_le {g : Config → ℝ} (hg : Measurable g)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (a b : ℝ)
    (hi : MemLp (g ∘ noiseConfig ξ) 2 P) (x : Plane) :
    |correlation P ξ a b g x| ≤ ∫ ω, g (noiseConfig ξ ω) ^ 2 ∂P := by
  have h := abs_integral_mul_le hi (memLp_translate hg hξ a b x hi)
  have he := integral_translate (hg.pow_const 2) hξ a b x
  simp only [Function.comp_apply] at h
  rw [he, add_self_div_two] at h
  exact h

theorem ball_finite (ρ : ℝ) :
    IsFiniteMeasure ((volume : Measure Plane).restrict (Metric.closedBall 0 ρ)) :=
  ⟨by rw [Measure.restrict_apply_univ, EuclideanSpace.volume_closedBall_fin_two]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top⟩

theorem integrableOn_correlation {g : Config → ℝ} (hg : Measurable g)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (a b : ℝ)
    (hi : MemLp (g ∘ noiseConfig ξ) 2 P) (ρ : ℝ) :
    IntegrableOn (correlation P ξ a b g) (Metric.closedBall (0 : Plane) ρ) := by
  let := ball_finite ρ
  exact (integrable_const _).mono'
    (measurable_correlation hg hξ.toIsWhiteNoise a b).aestronglyMeasurable
      (.of_forall fun x => abs_correlation_le hg hξ a b hi x)

private theorem fiber_bound {K : ℕ} {a b R : ℝ} {c : Config → Fin K → Plane}
    {g : Config → ℝ} (hg : Measurable g) (hc : DependsOnlyOffSlab a b c)
    (hloc : DependsLocallyOnSlab a b R c g) (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (e : Config) (x : Plane) (he : translate a b x e = e) :
    let I := Prod.snd ∘ split a b ∘ noiseConfig ξ
    let ν := interiorLaw P ξ a b
    let f := fun ω => center ν g (e, I ω)
    let f' := fun ω => center ν g (e, translate a b x (I ω))
    Integrable (fun ω => g (assemble (e, I ω))) P →
      MemLp f 2 P → MemLp f' 2 P →
      |∫ ω, f ω * f' ω ∂P| ≤ (overlapShifts R (c e)).indicator
        (fun _ => ∫ ω, f ω ^ 2 ∂P) x := by
  intro I ν f f' hgI hf hf'
  let : IsProbabilityMeasure ν := interiorLaw_prob hξ.toIsWhiteNoise a b
  have hI : Measurable I := (measurable_split a b).snd.comp
    (measurable_config hξ.toIsWhiteNoise)
  by_cases hx : x ∈ overlapShifts R (c e)
  · rw [indicator_of_mem hx]
    have h := abs_integral_mul_le hf hf'
    let W (i : Config) := center ν g (e, i) ^ 2
    have hW : Measurable W :=
      ((measurable_center hg).comp measurable_prodMk_left).pow_const 2
    have hTx := measurable_translate a b x
    have heq : (∫ ω, f' ω ^ 2 ∂P) = ∫ ω, f ω ^ 2 ∂P := by
      change (∫ ω, (W ∘ translate a b x) (I ω) ∂P) = ∫ ω, W (I ω) ∂P
      rw [← integral_map hI.aemeasurable (hW.comp hTx).aestronglyMeasurable]
      change (∫ i, W (translate a b x i) ∂ν) = _
      rw [← integral_map hTx.aemeasurable hW.aestronglyMeasurable, map_interiorLaw_translate hξ]
      exact integral_map hI.aemeasurable hW.aestronglyMeasurable
    rwa [heq, add_self_div_two] at h
  · rw [indicator_of_notMem hx]
    have hind := frozen_indep hξ.toIsWhiteNoise hg hc hloc e x hx he ν
    have hzero : (∫ ω, f ω ∂P) = 0 := by
      have hh : (∫ i, g (assemble (e, i)) ∂ν) = ∫ ω, g (assemble (e, I ω)) ∂P :=
        integral_map hI.aemeasurable
          ((hg.comp (measurable_assemble.comp measurable_prodMk_left)).aestronglyMeasurable)
      simp only [f, center, hh]
      rw [integral_sub hgI (integrable_const _), integral_const]
      simp
    have hin : f ⟂ᵢ[P] f' := hind
    rw [hin.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable hf'.aestronglyMeasurable,
      hzero, zero_mul, abs_zero]

theorem localized_average {K : ℕ} {a b R : ℝ} (hR : 0 ≤ R) (ρ : ℝ)
    {c : Config → Fin K → Plane} {g : Config → ℝ} (hcm : Measurable c) (hg : Measurable g)
    (hc : DependsOnlyOffSlab a b c) (hloc : DependsLocallyOnSlab a b R c g)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (hi : Integrable (g ∘ noiseConfig ξ) P)
    (h2 : MemLp (centered P ξ a b g ∘ noiseConfig ξ) 2 P) :
    (∫ x in Metric.closedBall (0 : Plane) ρ, |correlation P ξ a b (centered P ξ a b g) x|) ≤
      ((K : ℝ) ^ 2 * (Real.pi * (2 * R) ^ 2)) *
        ∫ ω, centered P ξ a b g (noiseConfig ξ ω) ^ 2 ∂P := by
  let Z := split a b ∘ noiseConfig ξ
  let E := Prod.fst ∘ Z
  let I := Prod.snd ∘ Z
  let ν := interiorLaw P ξ a b
  let φ (p : Config × Config) := center ν g p
  let μ := (volume : Measure Plane).restrict (Metric.closedBall 0 ρ)
  let : IsFiniteMeasure μ := ball_finite ρ
  let : IsProbabilityMeasure ν := interiorLaw_prob hξ.toIsWhiteNoise a b
  have hZ : Measurable Z := (measurable_split a b).comp (measurable_config hξ.toIsWhiteNoise)
  have hE : Measurable E := hZ.fst
  have hI : Measurable I := hZ.snd
  have hφ : Measurable φ := measurable_center hg
  let S (p : Ω × Ω) := (E p.1, I p.2)
  have hS : Measurable S := hE.prodMap hI
  have hmap : (P.prod P).map S = P.map Z := by
    rw [split_map_eq_prod hξ.toIsWhiteNoise a b]
    exact (Measure.map_prod_map P P hE hI).symm
  have htrans {F : Config × Config → ℝ} (hFm : Measurable F) (hF : MemLp (F ∘ Z) 2 P) :
      MemLp (F ∘ S) 2 (P.prod P) := by
    apply (memLp_map_measure_iff hFm.aestronglyMeasurable hS.aemeasurable).1
    rw [hmap]
    exact (memLp_map_measure_iff hFm.aestronglyMeasurable hZ.aemeasurable).2 hF
  let V := φ ∘ S
  have hV : MemLp V 2 (P.prod P) := htrans hφ h2
  have hVm : Measurable V := hφ.comp hS
  have hiG : Integrable ((g ∘ assemble) ∘ S) (P.prod P) := by
    rw [← integrable_map_measure (hg.comp measurable_assemble).aestronglyMeasurable hS.aemeasurable,
      hmap, integrable_map_measure (hg.comp measurable_assemble).aestronglyMeasurable hZ.aemeasurable]
    apply hi.congr
    filter_upwards [ae_assemble_split hξ.toIsWhiteNoise a b hg] with ω hw
    exact hw.symm
  let Q (ω : Ω) := ∫ ω', V (ω, ω') ^ 2 ∂P
  have hQm : Measurable Q := (hVm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hQi : Integrable Q P := (integrable_sq hV).integral_prod_left
  have hQnonneg (ω : Ω) : 0 ≤ Q ω := integral_nonneg fun _ => sq_nonneg _
  have hQeq : (∫ ω, Q ω ∂P) = ∫ ω, centered P ξ a b g (noiseConfig ξ ω) ^ 2 ∂P := by
    rw [← integral_prod _ (integrable_sq hV)]
    change (∫ p, φ (S p) ^ 2 ∂P.prod P) = ∫ ω, φ (Z ω) ^ 2 ∂P
    rw [← integral_map hS.aemeasurable (hφ.pow_const 2).aestronglyMeasurable, hmap,
      integral_map hZ.aemeasurable (hφ.pow_const 2).aestronglyMeasurable]
  let T : Set (Plane × Ω) := {p | p.1 ∈ overlapShifts R (c (E p.2))}
  let B := T.indicator (Q ∘ Prod.snd)
  have hT : MeasurableSet T := by
    exact measurableSet_overlapShifts_prod R (c := c ∘ E) (hcm.comp hE)
  have hBm : Measurable B := (hQm.comp measurable_snd).indicator hT
  have hB (x : Plane) (ω : Ω) :
      B (x, ω) = (overlapShifts R (c (E ω))).indicator (fun _ => Q ω) x := by
    by_cases h : x ∈ overlapShifts R (c (E ω))
    · have h' : (x, ω) ∈ T := h
      rw [show B (x, ω) = T.indicator (Q ∘ Prod.snd) (x, ω) from rfl,
        indicator_of_mem h', indicator_of_mem h]
      rfl
    · have h' : (x, ω) ∉ T := h
      rw [show B (x, ω) = T.indicator (Q ∘ Prod.snd) (x, ω) from rfl,
        indicator_of_notMem h', indicator_of_notMem h]
  have hBn (p : Plane × Ω) : ‖B p‖ ≤ Q p.2 := by
    rcases p with ⟨x, ω⟩
    rw [hB]
    by_cases h : x ∈ overlapShifts R (c (E ω))
    · rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (hQnonneg ω)]
    · simpa only [indicator_of_notMem h, norm_zero] using hQnonneg ω
  have hBi : Integrable B (μ.prod P) :=
    (hQi.comp_snd μ).mono' hBm.aestronglyMeasurable (.of_forall hBn)
  have hcg : Measurable (centered P ξ a b g) :=
    measurable_centered hξ.toIsWhiteNoise a b hg
  have hcorr (x : Plane) : |correlation P ξ a b (centered P ξ a b g) x| ≤
      ∫ ω, B (x, ω) ∂P := by
    let φ' (p : Config × Config) := φ (p.1, translate a b x p.2)
    have hφ' : Measurable φ' :=
      hφ.comp (measurable_fst.prodMk ((measurable_translate a b x).comp measurable_snd))
    have hφ'eq (ω : Ω) : φ' (Z ω) =
        centered P ξ a b g (translate a b x (noiseConfig ξ ω)) := by
      change φ ((Z ω).1, translate a b x (Z ω).2) =
        φ (split a b (translate a b x (noiseConfig ξ ω)))
      rw [split_translate]
      rfl
    have hV' : MemLp (φ' ∘ S) 2 (P.prod P) :=
      htrans hφ' ((memLp_translate hcg hξ a b x h2).ae_eq (.of_forall fun ω => (hφ'eq ω).symm))
    have hp : Integrable (fun p => φ (S p) * φ' (S p)) (P.prod P) := hV.integrable_mul hV'
    have heq : correlation P ξ a b (centered P ξ a b g) x =
        ∫ p, φ (S p) * φ' (S p) ∂P.prod P := by
      unfold correlation
      simp_rw [← hφ'eq]
      change (∫ ω, φ (Z ω) * φ' (Z ω) ∂P) = _
      have hm : Measurable (fun p => φ p * φ' p) := hφ.mul hφ'
      rw [← integral_map hZ.aemeasurable hm.aestronglyMeasurable, ← hmap,
        integral_map hS.aemeasurable hm.aestronglyMeasurable]
    rw [heq, integral_prod _ hp]
    have hBin : Integrable (fun ω => B (x, ω)) P :=
      hQi.mono' (hBm.comp measurable_prodMk_left).aestronglyMeasurable
        (.of_forall fun ω => hBn (x, ω))
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hp.integral_prod_left.abs hBin ?_)
    filter_upwards [hiG.prod_right_ae, (integrable_sq hV).prod_right_ae,
      (integrable_sq hV').prod_right_ae] with ω hgω hvω hv'ω
    rw [hB]
    exact fiber_bound hg hc hloc hξ (E ω) x (translate_exterior a b x (noiseConfig ξ ω)) hgω
      ((memLp_two_iff_integrable_sq ((hVm.comp measurable_prodMk_left).aestronglyMeasurable)).2 hvω)
      ((memLp_two_iff_integrable_sq (((hφ'.comp hS).comp measurable_prodMk_left).aestronglyMeasurable)).2 hv'ω)
  have hcorrInt := (integrableOn_correlation hcg hξ a b h2 ρ).abs
  refine (integral_mono hcorrInt hBi.integral_prod_left hcorr).trans ?_
  change (∫ x, ∫ ω, B (x, ω) ∂P ∂μ) ≤ _
  rw [integral_integral_swap (f := fun x ω => B (x, ω)) hBi, ← hQeq, ← integral_const_mul]
  refine integral_mono hBi.swap.integral_prod_left (hQi.const_mul _) (fun ω => ?_)
  change (∫ x, B (x, ω) ∂μ) ≤ _
  simp_rw [hB]
  rw [integral_indicator_const _ (measurableSet_overlapShifts R (c (E ω))), smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hQnonneg ω)
  rw [MeasureTheory.measureReal_restrict_apply (measurableSet_overlapShifts R (c (E ω)))]
  refine (measureReal_mono (μ := volume) (s₁ := _ ∩ Metric.closedBall 0 ρ)
    (s₂ := overlapShifts R (c (E ω))) inter_subset_left ?_).trans
    (overlapShifts_volume hR (c (E ω)))
  unfold overlapShifts
  exact (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun _ _ =>
    by rw [EuclideanSpace.volume_closedBall_fin_two]
       exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top) |>.ne

end

end KPZ.Decorrelation
