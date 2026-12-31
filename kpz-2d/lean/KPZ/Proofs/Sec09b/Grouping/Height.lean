module

public import KPZ.Proofs.Sec09b.Grouping.Bridge
public import KPZ.Proofs.Sec09b.Grouping.Translation
import KPZ.Proofs.Foundations.Weight
import KPZ.Proofs.Foundations.JointLaws
import KPZ.Proofs.Foundations.Measurability.PathMass
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.Measurability.Mass
import KPZ.Proofs.Foundations.Measurability.Weight
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import KPZ.Proofs.Foundations.TwoEnded
import KPZ.Proofs.Foundations.Maps.MapNoise
import KPZ.Proofs.Foundations.Maps.SpaceTimeMaps
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The cost of the gradual translation

Disintegrate the sampled path law, apply Jensen to the bridge density, and use the square
displacement at the ramp endpoints, as in Step 4 of the proof of Lemma 9.24.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.Grouping

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}

@[expose] public noncomputable def endpointDisp (u a b w : ℝ) (X : Path) : ℝ :=
  max ‖X a - X u‖ (max ‖X b - X u‖ ‖X w - X u‖)

public theorem measurable_endpointDisp (u a b w : ℝ) :
    Measurable (endpointDisp u a b w) :=
  ((ContinuousMap.measurable_eval a).sub (ContinuousMap.measurable_eval u)).norm.max
    (((ContinuousMap.measurable_eval b).sub (ContinuousMap.measurable_eval u)).norm.max
      ((ContinuousMap.measurable_eval w).sub (ContinuousMap.measurable_eval u)).norm)

private theorem endpointDisp_nonneg (u a b w : ℝ) (X : Path) :
    0 ≤ endpointDisp u a b w X := (norm_nonneg _).trans (le_max_left _ _)

private theorem measurable_slope (u a b w : ℝ) (x : Plane) :
    Measurable (slopeIntegral u a b w x) :=
  (Measurable.inner measurable_const ((ContinuousMap.measurable_eval u).sub
    (ContinuousMap.measurable_eval a))).add
      (Measurable.inner measurable_const ((ContinuousMap.measurable_eval w).sub
        (ContinuousMap.measurable_eval b)))

private theorem height_sampled_map {η : Mollifier} {d v t : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (ht : 0 < t) (hξ : IsWhiteNoise ⊤ ξ P) {χ : NoiseSpace ⊤ → Ω → ℝ}
    (hχ : IsWhiteNoise ⊤ χ P) :
    (heightSampledLaw η d v P ξ t).map Prod.snd = (heightSampledLaw η d v P χ t).map Prod.snd := by
  let ν := Measure.dirac ((0, 0) : Plane × Plane)
  have he := Foundations.sampledNoiseLaw η d v ⊤ hd hv (by simp) Ω P ξ hξ Ω P χ hχ
    (Set.Icc 1 (t - 1)) measurableSet_Icc 0 t ht ν inferInstance 1 measurable_const
  have hm (ψ : NoiseSpace ⊤ → Ω → ℝ) (hψ : IsWhiteNoise ⊤ ψ P) :
      Measurable (fun p : Ω × Path => ((fun h => ψ h p.1), p.2)) :=
    ((Measurable.of_eval fun _ => hψ.measurable_uncurry.of_uncurry_left).comp
      measurable_fst).prodMk measurable_snd
  have h := congrArg (Measure.map (Prod.snd : (NoiseSpace ⊤ → ℝ) × Path → Path)) he
  rw [Measure.map_map measurable_snd (hm ξ hξ), Measure.map_map measurable_snd (hm χ hχ)] at h
  rw [heightSampledLaw, heightSampledLaw, sampledLaw_eq_pathSampledLaw, sampledLaw_eq_pathSampledLaw]
  exact h

private theorem translate_regular (hξ : IsRegularWhiteNoise ⊤ ξ P) {g : ℝ → Plane}
    (hg : Measurable g) : IsRegularWhiteNoise ⊤ (translate g ξ) P := by
  obtain ⟨hm, he⟩ := (spaceTimeMaps ⊤ (by simp)).1 0 g hg
  exact (mapNoise_isWhiteNoise ⊤ ⊤ _ 1 hm (by norm_num) (by simpa using he)
    Ω P ξ hξ.toIsWhiteNoise).2.1 hξ

omit [IsProbabilityMeasure P] in
private theorem tilt_weight {η : Mollifier} {d v t u a b w : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (ht : 0 < t) (hu : 0 ≤ u) (hua : u < a) (hab : a ≤ b) (hbw : b < w) (hwt : w ≤ t)
    (hξ : IsWhiteNoise ⊤ ξ P) (x : Plane) (ω : Ω) :
    let I := Set.Icc (1 : ℝ) (t - 1) ∩ Set.Icc 0 t
    let V := fun X => ENNReal.ofReal (weight η d v ξ I X ω)
    let Z := fun X => slopeIntegral u a b w x X - ((a - u)⁻¹ + (w - b)⁻¹) * ‖x‖ ^ 2 / 2
    twoEndedMass η d v (translate (gradual u a b w x) ξ) 0 t 0 0 ω =
      ∫⁻ X, V X * ENNReal.ofReal (Real.exp (Z X)) ∂bridge 0 t 0 0 := by
  intro I V Z
  let g := gradual u a b w x
  have hI : MeasurableSet I := measurableSet_Icc.inter measurableSet_Icc
  have hb : Bornology.IsBounded I := (Metric.isBounded_Icc _ _).subset Set.inter_subset_left
  have hV : Measurable V := ENNReal.measurable_ofReal.comp
    (Foundations.Measurability.measurable_weight_path η hd hv (by simp) hξ.measurable_uncurry hI hb ω)
  have hZ : Measurable Z := (measurable_slope u a b w x).sub_const _
  have hsub : Measurable (fun X : Path => X - g) := (continuous_id.sub continuous_const).measurable
  have he (X : Path) :
      weight η d v (translate g ξ) I X ω = weight η d v ξ I (X - g) ω := by
    have H := (weightTransform η d v ⊤ hd hv (by simp) Ω ξ I hI hb (X - g) ω).1 0 g
    have ha : (X - g).shift 0 g = X := by
      ext r
      simp [Path.shift]
    rw [ha] at H
    have hpre : (fun ρ : ℝ => ρ - 0) ⁻¹' I = I := by
      ext r
      simp only [Set.mem_preimage, sub_zero]
    rw [hpre] at H
    exact H
  have hmass : twoEndedMass η d v (translate g ξ) 0 t 0 0 ω =
      ∫⁻ X, V (X - g) ∂bridge 0 t 0 0 := by
    rw [twoEndedMass, mass, Kernel.const_apply, lintegral_dirac]
    simp only [zero_add, ← he, V, I]
  rw [hmass, ← lintegral_map hV hsub, bridge_gradual_density ht hu hua hab hbw hwt]
  change (∫⁻ X, V X ∂(bridge 0 t 0 0).withDensity (fun X => ENNReal.ofReal (Real.exp (Z X)))) = _
  have hZm : Measurable (fun X => ENNReal.ofReal (Real.exp (Z X))) :=
    ENNReal.measurable_ofReal.comp hZ.exp
  rw [lintegral_withDensity_eq_lintegral_mul _ hZm hV]
  exact lintegral_congr fun X => show ENNReal.ofReal (Real.exp (Z X)) * V X = _ from mul_comm _ _

private theorem jensen_neg_sq {μ : Measure Path} [IsProbabilityMeasure μ] {Z : Path → ℝ}
    (hZ : Measurable Z) (hZ2 : Integrable (fun X => Z X ^ 2) μ) {δ : ℝ}
    (hexp : (∫⁻ X, ENNReal.ofReal (Real.exp (Z X)) ∂μ) = ENNReal.ofReal (Real.exp δ)) :
    max (-δ) 0 ^ 2 ≤ ∫ X, Z X ^ 2 ∂μ := by
  have hLp : MemLp Z 2 μ := (memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).2
    (by simpa only [Real.norm_eq_abs, sq_abs] using hZ2)
  have he : Integrable (fun X => Real.exp (Z X)) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hZ.exp.aestronglyMeasurable
      (.of_forall fun _ => (Real.exp_pos _).le)).1 (hexp.trans_ne ENNReal.ofReal_ne_top)
  have hexp' : ∫ X, Real.exp (Z X) ∂μ = Real.exp δ := by
    have h := ofReal_integral_eq_lintegral_ofReal he (.of_forall fun _ => (Real.exp_pos _).le)
    rw [hexp] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le)
      (Real.exp_pos δ).le).1 h
  have hJ := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
    (.of_forall fun _ => Set.mem_univ _) (hLp.integrable one_le_two) he
  rw [hexp'] at hJ
  have hmean := Real.exp_le_exp.1 hJ
  have hsq := ConvexOn.map_integral_le (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even (2 : ℕ)))
    ((continuous_id.pow 2).continuousOn) isClosed_univ (.of_forall fun _ => Set.mem_univ _)
    (hLp.integrable one_le_two) hZ2
  rcases le_or_gt 0 δ with hδ | hδ
  · rw [max_eq_right (neg_nonpos.mpr hδ), zero_pow (by decide)]
    exact integral_nonneg fun _ => sq_nonneg _
  · rw [max_eq_left (neg_nonneg.mpr hδ.le)]
    refine le_trans ?_ hsq
    calc
      (-δ) ^ 2 ≤ (-(∫ X, Z X ∂μ)) ^ 2 := by gcongr; exact neg_nonneg.mpr hδ.le
      _ = _ := neg_sq _

private theorem pathMass_eq_heightMass (η : Mollifier) (d v t : ℝ)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) :
    pathMass η d v ξ (Set.Icc 1 (t - 1)) 0 t (Kernel.const Ω (Measure.dirac (0, 0))) 1 =
      twoEndedMass η d v ξ 0 t 0 0 := by
  rw [← mass_eq_pathMass]
  funext ω
  rw [twoEndedMass, zero_add]

private theorem height_sampled_probability {η : Mollifier} {d v t : ℝ} (hd : 0 < d) (hv : 0 ≤ v)
    (ht : 2 ≤ t) (hξ : IsRegularWhiteNoise ⊤ ξ P) :
    IsProbabilityMeasure (heightSampledLaw η d v P ξ t) := by
  have ht2 : (0 : ℝ) + 2 ≤ t := by simpa only [zero_add] using ht
  have hmass := (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise 0 t ht2).1
  have hp : ∀ᵐ ω ∂P, pathMass η d v ξ (Set.Icc 1 (t - 1)) 0 t
      (Kernel.const Ω (Measure.dirac (0, 0))) 1 ω ≠ 0 ∧
      pathMass η d v ξ (Set.Icc 1 (t - 1)) 0 t (Kernel.const Ω (Measure.dirac (0, 0))) 1 ω ≠ ⊤ := by
    rw [pathMass_eq_heightMass]
    filter_upwards [hmass] with ω hω
    rw [hω]
    exact ⟨ne_of_gt (ENNReal.ofReal_pos.2 (Real.exp_pos _)), ENNReal.ofReal_ne_top⟩
  rw [heightSampledLaw, sampledLaw_eq_pathSampledLaw]
  exact ((pathMassMeasurability η d v ⊤ hd hv le_top Ω P ξ hξ 0 t (by linarith)
    _ measurableSet_Icc _ inferInstance 1 measurable_const).2 hp).1

private theorem tilted_negative_part {η : Mollifier} {d v t u a b w : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (ht : 2 ≤ t) (hu : 0 ≤ u) (hua : u < a)
    (hab : a ≤ b) (hbw : b < w) (hwt : w ≤ t) (hξ : IsRegularWhiteNoise ⊤ ξ P) (x : Plane) :
    let Z := fun X => slopeIntegral u a b w x X - ((a - u)⁻¹ + (w - b)⁻¹) * ‖x‖ ^ 2 / 2
    let F := fun (ψ : NoiseSpace ⊤ → Ω → ℝ) => twoEndedHeight η d v ψ 0 t 0 0
    let χ := translate (gradual u a b w x) ξ
    Integrable (fun p => Z p.2 ^ 2) (heightSampledLaw η d v P ξ t) →
    (∫ ω, max (F ξ ω - F χ ω) 0 ^ 2 ∂P) ≤
      ∫ p, Z p.2 ^ 2 ∂heightSampledLaw η d v P ξ t := by
  intro Z F χ hZint
  have ht0 : 0 < t := by linarith
  have ht2 : (0 : ℝ) + 2 ≤ t := by simpa only [zero_add] using ht
  let I := Set.Icc (1 : ℝ) (t - 1)
  let J := I ∩ Set.Icc 0 t
  let ν := Kernel.const Ω (Measure.dirac ((0, 0) : Plane × Plane))
  have hχ : IsWhiteNoise ⊤ χ P := translate_white (gradual u a b w x).continuous.measurable hξ.toIsWhiteNoise
  have hmass (ψ : NoiseSpace ⊤ → Ω → ℝ) (hψ : IsWhiteNoise ⊤ ψ P) :
      ∀ᵐ ω ∂P, twoEndedMass η d v ψ 0 t 0 0 ω = ENNReal.ofReal (Real.exp (F ψ ω)) := by
    filter_upwards [(Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ψ hψ 0 t ht2).1]
      with ω hω
    exact hω (0 : Plane) (0 : Plane)
  have hM : pathMass η d v ξ I 0 t ν 1 = twoEndedMass η d v ξ 0 t 0 0 := by
    exact pathMass_eq_heightMass η d v t ξ
  have hMpos : ∀ᵐ ω ∂P, pathMass η d v ξ I 0 t ν 1 ω ≠ 0 ∧
      pathMass η d v ξ I 0 t ν 1 ω ≠ ⊤ := by
    filter_upwards [hmass ξ hξ.toIsWhiteNoise] with ω hω
    rw [hM, hω]
    exact ⟨ne_of_gt (ENNReal.ofReal_pos.2 (Real.exp_pos _)), ENNReal.ofReal_ne_top⟩
  obtain ⟨K, hKp, hK, hLaw⟩ :=
    ((pathMassMeasurability η d v ⊤ hd hv le_top Ω P ξ hξ 0 t ht0 I measurableSet_Icc
      ν inferInstance 1 measurable_const).2 hMpos).2.2
  let _ := hKp
  have hLaw' : heightSampledLaw η d v P ξ t = P ⊗ₘ K := by
    rw [heightSampledLaw, sampledLaw_eq_pathSampledLaw]
    exact hLaw
  rw [hLaw'] at hZint ⊢
  rw [Measure.integral_compProd hZint]
  have hZae := ((Measure.integrable_compProd_iff hZint.aestronglyMeasurable).1 hZint).1
  have hZ : Measurable Z := (measurable_slope u a b w x).sub_const _
  have hE : Measurable (fun X => ENNReal.ofReal (Real.exp (Z X))) :=
    ENNReal.measurable_ofReal.comp hZ.exp
  have hJ : MeasurableSet J := measurableSet_Icc.inter measurableSet_Icc
  have hJb : Bornology.IsBounded J := (Metric.isBounded_Icc _ _).subset Set.inter_subset_left
  have hEnv : Integrable (fun ω => max (F ξ ω - F χ ω) 0 ^ 2) P := by
    have hf ψ (hψ : IsWhiteNoise ⊤ ψ P) : MemLp (F ψ) 2 P :=
      Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ψ hψ 0 t ht2 0 0 2 (by norm_num)
    have h := (hf ξ hξ.toIsWhiteNoise).sub (hf χ hχ)
    have h₂ : Integrable (fun ω => (F ξ ω - F χ ω) ^ 2) P :=
      (h.integrable_mul h).congr (.of_forall fun _ => (pow_two _).symm)
    have hm ψ (hψ : IsWhiteNoise ⊤ ψ P) : Measurable (F ψ) :=
      (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ψ hψ 0 t ht2).2.1 0 0
    refine h₂.mono' ((((hm ξ hξ.toIsWhiteNoise).sub (hm χ hχ)).max measurable_const).pow_const
      2).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases le_or_gt 0 (F ξ ω - F χ ω) with hl | hl
    · rw [max_eq_left hl]
    · rw [max_eq_right hl.le]
      simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (F ξ ω - F χ ω)
  refine integral_mono_ae hEnv hZint.integral_compProd ?_
  filter_upwards [hK, hmass ξ hξ.toIsWhiteNoise, hmass χ hχ, hZae] with ω hKω hω hω' hZω
  have htilt := tilt_weight (η := η) hd hv ht0 hu hua hab hbw hwt hξ.toIsWhiteNoise x ω
  have hν : (bridgeKernel 0 t ∘ₖ ν) ω = bridge 0 t 0 0 := by
    dsimp only [ν]
    rw [Kernel.comp_apply, Kernel.const_apply, Measure.dirac_bind (bridgeKernel 0 t).measurable,
      Foundations.Measurability.bridgeKernel_apply]
  have hV : Measurable (fun X => ENNReal.ofReal (weight η d v ξ J X ω)) :=
    ENNReal.measurable_ofReal.comp (Foundations.Measurability.measurable_weight_path η hd hv
      (by simp) hξ.toIsWhiteNoise.measurable_uncurry hJ hJb ω)
  have he : (∫⁻ X, ENNReal.ofReal (Real.exp (Z X)) ∂K ω) =
      ENNReal.ofReal (Real.exp (F χ ω - F ξ ω)) := by
    rw [hKω, hν]
    let c := (pathMass η d v ξ I 0 t ν 1 ω)⁻¹
    change (∫⁻ X, ENNReal.ofReal (Real.exp (Z X)) ∂(bridge 0 t 0 0).withDensity
      (fun X => c * (1 * ENNReal.ofReal (weight η d v ξ J X ω)))) = _
    simp only [one_mul]
    have hm : Measurable (fun X => c * ENNReal.ofReal (weight η d v ξ J X ω)) :=
      hV.const_mul c
    rw [lintegral_withDensity_eq_lintegral_mul _ hm hE]
    simp only [Pi.mul_apply]
    have htilt' : (∫⁻ X, ENNReal.ofReal (weight η d v ξ J X ω) *
        ENNReal.ofReal (Real.exp (Z X)) ∂bridge 0 t 0 0) = _ := htilt.symm
    simp_rw [mul_assoc]
    have hp : Measurable (fun X => ENNReal.ofReal (weight η d v ξ J X ω) *
        ENNReal.ofReal (Real.exp (Z X))) := hV.mul hE
    rw [lintegral_const_mul _ hp, htilt']
    dsimp only [c]
    rw [hM, hω, hω', Real.exp_sub]
    rw [ENNReal.ofReal_div_of_pos (Real.exp_pos _), ENNReal.div_eq_inv_mul]
  simpa only [neg_sub] using jensen_neg_sq hZ hZω he

private theorem slope_sq_le {u a b w L : ℝ} (hL : 0 < L)
    (ha : L ≤ a - u) (hb : L ≤ w - b) (x : Plane) (X : Path) :
    (slopeIntegral u a b w x X - ((a - u)⁻¹ + (w - b)⁻¹) * ‖x‖ ^ 2 / 2) ^ 2 ≤
      2 * (‖x‖ ^ 2 / L) ^ 2 + 18 * (‖x‖ / L) ^ 2 * endpointDisp u a b w X ^ 2 := by
  let R := endpointDisp u a b w X
  have hR : 0 ≤ R := endpointDisp_nonneg u a b w X
  have hi := inv_anti₀ hL ha
  have hj := inv_anti₀ hL hb
  have hi0 := inv_nonneg.mpr (hL.le.trans ha)
  have hj0 := inv_nonneg.mpr (hL.le.trans hb)
  have h1 : ‖X u - X a‖ ≤ R := by rw [norm_sub_rev]; exact le_max_left _ _
  have h2 : ‖X w - X b‖ ≤ 2 * R := by
    have hh : X w - X b = (X w - X u) + (X u - X b) := by abel
    rw [hh]
    have hW : ‖X w - X u‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hB : ‖X u - X b‖ ≤ R := by
      rw [norm_sub_rev]
      exact (le_max_left _ _).trans (le_max_right _ _)
    linarith only [norm_add_le (X w - X u) (X u - X b), hW, hB]
  have hI : |slopeIntegral u a b w x X| ≤ 3 * (‖x‖ / L) * R := by
    unfold slopeIntegral
    refine (abs_add_le ..).trans ?_
    have h := abs_real_inner_le_norm ((a - u)⁻¹ • x) (X u - X a)
    have h' := abs_real_inner_le_norm ((w - b)⁻¹ • x) (X w - X b)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hi0] at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hj0] at h'
    have hA := h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hi (norm_nonneg x))
      h1 (norm_nonneg _) (by positivity))
    have hB := h'.trans (mul_le_mul (mul_le_mul_of_nonneg_right hj (norm_nonneg x))
      h2 (norm_nonneg _) (by positivity))
    rw [div_eq_mul_inv]
    linarith only [hA, hB]
  let c := ((a - u)⁻¹ + (w - b)⁻¹) * ‖x‖ ^ 2 / 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hC : c ≤ ‖x‖ ^ 2 / L := by
    have h := mul_le_mul_of_nonneg_right (add_le_add hi hj) (sq_nonneg ‖x‖)
    dsimp only [c]
    rw [div_eq_mul_inv (‖x‖ ^ 2) L]
    linarith only [h]
  have hIsq := pow_le_pow_left₀ (abs_nonneg _) hI 2
  have hCsq := pow_le_pow_left₀ hc hC 2
  rw [sq_abs] at hIsq
  change (slopeIntegral u a b w x X - c) ^ 2 ≤ _
  nlinarith only [hIsq, hCsq, sq_nonneg (slopeIntegral u a b w x X + c)]

/-- Squared change of height, with the path displacement at the three ramp endpoints. -/
public theorem gradual_height_bound {η : Mollifier} {d v t u a b w L : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (ht : 2 ≤ t) (hu : 0 ≤ u) (hL : 0 < L)
    (ha : L ≤ a - u) (hab : a ≤ b) (hb : L ≤ w - b) (hwt : w ≤ t)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) (x : Plane)
    (hR : Integrable (fun p => endpointDisp u a b w p.2 ^ 2) (heightSampledLaw η d v P ξ t)) :
    (∫ ω, (twoEndedHeight η d v ξ 0 t 0 0 ω -
      twoEndedHeight η d v (translate (gradual u a b w x) ξ) 0 t 0 0 ω) ^ 2 ∂P) ≤
      4 * (‖x‖ ^ 2 / L) ^ 2 + 36 * (‖x‖ / L) ^ 2 *
        ∫ p, endpointDisp u a b w p.2 ^ 2 ∂heightSampledLaw η d v P ξ t := by
  let g := gradual u a b w x
  let χ := translate g ξ
  let F := fun (ψ : NoiseSpace ⊤ → Ω → ℝ) => twoEndedHeight η d v ψ 0 t 0 0
  have hg : Measurable (g : ℝ → Plane) := g.continuous.measurable
  have hχ := translate_regular hξ hg
  have hmap := height_sampled_map (η := η) hd hv (by linarith : 0 < t)
    hξ.toIsWhiteNoise hχ.toIsWhiteNoise
  let R : Path → ℝ := fun X => endpointDisp u a b w X ^ 2
  have hRm : Measurable R := (measurable_endpointDisp u a b w).pow_const 2
  have hR' : Integrable (R ∘ Prod.snd) (heightSampledLaw η d v P χ t) := by
    rw [← integrable_map_measure hRm.aestronglyMeasurable measurable_snd.aemeasurable, ← hmap]
    exact (integrable_map_measure hRm.aestronglyMeasurable measurable_snd.aemeasurable).2 hR
  have he : ∫ p, R p.2 ∂heightSampledLaw η d v P χ t =
      ∫ p, R p.2 ∂heightSampledLaw η d v P ξ t := by
    have hint {ψ : NoiseSpace ⊤ → Ω → ℝ} :
        ∫ p, R p.2 ∂heightSampledLaw η d v P ψ t =
          ∫ X, R X ∂(heightSampledLaw η d v P ψ t).map Prod.snd :=
      (integral_map measurable_snd.aemeasurable hRm.aestronglyMeasurable).symm
    rw [hint (ψ := χ), ← hmap, ← hint]
  have hua : u < a := by linarith
  have hbw : b < w := by linarith
  have hone (ψ : NoiseSpace ⊤ → Ω → ℝ) (hψ : IsRegularWhiteNoise ⊤ ψ P) (y : Plane)
      (hRψ : Integrable (fun p => R p.2) (heightSampledLaw η d v P ψ t)) :
      (∫ ω, max (F ψ ω - F (translate (gradual u a b w y) ψ) ω) 0 ^ 2 ∂P) ≤
        2 * (‖y‖ ^ 2 / L) ^ 2 + 18 * (‖y‖ / L) ^ 2 *
          ∫ p, R p.2 ∂heightSampledLaw η d v P ψ t := by
    let _ := height_sampled_probability (η := η) hd hv ht hψ
    let Z := fun X => slopeIntegral u a b w y X - ((a - u)⁻¹ + (w - b)⁻¹) * ‖y‖ ^ 2 / 2
    have hZ : Measurable Z := (measurable_slope u a b w y).sub_const _
    have hI : Integrable (fun p : Ω × Path =>
        2 * (‖y‖ ^ 2 / L) ^ 2 + 18 * (‖y‖ / L) ^ 2 * R p.2)
        (heightSampledLaw η d v P ψ t) :=
      (integrable_const _).add (hRψ.const_mul _)
    have hZI : Integrable (fun p : Ω × Path => Z p.2 ^ 2) (heightSampledLaw η d v P ψ t) :=
      hI.mono' ((hZ.comp measurable_snd).pow_const 2).aestronglyMeasurable
        (.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact slope_sq_le hL ha hb y p.2)
    refine (tilted_negative_part hd hv ht hu hua hab hbw hwt hψ y hZI).trans ?_
    have H := integral_mono hZI hI (fun p => slope_sq_le hL ha hb y p.2)
    rw [integral_add (integrable_const _) (hRψ.const_mul _), integral_const,
      probReal_univ, one_smul] at H
    simp only [integral_const_mul, mul_assoc] at H ⊢
    exact H
  have h₁ := hone ξ hξ x hR
  have h₂ := hone χ hχ (-x) hR'
  have hgneg : (gradual u a b w (-x) : ℝ → Plane) = -(g : ℝ → Plane) := by
    funext r
    simp only [gradual, ContinuousMap.coe_mk, Pi.neg_apply, g, smul_neg]
  rw [hgneg, show translate (-(g : ℝ → Plane)) χ = ξ from translate_inverse hg, norm_neg, he] at h₂
  have hF ψ (hψ : IsWhiteNoise ⊤ ψ P) : MemLp (F ψ) 2 P :=
    Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ψ hψ 0 t
      (by simpa only [zero_add] using ht) 0 0 2 (by norm_num)
  have hif := (hF ξ hξ.toIsWhiteNoise).sub (hF χ hχ.toIsWhiteNoise)
  have hpart {f g : Ω → ℝ} (h : MemLp (f - g) 2 P)
      (hm : Measurable (fun ω => f ω - g ω)) : Integrable (fun ω => max (f ω - g ω) 0 ^ 2) P := by
    have hsq : Integrable (fun ω => (f ω - g ω) ^ 2) P :=
      (h.integrable_mul h).congr (.of_forall fun _ => (pow_two _).symm)
    refine hsq.mono' ((hm.max measurable_const).pow_const 2).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases le_or_gt 0 (f ω - g ω) with hl | hl
    · rw [max_eq_left hl]
    · rw [max_eq_right hl.le]
      simpa only [zero_pow (by decide : 2 ≠ 0)] using sq_nonneg (f ω - g ω)
  have hm ψ (hψ : IsWhiteNoise ⊤ ψ P) : Measurable (F ψ) :=
    (Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ψ hψ 0 t
      (by simpa only [zero_add] using ht)).2.1 0 0
  have hdecomp : (∫ ω, (F ξ ω - F χ ω) ^ 2 ∂P) =
      (∫ ω, max (F ξ ω - F χ ω) 0 ^ 2 ∂P) + ∫ ω, max (F χ ω - F ξ ω) 0 ^ 2 ∂P := by
    rw [← integral_add (hpart hif ((hm ξ hξ.toIsWhiteNoise).sub (hm χ hχ.toIsWhiteNoise)))
      (hpart ((hF χ hχ.toIsWhiteNoise).sub (hF ξ hξ.toIsWhiteNoise))
        ((hm χ hχ.toIsWhiteNoise).sub (hm ξ hξ.toIsWhiteNoise)))]
    apply integral_congr_ae
    filter_upwards with ω
    rcases le_or_gt (F ξ ω) (F χ ω) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h.le), max_eq_right (sub_nonpos.mpr h.le)]
      ring
  change (∫ ω, (F ξ ω - F χ ω) ^ 2 ∂P) ≤ _
  rw [hdecomp]
  linarith only [h₁, h₂]

end KPZ.Grouping
