module

public import KPZ.Statements.SHF.Polymer
public import KPZ.Statements.SHF.Setting
import KPZ.Proofs.SHF.Scaling
import KPZ.Proofs.SHF.TheoremE.Scaling

/-!
# Theorem E(d) of the SHF paper: the polymer of a dilated flow, as a random measure on paths

Source: `paper-shf/sections/07-polymer.tex:126-128`. For `R > 0`:
* `shrinkPath R T h : C([R², T-R²], ℝ²) → C([1, T/R²-1], ℝ²)`, `X ↦ (u ↦ R⁻¹ X_{R² u})`;
* `isPolymerOf_dilate`: if `Pol` is a polymer of `dilate R Z₀` with `b = R²` at the time `T`, its
  image under `shrinkPath` is a polymer of `Z₀` with `b = 1` at the time `T/R²`;
* `flowRadius_dilate`: `𝔯` of `dilate R Z₀` at `(R², T)` is `R 𝔯` of `Z₀` at `(1, T/R²)`
  (Lemma 2.2, `scaling_partKernel`);
* `preimage_shrinkPath_exitEvent`, `preimage_shrinkPath_strictExitEvent`: the exit events of radius
  `r` pull back to those of radius `R r`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF.TheoremEProof

/-- The time change `u ↦ R² u` from `[1, T/R²-1]` to `[R², T-R²]` (projected). -/
public noncomputable def timeMap (R T : ℝ) (h : R ^ 2 ≤ T - R ^ 2) :
    C(Icc (1 : ℝ) (T / R ^ 2 - 1), Icc (R ^ 2) (T - R ^ 2)) :=
  ⟨fun u => projIcc (R ^ 2) (T - R ^ 2) h (R ^ 2 * u),
    continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)⟩

/-- `X ↦ (u ↦ R⁻¹ X_{R² u})`. -/
public noncomputable def shrinkPath (R T : ℝ) (h : R ^ 2 ≤ T - R ^ 2)
    (X : PathOn (R ^ 2) (T - R ^ 2)) : PathOn 1 (T / R ^ 2 - 1) :=
  R⁻¹ • X.comp (timeMap R T h)

public theorem continuous_shrinkPath (R T : ℝ) (h : R ^ 2 ≤ T - R ^ 2) :
    Continuous (shrinkPath R T h) :=
  (continuous_const_smul _).comp (ContinuousMap.continuous_precomp _)

/-- The scaled projection: `R² projIcc_{[1,T/R²-1]}(u) = projIcc_{[R²,T-R²]}(R² u)`. -/
theorem mul_projIcc {R T : ℝ} (hR : 0 < R) (h : R ^ 2 ≤ T - R ^ 2) (h' : 1 ≤ T / R ^ 2 - 1)
    (u : ℝ) :
    R ^ 2 * (projIcc 1 (T / R ^ 2 - 1) h' u : ℝ) = projIcc (R ^ 2) (T - R ^ 2) h (R ^ 2 * u) := by
  have hR2 : 0 < R ^ 2 := by positivity
  rw [coe_projIcc, coe_projIcc, mul_max_of_nonneg _ _ hR2.le, mul_min_of_nonneg _ _ hR2.le,
    mul_one, mul_sub, mul_div_cancel₀ _ hR2.ne', mul_one]

/-- The positions of the shrunk path. -/
public theorem evalPath_shrinkPath {R T : ℝ} (hR : 0 < R) (h : R ^ 2 ≤ T - R ^ 2)
    (h' : 1 ≤ T / R ^ 2 - 1) (X : PathOn (R ^ 2) (T - R ^ 2)) (u : ℝ) :
    evalPath h' (shrinkPath R T h X) u = R⁻¹ • evalPath h X (R ^ 2 * u) := by
  simp only [evalPath, shrinkPath, ContinuousMap.smul_apply, ContinuousMap.comp_apply, timeMap,
    ContinuousMap.coe_mk]
  rw [mul_projIcc hR h h', projIcc_val]

/-- A time of `[R², T-R²]` is the image of a time of `[1, T/R²-1]`. -/
theorem exists_timeMap_eq {R T : ℝ} (hR : 0 < R) (h : R ^ 2 ≤ T - R ^ 2)
    (s : Icc (R ^ 2) (T - R ^ 2)) : ∃ u, timeMap R T h u = s := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hs := s.2
  refine ⟨⟨s / R ^ 2, ?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ hR2]
    linarith [hs.1]
  · rw [div_le_iff₀ hR2, sub_mul, div_mul_cancel₀ _ hR2.ne']
    linarith [hs.2]
  · simp only [timeMap, ContinuousMap.coe_mk]
    rw [mul_div_cancel₀ _ hR2.ne', projIcc_val]

/-- The exit events (`≥`) pull back to those of radius `R r`. -/
public theorem preimage_shrinkPath_exitEvent {R T : ℝ} (hR : 0 < R) (h : R ^ 2 ≤ T - R ^ 2)
    (r : ℝ) :
    shrinkPath R T h ⁻¹' exitEvent r = exitEvent (R * r) := by
  ext X
  simp only [mem_preimage, exitEvent, mem_ofPred_eq, shrinkPath, ContinuousMap.smul_apply,
    ContinuousMap.comp_apply, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨timeMap R T h u, ?_⟩
    rw [← le_inv_mul_iff₀ hR]
    linarith
  · rintro ⟨s, hs⟩
    obtain ⟨u, rfl⟩ := exists_timeMap_eq hR h s
    exact ⟨u, by rwa [le_inv_mul_iff₀ hR]⟩

/-- The exit events (`>`) pull back to those of radius `R r`. -/
public theorem preimage_shrinkPath_strictExitEvent {R T : ℝ} (hR : 0 < R)
    (h : R ^ 2 ≤ T - R ^ 2) (r : ℝ) :
    shrinkPath R T h ⁻¹' strictExitEvent r = strictExitEvent (R * r) := by
  ext X
  simp only [mem_preimage, strictExitEvent, mem_ofPred_eq, shrinkPath, ContinuousMap.smul_apply,
    ContinuousMap.comp_apply, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨timeMap R T h u, by rwa [← lt_inv_mul_iff₀ hR]⟩
  · rintro ⟨s, hs⟩
    obtain ⟨u, rfl⟩ := exists_timeMap_eq hR h s
    exact ⟨u, by rwa [lt_inv_mul_iff₀ hR]⟩

/-- The image of a random probability measure under `shrinkPath`. -/
@[expose] public noncomputable def shrinkPolymer {Ω : Type*} (R T : ℝ) (h : R ^ 2 ≤ T - R ^ 2)
    (Pol : Ω → ProbabilityMeasure (PathOn (R ^ 2) (T - R ^ 2))) (ω : Ω) :
    ProbabilityMeasure (PathOn 1 (T / R ^ 2 - 1)) :=
  (Pol ω).map (shrinkPath R T h)

public theorem coe_shrinkPolymer {Ω : Type*} (R T : ℝ) (h : R ^ 2 ≤ T - R ^ 2)
    (Pol : Ω → ProbabilityMeasure (PathOn (R ^ 2) (T - R ^ 2))) (ω : Ω) :
    (shrinkPolymer R T h Pol ω : Measure (PathOn 1 (T / R ^ 2 - 1))) =
      (Pol ω : Measure (PathOn (R ^ 2) (T - R ^ 2))).map (shrinkPath R T h) := rfl

/-- Eventually as `ς → 0+`, the gaps fit between the times. -/
theorem eventually_gaps {m : ℕ} {t' : Fin (m + 2) → ℝ} (ht' : StrictMono t') :
    ∀ᶠ ς in 𝓝[>] (0 : ℝ), ∀ i : Fin (m + 1),
      (if i = 0 then t' 0 else t' i.castSucc + ς) < t' i.succ := by
  refine eventually_all.2 fun i => ?_
  have hgap : t' i.castSucc < t' i.succ := ht' Fin.castSucc_lt_succ
  by_cases hi : i = 0
  · subst hi
    exact Eventually.of_forall fun _ => by simpa using hgap
  · simp only [hi, ↓reduceIte]
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 hgap))] with ς hς
    simp only [mem_Iio] at hς
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The polymer of a dilated flow** (`07-polymer.tex:126-128`). -/
public theorem isPolymerOf_dilate {Z₀ : Flow Ω} (hZ : IsRandomFlow Z₀) {R : ℝ} (hR : 0 < R)
    {T : ℝ} (h : R ^ 2 ≤ T - R ^ 2) (h' : 1 ≤ T / R ^ 2 - 1)
    {Pol : Ω → ProbabilityMeasure (PathOn (R ^ 2) (T - R ^ 2))}
    (hPol : IsPolymerOf P (dilate R Z₀) (R ^ 2) T h Pol) :
    IsPolymerOf P Z₀ 1 (T / R ^ 2) h' (shrinkPolymer R T h Pol) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hS := continuous_shrinkPath R T h
  refine ⟨?_, fun m t' ht' ht0 htl ψ => ?_⟩
  · unfold shrinkPolymer ProbabilityMeasure.map
    exact Measurable.subtype_mk ((Measure.measurable_map _ hS.measurable).comp
      (measurable_subtype_coe.comp hPol.1))
  set ψ' : (Fin (m + 2) → Plane) →ᵇ ℝ :=
    ψ.compContinuous ⟨fun x => R⁻¹ • x, continuous_const_smul _⟩ with hψ'
  have hcoe : (⇑ψ' : (Fin (m + 2) → Plane) → ℝ) = fun x => ψ (R⁻¹ • x) := rfl
  have htmono : StrictMono fun i => R ^ 2 * t' i := fun a b hab => mul_lt_mul_of_pos_left (ht' hab) hR2
  have ht0' : (fun i => R ^ 2 * t' i) 0 = R ^ 2 := by simp [ht0]
  have htl' : (fun i => R ^ 2 * t' i) (Fin.last (m + 1)) = T - R ^ 2 := by
    simp only [htl]
    field_simp
  have hP := hPol.2 m _ htmono ht0' htl' ψ'
  -- the limits agree
  have hlim : (fun ω => ∫ X, ψ' (fun i => evalPath h X (R ^ 2 * t' i)) ∂(Pol ω : Measure _)) =
      fun ω => ∫ X, ψ (fun i => evalPath h' X (t' i)) ∂(shrinkPolymer R T h Pol ω : Measure _) := by
    funext ω
    have hcont : Continuous fun X : PathOn 1 (T / R ^ 2 - 1) => ψ (fun i => evalPath h' X (t' i)) :=
      ψ.continuous.comp (continuous_pi fun i => continuous_eval_const _)
    rw [shrinkPolymer, ProbabilityMeasure.toMeasure_map,
      integral_map hS.measurable.aemeasurable hcont.aestronglyMeasurable]
    congr 1
    funext X
    rw [hcoe]
    simp only
    congr 1
    funext i
    rw [evalPath_shrinkPath hR h h', Pi.smul_apply]
  rw [hlim] at hP
  intro ε hε
  have hPε := hP ε hε
  have hmul : Tendsto (fun ς : ℝ => R ^ 2 * ς) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun ς : ℝ => R ^ 2 * ς) (𝓝 0) (𝓝 (R ^ 2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun ς hς => mul_pos hR2 hς
  refine (hPε.comp hmul).congr' ?_
  filter_upwards [eventually_gaps ht'] with ς hς
  simp only [Function.comp_apply]
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  have hlt : ∀ i : Fin (m + 1),
      (if i = 0 then t' 0 else t' i.castSucc + R ^ 2 * ς / R ^ 2) < t' i.succ := by
    simpa only [mul_div_cancel_left₀ ς hR2.ne'] using hς
  have := gapRatio_dilate hZ hR t' hlt ψ ω
  rw [mul_div_cancel_left₀ ς hR2.ne'] at this
  rw [hcoe, this]

/-- **`𝔯` of a dilated flow** (`07-polymer.tex:128`, (e.dict.theta)). -/
public theorem flowRadius_dilate {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Z₀ : Flow Ω)
    {R : ℝ} (hR : 0 < R) {T : ℝ} (hT : 2 * R ^ 2 < T) :
    flowRadius P (dilate R Z₀) (R ^ 2) T = R * flowRadius P Z₀ 1 (T / R ^ 2) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have hg : flowGain (dilate R Z₀) (R ^ 2) 0 T 0 0 = flowGain Z₀ 1 0 (T / R ^ 2) 0 0 := by
    funext ω
    have := (scaling_partKernel Ω Z₀ R 1 0 (T / R ^ 2) 0 0 ω hR one_pos).2
    rw [mul_one, mul_zero, mul_div_cancel₀ _ hR2.ne', smul_zero] at this
    exact this.symm
  have hT' : 2 * 1 < T / R ^ 2 := by
    rw [lt_div_iff₀ hR2]
    linarith
  have hsize : flowSize P (dilate R Z₀) (R ^ 2) T = flowSize P Z₀ 1 (T / R ^ 2) := by
    simp only [flowSize, hT, hT', ↓reduceIte, hg]
  rw [flowRadius, flowRadius, hsize,
    show T * flowSize P Z₀ 1 (T / R ^ 2) = R ^ 2 * (T / R ^ 2 * flowSize P Z₀ 1 (T / R ^ 2)) by
      field_simp,
    Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]

end KPZ.SHF.TheoremEProof
