module

public import SigmaModel.Statements.Field.Anchor
public import SigmaModel.Proofs.Bg.Laws.Tower.Tower
public import SigmaModel.Proofs.Bg.Laws.Kernel.Markov
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The anchor is nonzero almost surely (L487–L495, L8181)

The time-zero marginal proof is adapted from this repository's
earlier development.
-/

public section

open MeasureTheory
open scoped NNReal Pointwise

namespace SigmaModel
namespace FieldAnchor

/-- The law of the spins at time zero. -/
theorem map_time_zero {n R : ℕ} [NeZero R] {β : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : ℝ≥0 → Ω → Config (Site R R) n}
    (hq : IsLangevin β R P q) (hn : 0 < n) :
    P.map (q 0) = torusLaw β R R n := by
  have := isProbabilityMeasure_torusLaw hn β R R
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  let F : C(Config (Site R R) n, ℂ) := ⟨fun x => (f x : ℂ), by fun_prop⟩
  have h := hq.law [(0, F)]
  have hh : heat (torusLaw β R R n) ((0 : ℝ≥0) : ℝ) = 1 := by simp [heat, graphHeat]
  have hr : (iterHeat (torusLaw β R R n) [(0, F)] : FunL2 (torusLaw β R R n))
      =ᵐ[torusLaw β R R n] fun x => (f x : ℂ) := by
    simp only [iterHeat, hh, one_apply_eq_self]
    have a1 := Lp.coeFn_lpSMul (𝕜 := ℂ) (p := ⊤) (q := 2) (r := 2)
      (ContinuousMap.toLp (E := ℂ) ⊤ (torusLaw β R R n) ℂ F)
      (ContinuousMap.toLp (E := ℂ) 2 (torusLaw β R R n) ℂ 1)
    filter_upwards [a1, ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) (torusLaw β R R n) F,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (torusLaw β R R n)
        (1 : C(Config (Site R R) n, ℂ))] with x h1 h2 h3
    rw [h1, Pi.smul_apply', h2, h3]
    simp [F]
  rw [integral_congr_ae hr] at h
  simp only [pathProd, mul_one] at h
  have h' : ∫ o, ((f (q 0 o) : ℝ) : ℂ) ∂P =
      ∫ x, ((f x : ℝ) : ℂ) ∂torusLaw β R R n := h
  rw [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at h'
  rw [integral_map (hq.measurable 0).aemeasurable f.continuous.aestronglyMeasurable]
  exact h'

private theorem measurable_rescaled_site (R : ℕ) (r : ℝ) :
    Measurable (rescaledSite R r) := by
  have hf (i : Fin 2) : Measurable fun x : E2 => ((⌊r * x i⌋ : ℤ) : ZMod R) :=
    (measurable_of_countable fun k : ℤ => (k : ZMod R)).comp
      (Int.measurable_floor.comp (by fun_prop))
  exact (hf 0).prodMk (hf 1)

private noncomputable def cellProfile (R : ℕ) (r : ℝ) (h : E2 → ℝ) (s : Site R R) :
    E2 → ℝ :=
  (rescaledSite R r ⁻¹' {s}).indicator h

private theorem integrable_cellProfile {R : ℕ} [NeZero R] {r : ℝ} {h : E2 → ℝ}
    (hh : IsAnchorWeight h) (s : Site R R) : Integrable (cellProfile R r h s) := by
  have hi : Integrable h := by
    by_contra hni
    have hz := integral_undef hni
    rw [hh.integral] at hz
    exact one_ne_zero hz
  exact hi.indicator ((measurableSet_singleton s).preimage (measurable_rescaled_site R r))

private noncomputable def cellWeight (R : ℕ) (r : ℝ) (h : E2 → ℝ) (s : Site R R) : ℝ :=
  ∫ x, cellProfile R r h s x

private theorem cellWeight_nonneg {R : ℕ} {r : ℝ} {h : E2 → ℝ}
    (hh : IsAnchorWeight h) (s : Site R R) : 0 ≤ cellWeight R r h s :=
  integral_nonneg (Set.indicator_nonneg (fun x _ => hh.nonneg x))

private theorem cellWeight_sum {R : ℕ} [NeZero R] {r : ℝ} {h : E2 → ℝ}
    (hh : IsAnchorWeight h) : ∑ s : Site R R, cellWeight R r h s = 1 := by
  unfold cellWeight
  rw [← integral_finsetSum _ (fun s _ => integrable_cellProfile hh s), ← hh.integral]
  congr 1
  funext x
  rw [Finset.sum_eq_single (rescaledSite R r x)]
  · exact Set.indicator_of_mem (by rfl) h
  · intro s _ hs
    exact Set.indicator_of_notMem (show x ∉ rescaledSite R r ⁻¹' {s} from hs.symm) h
  · simp

private theorem config_anchor_eq_sum {n R : ℕ} [NeZero R] {β r B : ℝ} {h : E2 → ℝ}
    (hh : IsAnchorWeight h) (q : Config (Site R R) n) :
    anchor β r B h (fun _ => q) =
      ∑ s : Site R R, cellWeight R r h s • (√(β / mobilityScale n β B) • (q s : Amb n)) := by
  unfold anchor rescaledField cellWeight
  simp_rw [← integral_smul_const]
  rw [← integral_finsetSum _ (fun s _ => (integrable_cellProfile hh s).smul_const _)]
  congr 1
  funext x
  rw [Finset.sum_eq_single (rescaledSite R r x)]
  · rw [cellProfile, Set.indicator_of_mem (by rfl)]
  · intro s _ hs
    rw [cellProfile, Set.indicator_of_notMem (show x ∉ rescaledSite R r ⁻¹' {s} from hs.symm),
      zero_smul]
  · simp

/-- The anchor at time zero is continuous as a function of the spin configuration. -/
theorem continuous_config_anchor {n R : ℕ} [NeZero R] {β r B : ℝ} {h : E2 → ℝ}
    (hh : IsAnchorWeight h) :
    Continuous fun q : Config (Site R R) n => anchor β r B h (fun _ => q) := by
  simp_rw [config_anchor_eq_sum hh]
  fun_prop

/-- Simultaneous spin rotations rotate the anchor by the same isometry. -/
theorem config_anchor_rot {n R : ℕ} [NeZero R] {β r B : ℝ} {h : E2 → ℝ}
    (hh : IsAnchorWeight h) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site R R) n) :
    anchor β r B h (fun _ => rotConfig g q) = g (anchor β r B h (fun _ => q)) := by
  simp only [config_anchor_eq_sum hh, map_sum, map_smul, rotConfig, rotSpin]

private theorem sphUnif_singleton {n : ℕ} (hn : 1 < n) (v : Sph n) :
    sphUnif n {v} = 0 := by
  let L : Submodule ℝ (Amb n) := Submodule.span ℝ {(v : Amb n)}
  have hL : L ≠ ⊤ := by
    have hdim : Module.finrank ℝ L ≤ 1 := by
      simpa [L] using finrank_span_le_card (R := ℝ) ({(v : Amb n)} : Set (Amb n))
    intro htop
    rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hdim
    exact (not_le.mpr hn) hdim
  have hcone : (volume : Measure (Amb n))
      (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' ({v} : Set (Sph n)))) = 0 := by
    apply measure_mono_null _ (Measure.addHaar_submodule volume L hL)
    rintro _ ⟨a, _, _, ⟨w, hw, rfl⟩, rfl⟩
    obtain rfl : w = v := hw
    exact L.smul_mem a (Submodule.subset_span (Set.mem_singleton _))
  rw [sphUnif, normalize, Measure.smul_apply,
    Measure.toSphere_apply' _ (measurableSet_singleton v), hcone, mul_zero, smul_zero]

private theorem singleton_anchor_injective {n R : ℕ} [NeZero R]
    {β r B : ℝ} {h : E2 → ℝ} (hh : IsAnchorWeight h) {s : Site R R}
    (hw : cellWeight R r h s ≠ 0) (hc : √(β / mobilityScale n β B) ≠ 0)
    (η : Config (Site R R) n) :
    Function.Injective (fun q : Config ({s} : Finset (Site R R)) n =>
      anchor β r B h (fun _ => glue {s} q η)) := by
  intro q q' heq
  simp only [config_anchor_eq_sum hh] at heq
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ s)] at heq
  have hrest : (∑ i ∈ Finset.univ.erase s,
      cellWeight R r h i • (√(β / mobilityScale n β B) • (glue {s} q η i : Amb n))) =
      ∑ i ∈ Finset.univ.erase s,
        cellWeight R r h i • (√(β / mobilityScale n β B) • (glue {s} q' η i : Amb n)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ∉ ({s} : Finset (Site R R)) := by simpa using (Finset.mem_erase.mp hi).1
    simp only [glue_of_notMem _ _ hne]
  rw [hrest] at heq
  have hs := Subtype.val_injective
    (smul_right_injective (Amb n) hc (smul_right_injective (Amb n) hw (add_left_cancel heq)))
  rw [glue_of_mem q η (Finset.mem_singleton_self s),
    glue_of_mem q' η (Finset.mem_singleton_self s)] at hs
  funext i
  have hi : i = ⟨s, Finset.mem_singleton_self s⟩ :=
    Subtype.ext (Finset.mem_singleton.mp i.property)
  rw [hi]
  exact hs

private theorem condUpdate_singleton_anchor_null {n R : ℕ} [NeZero R] (hn : 1 < n)
    {β r B : ℝ} {h : E2 → ℝ} (hh : IsAnchorWeight h) {s : Site R R}
    (hw : cellWeight R r h s ≠ 0) (hc : √(β / mobilityScale n β B) ≠ 0)
    (η : Config (Site R R) n) :
    Bg.condUpdate β {s} η {q | anchor β r B h (fun _ => q) = (0 : Amb n)} = 0 := by
  rw [Bg.condUpdate, Measure.map_apply (continuous_glue {s} η).measurable
    (measurableSet_eq_fun (continuous_config_anchor hh).measurable measurable_const)]
  let U : Set (Config ({s} : Finset (Site R R)) n) :=
    {q | anchor β r B h (fun _ => glue {s} q η) = 0}
  change condLaw β {s} η U = 0
  have hac : condLaw β {s} η ≪ productUnif ({s} : Finset (Site R R)) n := by
    unfold condLaw normalize
    exact Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  apply hac
  by_cases hU : U.Nonempty
  · obtain ⟨q, hq⟩ := hU
    let i : ({s} : Finset (Site R R)) := ⟨s, Finset.mem_singleton_self s⟩
    have := isProbabilityMeasure_sphUnif (show 0 < n by omega)
    refine measure_mono_null (t := Function.eval i ⁻¹' {q i}) ?_ ?_
    · intro q' hq'
      change anchor β r B h (fun _ => glue {s} q' η) = 0 at hq'
      change anchor β r B h (fun _ => glue {s} q η) = 0 at hq
      have hqq' := singleton_anchor_injective hh hw hc η (hq'.trans hq.symm)
      simp [hqq']
    · exact Measure.pi_eval_preimage_null (fun _ => sphUnif n) (sphUnif_singleton hn (q i))
  · rw [Set.not_nonempty_iff_eq_empty.mp hU, measure_empty]

private theorem torus_anchor_nonzero {n R : ℕ} [NeZero R] (hn : 1 < n) {β r B : ℝ}
    {h : E2 → ℝ} (hh : IsAnchorWeight h) (hc : √(β / mobilityScale n β B) ≠ 0) :
    ∀ᵐ q : Config (Site R R) n ∂torusLaw β R R n, anchor β r B h (fun _ => q) ≠ 0 := by
  obtain ⟨s, hs⟩ : ∃ s : Site R R, 0 < cellWeight R r h s := by
    by_contra! hz
    have hzero (s : Site R R) : cellWeight R r h s = 0 :=
      le_antisymm (hz s) (cellWeight_nonneg hh s)
    simpa [hzero] using cellWeight_sum (R := R) (r := r) hh
  have hn0 : 0 < n := by omega
  obtain ⟨κ, -, hκ⟩ := Bg.CondUpdateKernel.proof n R R hn0 β {s}
  have hm : Measurable (Bg.condUpdate β {s} : Config (Site R R) n → _) := by
    rw [← funext hκ]
    exact κ.measurable
  let Z : Set (Config (Site R R) n) := {q | anchor β r B h (fun _ => q) = 0}
  have hZ : MeasurableSet Z :=
    measurableSet_eq_fun (continuous_config_anchor hh).measurable measurable_const
  rw [ae_iff]
  simp only [not_not]
  change torusLaw β R R n Z = 0
  rw [← (Bg.TorusDisintegration.proof n hn0 β R R).2 {s}, Measure.bind_apply hZ hm.aemeasurable]
  simp_rw [show ∀ η, Bg.condUpdate β {s} η Z = 0 from
    condUpdate_singleton_anchor_null hn hh hs.ne' hc, lintegral_zero]

end FieldAnchor

theorem FieldAnchorNonzero.proof : FieldAnchorNonzero.Stmt := by
  intro n hn h hh β R _ r B _ hrem Ω _ P _ q hq
  have hπ : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hβ : 0 < β := hπ.trans_le hrem.2.1
  have hB : 0 < B := hπ.trans_le hrem.2.2.1
  have hθ : 0 < mobilityScale n β B := Real.rpow_pos_of_pos (div_pos hB hβ) _
  have hc : √(β / mobilityScale n β B) ≠ 0 := (Real.sqrt_pos.2 (div_pos hβ hθ)).ne'
  have hA : (fun o => anchor β r B h (fun t => q t o)) =
      fun o => anchor β r B h (fun _ => q 0 o) := by
    funext o
    simp [anchor, rescaledField]
  have hm : Measurable fun o => anchor β r B h (fun t => q t o) := by
    rw [hA]
    exact (FieldAnchor.continuous_config_anchor hh).measurable.comp (hq.measurable 0)
  refine ⟨hm, (hm.norm.inv).smul hm, ?_⟩
  have hne := FieldAnchor.torus_anchor_nonzero (R := R) (r := r) (show 1 < n by omega) hh hc
  rw [← FieldAnchor.map_time_zero hq (show 0 < n by omega)] at hne
  have hZ : MeasurableSet {x : Config (Site R R) n | anchor β r B h (fun _ => x) ≠ 0} :=
    (measurableSet_eq_fun (FieldAnchor.continuous_config_anchor hh).measurable
      (measurable_const (a := (0 : Amb n)))).compl
  filter_upwards [(ae_map_iff (hq.measurable 0).aemeasurable hZ).mp hne] with o ho
  rw [congrFun hA o]
  exact ho

end SigmaModel
