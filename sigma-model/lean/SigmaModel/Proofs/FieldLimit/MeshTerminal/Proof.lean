module

public import SigmaModel.Statements.FieldLimit.Mesh
public import SigmaModel.Proofs.FieldLimit.MeshTerminal.MeshIntegral

/-! # FieldMeshTerminal (L8186–L8191)

The separate stopped mesh sums are adapted, centered, and converge to the
endpoint minus the integrated signed generator.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace SigmaModel

namespace MeshTerminal

open Bg

noncomputable section

variable {n R d : ℕ} [NeZero R] {Ω : Type} [mΩ : MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {β θ T : ℝ} {q : ℝ≥0 → Ω → Config (Site R R) n}
variable (hq : IsLangevin β R P q) (hθ : 0 ≤ θ) (hT : 0 ≤ T)

local notation "State" => Config (Site R R) n
local notation "Ambient" => Site R R → Amb n
local notation "Smooth" => ContDiff ℝ (⊤ : ℕ∞)
local notation "F" => fieldMeshFiltration q hq.measurable θ T hθ hT

omit [IsProbabilityMeasure P] in
private theorem sample_measurable (G : ℝ × Ambient → ℝ) (hG : Continuous G)
    (s : ℝ) (m k : ℕ) (hs : s ≤ fieldMeshTime T m k) :
    @Measurable Ω ℝ (F m k) _ (fun o => G (s, ambient (q ((θ * s).toNNReal) o))) := by
  have hq' : @Measurable Ω State (F m k) _ (q ((θ * s).toNNReal)) := by
    apply measurable_iff_comap_le.mpr
    change MeasurableSpace.comap (q ((θ * s).toNNReal)) inferInstance ≤
      ⨆ u : ℝ≥0, ⨆ (_ : u ≤ (θ * fieldMeshTime T m k).toNNReal),
        MeasurableSpace.comap (q u) inferInstance
    exact le_iSup_of_le _ (le_iSup_of_le
      (Real.toNNReal_mono (mul_le_mul_of_nonneg_left hs hθ)) le_rfl)
  exact hG.measurable.comp (measurable_const.prodMk (ambient_continuous.measurable.comp hq'))

private theorem norm_le_sum_abs (v : Amb d) : ‖v‖ ≤ ∑ i, |v i| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  exact ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, by
    simpa only [Real.norm_eq_abs] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun i => |v i|) fun _ _ => abs_nonneg _)⟩

private theorem scalar_centered {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ)
    (hm : m₁ ≤ m₂) {Y : Ω → ℝ} (hy : @Measurable Ω ℝ m₂ _ Y)
    (hi : Integrable Y P) {B : ℝ} (hB : ∀ o, |Y o| ≤ B) :
    @Measurable Ω ℝ m₂ _ (fun o => Y o - condExp m₁ P Y o) ∧
      (condExp m₁ P (fun o => Y o - condExp m₁ P Y o) =ᵐ[P] 0) ∧
      ∀ᵐ o ∂P, |Y o - condExp m₁ P Y o| ≤ 2 * B := by
  have hc : StronglyMeasurable[m₁] (condExp m₁ P Y) := stronglyMeasurable_condExp
  refine ⟨hy.sub (hc.measurable.mono hm le_rfl), ?_, ?_⟩
  · have he := condExp_sub hi (integrable_condExp (m := m₁) (f := Y)) m₁
    rw [condExp_of_stronglyMeasurable hm₁ hc integrable_condExp, sub_self] at he
    exact he
  · filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := m₁) (μ := P)
      (.of_forall hB)] with o ho
    have hh := abs_sub_le (Y o) 0 (condExp m₁ P Y o)
    simp only [sub_zero, zero_sub, abs_neg] at hh
    linarith [hB o]

/-- A scalar stopped test and its drift on the finite window. -/
private structure ScalarWindow (β θ T : ℝ) (n R : ℕ) [NeZero R] where
  V : (Site R R → Amb n) → ℝ
  G : ℝ × (Site R R → Amb n) → ℝ
  τ : ℝ
  smoothV : Smooth V
  smoothG : Smooth G
  energy : ∀ x : Config (Site R R) n, V (ambient x) = torusEnergy β x
  stop_mem : τ ∈ Icc 0 T

private def ScalarWindow.z (W : ScalarWindow β θ T n R)
    (q : ℝ≥0 → Ω → Config (Site R R) n) (t : ℝ) (o : Ω) : ℝ :=
  W.G (min t W.τ, ambient (q ((θ * min t W.τ).toNNReal) o))

private def ScalarWindow.D (W : ScalarWindow β θ T n R)
    (q : ℝ≥0 → Ω → Config (Site R R) n) (t : ℝ) (o : Ω) : ℝ :=
  let v := ambient (q ((θ * t).toNNReal) o)
  fderiv ℝ (fun s => W.G (s, v)) t 1 +
    θ * spinDiffusionGen W.V (fun w => W.G (t, w)) v

private def ScalarWindow.raw (W : ScalarWindow β θ T n R)
    (q : ℝ≥0 → Ω → Config (Site R R) n) (m : ℕ) (k : Fin (m + 1)) (o : Ω) : ℝ :=
  ScalarWindow.z W q (fieldMeshTime T m (k.val + 1)) o -
    ScalarWindow.z W q (fieldMeshTime T m k.val) o


omit [IsProbabilityMeasure P] in
private theorem scalar_z_measurable (W : ScalarWindow β θ T n R) (m k j : ℕ) (hj : j ≤ k) :
    @Measurable Ω ℝ (F m k) _ (ScalarWindow.z W q (fieldMeshTime T m j)) :=
  sample_measurable hq hθ hT W.G W.smoothG.continuous _ m k
    ((min_le_left _ _).trans (meshTime_mono hT m hj))

omit mΩ in
include hT in
private theorem scalar_raw_bound (W : ScalarWindow β θ T n R) :
    ∃ B : ℝ, ∀ (m : ℕ) (k : Fin (m + 1)) (o : Ω), |ScalarWindow.raw W q m k o| ≤ B := by
  have hG : Continuous (fun p : ℝ × State => W.G (p.1, ambient p.2)) :=
    W.smoothG.continuous.comp (continuous_id.prodMap ambient_continuous)
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := 0) (b := T)).prod
    (isCompact_univ (X := State))).exists_bound_of_continuousOn hG.continuousOn
  refine ⟨2 * B, fun m k o => ?_⟩
  have hb (j : ℕ) : |ScalarWindow.z W q (fieldMeshTime T m j) o| ≤ B := by
    simpa only [Real.norm_eq_abs, ScalarWindow.z, stoppedTime] using
      hB (stoppedTime T W.τ m j, q ((θ * stoppedTime T W.τ m j).toNNReal) o)
        ⟨stoppedTime_mem hT W.stop_mem m j, trivial⟩
  have hh := abs_sub_le (ScalarWindow.z W q (fieldMeshTime T m (k.val + 1)) o) 0
    (ScalarWindow.z W q (fieldMeshTime T m k.val) o)
  simp only [sub_zero, zero_sub, abs_neg] at hh
  exact hh.trans (by linarith [hb k.val, hb (k.val + 1)])

omit [IsProbabilityMeasure P] in
private theorem scalar_raw_measurable (W : ScalarWindow β θ T n R) (m : ℕ) (k : Fin (m + 1)) :
    @Measurable Ω ℝ (F m (k.val + 1)) _ (ScalarWindow.raw W q m k) :=
  (scalar_z_measurable hq hθ hT W m (k.val + 1) (k.val + 1) le_rfl).sub
    (scalar_z_measurable hq hθ hT W m (k.val + 1) k.val (by omega))

include hq hθ hT in
private theorem scalar_raw_integrable (W : ScalarWindow β θ T n R) (m : ℕ) (k : Fin (m + 1)) :
    Integrable (ScalarWindow.raw W q m k) P := by
  obtain ⟨B, hB⟩ := scalar_raw_bound hT (q := q) W
  exact Integrable.of_bound
    ((scalar_raw_measurable hq hθ hT W m k).mono ((F m).le' _) le_rfl).aestronglyMeasurable
    B (.of_forall (hB m k))

omit [IsProbabilityMeasure P] in
include hq in
private theorem scalar_drift_measurable (W : ScalarWindow β θ T n R) :
    Measurable (Function.uncurry (ScalarWindow.D W q)) :=
  test_measurable hq θ (drift_continuous W.smoothV W.smoothG θ)

omit [IsProbabilityMeasure P] in
include hq in
private theorem scalar_drift_continuous (W : ScalarWindow β θ T n R) (o : Ω) :
    Continuous (fun t => ScalarWindow.D W q t o) :=
  (drift_continuous W.smoothV W.smoothG θ).comp
    (continuous_id.prodMk ((hq.continuous o).comp
      (continuous_real_toNNReal.comp (continuous_const.mul continuous_id))))

omit mΩ in
private theorem scalar_drift_bound (W : ScalarWindow β θ T n R) :
    ∃ B : ℝ, ∀ t ∈ Icc 0 T, ∀ o : Ω, |ScalarWindow.D W q t o| ≤ B := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := 0) (b := T)).prod
    (isCompact_univ (X := State))).exists_bound_of_continuousOn
      (drift_continuous W.smoothV W.smoothG θ).continuousOn
  exact ⟨B, fun t ht o => hB (t, q ((θ * t).toNNReal) o) ⟨ht, trivial⟩⟩

omit [IsProbabilityMeasure P] in
private theorem scalar_left_measurable (W : ScalarWindow β θ T n R) (m : ℕ) (k : Fin (m + 1)) :
    StronglyMeasurable[F m k.val] (driftLeft T W.τ (ScalarWindow.D W q) m k) := by
  apply Measurable.stronglyMeasurable
  unfold driftLeft
  apply measurable_const.mul
  have hq' : @Measurable Ω State (F m k.val) _
      (q ((θ * stoppedTime T W.τ m k.val).toNNReal)) := by
    apply measurable_iff_comap_le.mpr
    exact le_iSup_of_le _ (le_iSup_of_le
      (Real.toNNReal_mono (mul_le_mul_of_nonneg_left (min_le_left _ _) hθ)) le_rfl)
  exact (drift_continuous W.smoothV W.smoothG θ).measurable.comp
    (measurable_const.prodMk hq')

private theorem scalar_condExp (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    [IsProbabilityMeasure (torusLaw β R R n)] (C : TransitionData β R n)
    (W : ScalarWindow β θ T n R) (m : ℕ) (k : Fin (m + 1)) :
    condExp (F m k.val) P (ScalarWindow.raw W q m k) =ᵐ[P]
      condExp (F m k.val) P (driftStep T W.τ (ScalarWindow.D W q) m k) := by
  obtain ⟨B, hB⟩ := scalar_drift_bound (q := q) W
  have hi := scalar_raw_integrable hq hθ hT W m k
  have hj := driftStep_integrable (P := P) hT W.stop_mem
    (scalar_drift_measurable hq W) hB m k
  refine ae_eq_condExp_of_forall_setIntegral_eq ((F m).le' _) hj
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    stronglyMeasurable_condExp.aestronglyMeasurable
  intro S hS _
  rw [setIntegral_condExp ((F m).le' _) hi hS]
  by_cases hs : fieldMeshTime T m k.val ≤ W.τ
  · have ha : 0 ≤ fieldMeshTime T m k.val := by unfold fieldMeshTime; positivity
    have hab := stoppedTime_mono (τ := W.τ) hT m (show k.val ≤ k.val + 1 by omega)
    rw [show stoppedTime T W.τ m k.val = fieldMeshTime T m k.val from min_eq_left hs] at hab
    have he := timed_setIntegral_increment hn hR hβ hq C W.smoothV W.energy W.smoothG θ
      hθ (fieldMeshTime T m k.val) (stoppedTime T W.τ m (k.val + 1)) ha hab S hS
    simp only [stoppedTime] at he hab
    simp only [ScalarWindow.raw, ScalarWindow.z, driftStep, stoppedTime, min_eq_left hs,
      ScalarWindow.D, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact he
  · have ha : W.τ ≤ fieldMeshTime T m k.val := le_of_not_ge hs
    have hb : W.τ ≤ fieldMeshTime T m (k.val + 1) :=
      ha.trans (meshTime_mono hT m (by omega))
    simp [ScalarWindow.raw, ScalarWindow.z, driftStep, stoppedTime,
      min_eq_right ha, min_eq_right hb]

include hq hθ hT in
private theorem scalar_sum_limit (hn : 3 ≤ n) (hR : 3 ≤ R) (hβ : 0 < β)
    [IsProbabilityMeasure (torusLaw β R R n)] (C : TransitionData β R n)
    (W : ScalarWindow β θ T n R) :
    Tendsto (fun m => ∫ o, |(∑ k : Fin (m + 1), (ScalarWindow.raw W q m k o -
      condExp (F m k.val) P (ScalarWindow.raw W q m k) o)) -
      (ScalarWindow.z W q T o - ScalarWindow.z W q 0 o -
        ∫ t in 0..W.τ, ScalarWindow.D W q t o)| ∂P) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := scalar_drift_bound (q := q) W
  have h := drift_projection_limit (P := P) hT W.stop_mem (scalar_drift_measurable hq W)
    (scalar_drift_continuous hq W) hB F (scalar_left_measurable hq hθ hT W)
  have hsum (m : ℕ) (o : Ω) : ∑ k : Fin (m + 1), ScalarWindow.raw W q m k o =
      ScalarWindow.z W q T o - ScalarWindow.z W q 0 o := by
    unfold ScalarWindow.raw
    rw [Fin.sum_univ_eq_sum_range
      (fun k => ScalarWindow.z W q (fieldMeshTime T m (k + 1)) o -
        ScalarWindow.z W q (fieldMeshTime T m k) o),
      Finset.sum_range_sub (fun k => ScalarWindow.z W q (fieldMeshTime T m k) o)]
    have hnz : (m : ℝ) + 1 ≠ 0 := by positivity
    simp [fieldMeshTime, hnz]
  refine h.congr' (.of_forall fun m => ?_)
  apply integral_congr_ae
  have he : ∀ᵐ o ∂P, ∀ k : Fin (m + 1),
      condExp (F m k.val) P (ScalarWindow.raw W q m k) o =
        condExp (F m k.val) P (driftStep T W.τ (ScalarWindow.D W q) m k) o :=
    ae_all_iff.mpr fun k => scalar_condExp hq hθ hT hn hR hβ C W m k
  filter_upwards [he] with o ho
  simp only [Finset.sum_sub_distrib, hsum m o, ho]
  congr 1
  ring

end

end MeshTerminal

open MeshTerminal in
theorem FieldMeshTerminal.proof : FieldMeshTerminal.Stmt := by
  intro n R d _ hn hR β θ T hβ hθ hT Ω _ P _ q hq V G τ hV hEnergy hG hτ
  let F := fieldMeshFiltration q hq.measurable θ T hθ hT
  let Z := fieldStoppedTest θ τ G q
  let X := fieldMeshCentered P T F Z
  let U := fieldMeshTerminal θ T τ V G q
  let W (i : Fin d) : ScalarWindow β θ T n R :=
    ⟨V, fun p => G p i, τ i, hV, (EuclideanSpace.proj i : Amb d →L[ℝ] ℝ).contDiff.comp hG,
      hEnergy, hτ i⟩
  have hX (m : ℕ) (k : Fin (m + 1)) (o : Ω) (i : Fin d) :
      X m k o i = (W i).raw q m k o - condExp (F m k.val) P ((W i).raw q m k) o := by
    rfl
  have hU (o : Ω) (i : Fin d) :
      U o i = (W i).z q T o - (W i).z q 0 o - ∫ t in 0..τ i, (W i).D q t o := by
    rw [intervalIntegral.integral_of_le (hτ i).1, ← integral_Icc_eq_integral_Ioc]
    rfl
  have hU0 (o : Ω) (i : Fin d) : U o i =
      (W i).raw q 0 (0 : Fin 1) o - driftStep T (τ i) ((W i).D q) 0 (0 : Fin 1) o := by
    have he := sum_driftStep (D := (W i).D q) (hτ i) (scalar_drift_continuous hq (W i)) 0 o
    rw [Fin.sum_univ_one] at he
    rw [hU, ← he]
    simp only [ScalarWindow.raw, Fin.val_zero, zero_add, fieldMeshTime, Nat.cast_zero,
      Nat.cast_one, mul_zero, div_one, mul_one]
  have hUm (i : Fin d) : Measurable (fun o => U o i) := by
    simp only [hU0]
    exact ((scalar_raw_measurable hq hθ hT (W i) 0 0).mono ((F 0).le' _) le_rfl).sub
      (driftStep_measurable (scalar_drift_measurable hq (W i)) 0 0)
  have hUi (i : Fin d) : Integrable (fun o => U o i) P := by
    simp only [hU0]
    obtain ⟨B, hB⟩ := scalar_drift_bound (q := q) (W i)
    exact (scalar_raw_integrable hq hθ hT (W i) 0 0).sub
      (driftStep_integrable hT (hτ i) (scalar_drift_measurable hq (W i)) hB 0 0)
  have hUm' : Measurable U := (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
    (measurable_pi_iff.mpr hUm)
  have hB (i : Fin d) : ∃ B : ℝ, ∀ m (k : Fin (m + 1)) o, |(W i).raw q m k o| ≤ B :=
    scalar_raw_bound hT (q := q) (W i)
  choose B hB using hB
  have hcenter (m : ℕ) (k : Fin (m + 1)) (i : Fin d) :
      @Measurable Ω ℝ (F m (k.val + 1)) _ (fun o => X m k o i) ∧
      condExp (F m k.val) P (fun o => X m k o i) =ᵐ[P] 0 ∧
      ∀ᵐ o ∂P, |X m k o i| ≤ 2 * B i := by
    simpa only [hX] using scalar_centered ((F m).le' k.val)
      ((F m).mono (show k.val ≤ k.val + 1 by omega))
      (scalar_raw_measurable hq hθ hT (W i) m k)
      (scalar_raw_integrable hq hθ hT (W i) m k) (hB i m k)
  have hXm (m : ℕ) (k : Fin (m + 1)) :
      @Measurable Ω (Amb d) (F m (k.val + 1)) _ (X m k) := by
    let _ : MeasurableSpace Ω := F m (k.val + 1)
    exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp
      (measurable_pi_iff.mpr fun i => (hcenter m k i).1)
  have hXlp (m : ℕ) (k : Fin (m + 1)) : MemLp (X m k) 4 P := by
    refine MemLp.of_bound ((hXm m k).mono ((F m).le' _) le_rfl).aestronglyMeasurable
      (∑ i, 2 * B i) ?_
    filter_upwards [ae_all_iff.mpr fun i => (hcenter m k i).2.2] with o ho
    exact (norm_le_sum_abs _).trans (Finset.sum_le_sum fun i _ => ho i)
  refine ⟨hUm'.aemeasurable, fun m k => ⟨hXm m k, hXlp m k⟩,
    fun m k i => (hcenter m k i).2.1, ?_⟩
  have : IsProbabilityMeasure (torusLaw β R R n) :=
    isProbabilityMeasure_torusLaw (by omega) β R R
  obtain ⟨C⟩ := transition_exists (n := n) hn hR hβ
  let error (m : ℕ) (o : Ω) : Amb d := (∑ k : Fin (m + 1), X m k o) - U o
  have he (m : ℕ) (o : Ω) (i : Fin d) : error m o i =
      (∑ k : Fin (m + 1), ((W i).raw q m k o -
        condExp (F m k.val) P ((W i).raw q m k) o)) -
      ((W i).z q T o - (W i).z q 0 o - ∫ t in 0..τ i, (W i).D q t o) := by
    simp only [error, PiLp.sub_apply, hU]
    change (WithLp.ofLp (∑ k : Fin (m + 1), X m k o)) i - _ = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [hX]
  have hconv (i : Fin d) : Tendsto (fun m => ∫ o, |error m o i| ∂P) atTop (𝓝 0) := by
    simpa only [he] using scalar_sum_limit hq hθ hT hn hR hβ C (W i)
  have hei (m : ℕ) (i : Fin d) : Integrable (fun o => |error m o i|) P := by
    have hx (k : Fin (m + 1)) : Integrable (fun o => X m k o i) P := by
      simp only [hX]
      exact (scalar_raw_integrable hq hθ hT (W i) m k).sub integrable_condExp
    have h := (integrable_finsetSum (Finset.univ : Finset (Fin (m + 1)))
      fun k _ => hx k).sub (hUi i)
    have hes (o : Ω) : error m o i = (∑ k : Fin (m + 1), X m k o i) - U o i := by
      change (WithLp.ofLp (∑ k : Fin (m + 1), X m k o)) i - _ = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rfl
    simpa only [hes, Pi.sub_apply] using h.abs
  have hsum : Tendsto (fun m => ∑ i, ENNReal.ofReal (∫ o, |error m o i| ∂P))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Finset.sum_const_zero] using
      tendsto_finsetSum (s := Finset.univ) (fun i _ => ENNReal.tendsto_ofReal (hconv i))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) (fun m => ?_)
  calc
    (∫⁻ o, min 1 (edist (∑ k : Fin (m + 1), X m k o) (U o)) ∂P) ≤
        ∫⁻ o, ∑ i, ENNReal.ofReal |error m o i| ∂P := by
      apply lintegral_mono
      intro o
      refine (min_le_right _ _).trans ?_
      rw [edist_dist, dist_eq_norm]
      change ENNReal.ofReal ‖error m o‖ ≤ ∑ i, ENNReal.ofReal |error m o i|
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_le_sum_abs (error m o))
    _ = _ := by
      rw [lintegral_finsetSum' _ (fun i _ => (hei m i).aemeasurable.ennreal_ofReal)]
      apply Finset.sum_congr rfl
      intro i _
      exact (ofReal_integral_eq_lintegral_ofReal (hei m i) (.of_forall fun _ => abs_nonneg _)).symm

end SigmaModel





