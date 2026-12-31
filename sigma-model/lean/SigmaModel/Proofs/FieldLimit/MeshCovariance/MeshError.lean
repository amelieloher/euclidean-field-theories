module

public import SigmaModel.Statements.FieldLimit.Mesh
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Integrated bracket errors on the deterministic mesh (L8205–L8234).

The pathwise Riemann error tends to zero by uniform continuity on the compact
time square; the single strict release crossing contributes one mesh length. -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology NNReal

namespace SigmaModel.FieldMeshCovarianceProof

noncomputable section

abbrev meshWidth (T : ℝ) (m : ℕ) : ℝ := T / (m + 1 : ℝ)

theorem mesh_width_tendsto (T : ℝ) :
    Tendsto (meshWidth T) atTop (𝓝 0) := by
  simpa only [meshWidth, Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)

theorem mesh_node_mono {T : ℝ} (hT : 0 ≤ T) (m : ℕ) : Monotone (fieldMeshTime T m) := by
  intro i j hij
  unfold fieldMeshTime
  gcongr

theorem mesh_node_mem {T : ℝ} (hT : 0 ≤ T) (m k : ℕ) (hk : k ≤ m + 1) :
    fieldMeshTime T m k ∈ Set.Icc 0 T := by
  constructor
  · unfold fieldMeshTime
    positivity
  · have ht := mesh_node_mono hT m hk
    have he : fieldMeshTime T m (m + 1) = T := by
      unfold fieldMeshTime
      rw [Nat.cast_add, Nat.cast_one, mul_div_cancel_right₀ _ (by positivity)]
    rwa [he] at ht

theorem mesh_step (T : ℝ) (m k : ℕ) :
    fieldMeshTime T m (k + 1) - fieldMeshTime T m k = meshWidth T m := by
  simp only [fieldMeshTime, Nat.cast_add, Nat.cast_one, meshWidth]
  ring

theorem mesh_sum_width (T : ℝ) (m : ℕ) :
    (∑ _ : Fin (m + 1), meshWidth T m) = T := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, meshWidth]
  field_simp

/-- At most one mesh interval contains a fixed time in its interior. -/
theorem mesh_cross_sum {T : ℝ} (hT : 0 ≤ T) (m : ℕ) (τ c : ℝ) (hc : 0 ≤ c) :
    (∑ k : Fin (m + 1), if fieldMeshTime T m k.val < τ ∧
      τ < fieldMeshTime T m (k.val + 1) then c else 0) ≤ c := by
  classical
  let S := (Finset.univ : Finset (Fin (m + 1))).filter fun k =>
    fieldMeshTime T m k.val < τ ∧ τ < fieldMeshTime T m (k.val + 1)
  have hcard : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    rcases lt_trichotomy i j with hij | hij | hij
    · have hm := mesh_node_mono hT m (show i.val + 1 ≤ j.val by omega)
      exfalso
      linarith
    · exact hij
    · have hm := mesh_node_mono hT m (show j.val + 1 ≤ i.val by omega)
      exfalso
      linarith
  rw [← Finset.sum_filter]
  change (∑ _ ∈ S, c) ≤ c
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_of_le_one_left hc (by exact_mod_cast hcard)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Integrated stopped bracket on a single deterministic interval. -/
def bracketIntegral (A : ℝ × ℝ → Ω → ℝ) (τ a b : ℝ) (o : Ω) : ℝ :=
  ∫ u in Set.Icc a b, if u ≤ τ then A (u, u) o else 0

/-- Bracket frozen at the beginning spin and the end test time. -/
def bracketFreeze (A : ℝ × ℝ → Ω → ℝ) (τ a b : ℝ) (o : Ω) : ℝ :=
  if b ≤ τ then (b - a) * A (b, a) o else 0

theorem bracketIntegral_measurable {A : ℝ × ℝ → Ω → ℝ}
    (hA : Measurable (Function.uncurry A)) (τ a b : ℝ) :
    Measurable (bracketIntegral A τ a b) := by
  have hm : Measurable (fun z : Ω × ℝ => A (z.2, z.2) z.1) :=
    hA.comp ((measurable_snd.prodMk measurable_snd).prodMk measurable_fst)
  have hm' : Measurable (fun z : Ω × ℝ => if z.2 ≤ τ then A (z.2, z.2) z.1 else 0) :=
    Measurable.ite (measurableSet_le measurable_snd measurable_const) hm measurable_const
  exact (hm'.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Icc a b))).measurable

theorem bracketFreeze_measurable {A : ℝ × ℝ → Ω → ℝ}
    (hA : Measurable (Function.uncurry A)) (τ a b : ℝ) :
    Measurable (bracketFreeze A τ a b) := by
  unfold bracketFreeze
  split_ifs
  · exact measurable_const.mul (hA.comp (measurable_const.prodMk measurable_id))
  · exact measurable_const

omit [MeasurableSpace Ω] in
theorem bracket_bound {A : ℝ × ℝ → Ω → ℝ} {T B : ℝ}
    (hB : 0 ≤ B) (hA : ∀ t ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T, ∀ o, |A t o| ≤ B)
    {a b : ℝ} (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (hab : a ≤ b)
    (τ : ℝ) (o : Ω) :
    |bracketIntegral A τ a b o| ≤ B * (b - a) ∧
      |bracketFreeze A τ a b o| ≤ B * (b - a) := by
  constructor
  · unfold bracketIntegral
    simpa only [Real.norm_eq_abs, Real.volume_real_Icc_of_le hab] using
      (norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc a b)
        (f := fun u => if u ≤ τ then A (u, u) o else 0) (C := B) measure_Icc_lt_top
        fun u hu => by
          split_ifs
          · exact hA (u, u) ⟨⟨ha.1.trans hu.1, hu.2.trans hb.2⟩,
              ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩⟩ o
          · simpa using hB)
  · unfold bracketFreeze
    split_ifs
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hab), mul_comm]
      exact mul_le_mul_of_nonneg_right (hA (b, a) ⟨hb, ha⟩ o) (sub_nonneg.mpr hab)
    · simp only [abs_zero]
      positivity

private theorem bracket_error {A : ℝ × ℝ → Ω → ℝ} {T B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hA : ∀ t ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T, ∀ o, |A t o| ≤ B)
    (hm : Measurable (Function.uncurry A)) {a b τ : ℝ}
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (hab : a ≤ b)
    (o : Ω) (hosc : ∀ u ∈ Set.Icc a b, |A (u, u) o - A (b, a) o| ≤ ε) :
    |bracketIntegral A τ a b o - bracketFreeze A τ a b o| ≤
      ε * (b - a) + (if a < τ ∧ τ < b then B * (b - a) else 0) := by
  by_cases hτ : b ≤ τ
  · have he (u : ℝ) (hu : u ∈ Set.Icc a b) : (if u ≤ τ then A (u, u) o else 0) =
        A (u, u) o := ite_eq_left (hu.2.trans hτ)
    have hi : IntegrableOn (fun u => A (u, u) o) (Set.Icc a b) := by
      have hmeas : Measurable (fun u => A (u, u) o) :=
        hm.comp ((measurable_id.prodMk measurable_id).prodMk measurable_const)
      refine Integrable.of_bound hmeas.aestronglyMeasurable B ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact hA (u, u) ⟨⟨ha.1.trans hu.1, hu.2.trans hb.2⟩,
        ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩⟩ o
    unfold bracketIntegral bracketFreeze
    rw [ite_eq_left hτ, setIntegral_congr_fun measurableSet_Icc he,
      ← show (∫ _u in Set.Icc a b, A (b, a) o) = (b - a) * A (b, a) o by
        simp [Real.volume_real_Icc_of_le hab, smul_eq_mul],
      ← integral_sub hi (integrable_const _)]
    have hnot : ¬ (a < τ ∧ τ < b) := fun h => h.2.not_ge hτ
    simp only [ite_eq_right hnot, add_zero]
    simpa only [Real.norm_eq_abs, Real.volume_real_Icc_of_le hab] using
      (norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc a b)
        (f := fun u => A (u, u) o - A (b, a) o) measure_Icc_lt_top hosc)
  · rw [show bracketFreeze A τ a b o = 0 by simp [bracketFreeze, hτ], sub_zero]
    by_cases hτ' : τ ≤ a
    · have hz : bracketIntegral A τ a b o = 0 := by
        unfold bracketIntegral
        rw [integral_Icc_eq_integral_Ioc]
        rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0)
          (fun u hu => ite_eq_right (not_le_of_gt (hτ'.trans_lt hu.1)))]
        simp
      rw [hz, abs_zero]
      have hnot : ¬ (a < τ ∧ τ < b) := fun h => h.1.not_ge hτ'
      simp only [ite_eq_right hnot, add_zero]
      positivity
    · simp only [ite_eq_left (show a < τ ∧ τ < b from ⟨lt_of_not_ge hτ', lt_of_not_ge hτ⟩)]
      exact (bracket_bound hB hA ha hb hab τ o).1.trans
        (le_add_of_nonneg_left (by positivity))

/-- The sums of the mean absolute Riemann errors of the stopped bracket converge to zero. -/
theorem bracket_riemann (A : ℝ × ℝ → Ω → ℝ) (T τ B : ℝ) (hT : 0 ≤ T)
    (hB : 0 ≤ B) (hm : Measurable (Function.uncurry A))
    (hc : ∀ o, Continuous (fun t => A t o))
    (hA : ∀ t ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T, ∀ o, |A t o| ≤ B) :
    Tendsto (fun m => ∑ k : Fin (m + 1), ∫ o, |bracketIntegral A τ
      (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)) o -
      bracketFreeze A τ (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)) o| ∂P)
      atTop (𝓝 0) := by
  let e (m : ℕ) (k : Fin (m + 1)) (o : Ω) := |bracketIntegral A τ
      (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)) o -
      bracketFreeze A τ (fieldMeshTime T m k.val) (fieldMeshTime T m (k.val + 1)) o|
  have hem (m k) : Measurable (e m k) :=
    continuous_abs.measurable.comp
      ((bracketIntegral_measurable hm _ _ _).sub (bracketFreeze_measurable hm _ _ _))
  have hep (m k o) : 0 ≤ e m k o := abs_nonneg _
  have heb (m k o) : e m k o ≤ 2 * B * meshWidth T m := by
    have ha := mesh_node_mem hT m k.val (by omega)
    have hb := mesh_node_mem hT m (k.val + 1) (by omega)
    have hab := mesh_node_mono hT m (Nat.le_succ k.val)
    obtain ⟨h1, h2⟩ := bracket_bound hB hA ha hb hab τ o
    have h := (abs_sub _ _).trans (add_le_add h1 h2)
    rw [mesh_step] at h
    exact h.trans_eq (by ring)
  have hei (m k) : Integrable (e m k) P := Integrable.of_bound
    (hem m k).aestronglyMeasurable _ (.of_forall fun o => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hep m k o)] using heb m k o)
  have hsum (m o) : ∑ k, e m k o ≤ 2 * B * T := by
    calc
      _ ≤ ∑ _ : Fin (m + 1), 2 * B * meshWidth T m :=
        Finset.sum_le_sum fun k _ => heb m k o
      _ = _ := by rw [← Finset.mul_sum, mesh_sum_width]
  have hp (o : Ω) : Tendsto (fun m => ∑ k, e m k o) atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun l hl => .of_forall fun m => hl.trans_le (Finset.sum_nonneg fun k _ => hep m k o),
      fun ε hε => ?_⟩
    let ε' := ε / (2 * (T + 1))
    have hε' : 0 < ε' := by positivity
    obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hc o).continuousOn)
      ε' hε'
    filter_upwards [(tendsto_order.mp (mesh_width_tendsto T)).2 δ hδ,
      (tendsto_order.mp ((mesh_width_tendsto T).const_mul B)).2 (ε / 2)
        (by simpa using half_pos hε)]
      with m hδm hsmall
    have hstep (k : Fin (m + 1)) : e m k o ≤ ε' * meshWidth T m +
        (if fieldMeshTime T m k.val < τ ∧ τ < fieldMeshTime T m (k.val + 1) then
          B * meshWidth T m else 0) := by
      let a := fieldMeshTime T m k.val
      let b := fieldMeshTime T m (k.val + 1)
      have ha := mesh_node_mem hT m k.val (by omega)
      have hb := mesh_node_mem hT m (k.val + 1) (by omega)
      have hab := mesh_node_mono hT m (Nat.le_succ k.val)
      have he (u : ℝ) (hu : u ∈ Set.Icc a b) : |A (u, u) o - A (b, a) o| ≤ ε' := by
        refine (hosc (u, u) ⟨⟨ha.1.trans hu.1, hu.2.trans hb.2⟩,
          ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩⟩ (b, a) ⟨hb, ha⟩ ?_).le
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2),
          abs_of_nonneg (sub_nonneg.mpr hu.1), max_lt_iff]
        have hdiff := mesh_step T m k.val
        change b - a = meshWidth T m at hdiff
        constructor <;> linarith [hu.1, hu.2]
      simpa only [e, mesh_step] using bracket_error hB hε'.le hA hm ha hb hab o he
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hstep k)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mesh_sum_width] at hs
    have hcross := mesh_cross_sum hT m τ (B * meshWidth T m) (by positivity)
    have hεT : ε' * T ≤ ε / 2 := by
      dsimp [ε']
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    exact hs.trans_lt (by linarith)
  have hD := tendsto_integral_of_dominated_convergence (μ := P)
    (F := fun m o => ∑ k, e m k o) (f := fun _ => 0) (fun _ => 2 * B * T)
    (fun m => (Finset.measurable_fun_sum _ fun k _ => hem m k).aestronglyMeasurable)
    (integrable_const _) (fun m => .of_forall fun o => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ => hep m k o)]
        using hsum m o) (.of_forall hp)
  simp only [integral_zero] at hD
  convert hD using 1
  funext m
  exact (integral_finsetSum _ fun k _ => hei m k).symm

end

end SigmaModel.FieldMeshCovarianceProof
