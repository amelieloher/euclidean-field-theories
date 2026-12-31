module

public import SigmaModel.Statements.Bg.Oper.Spectrum
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Order.SetAccumulate

/-!
# SpectrumAverage

A jointly measurable family of bounded symbols with an integrable envelope commutes with
averaging. The paper uses this for cosine waves (L6051–L6059) and Fourier averages
(L7486–L7491). The proof extends the rectangle identity by dominated convergence.
-/

public section

open Filter Function MeasureTheory
open scoped NNReal Topology

namespace SigmaModel.Bg
open Spectrum

namespace OperAverage

variable {S : Type*} [MeasurableSpace S] {ρ : Measure S}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

private abbrev Family (S : Type*) := S → ℝ≥0 → ℂ

private noncomputable def average (ρ : Measure S) (m : Family S) (r : ℝ≥0) : ℂ :=
  ∫ s, m s r ∂ρ

private structure Dominated (ρ : Measure S) (m : Family S) : Prop where
  measurable : Measurable (uncurry m)
  envelope : ∃ B : S → ℝ, Integrable B ρ ∧ ∀ s r, ‖m s r‖ ≤ B s

private structure Commutes (ρ : Measure S) (P : (ℝ≥0 → ℂ) → E →L[ℂ] E)
    (m : Family S) : Prop where
  dominated : Dominated ρ m
  integral_eq : ∀ f : E, Integrable (fun s => P (m s) f) ρ ∧
    P (average ρ m) f = ∫ s, P (m s) f ∂ρ

private theorem Dominated.symbol {m : Family S} (hm : Dominated ρ m) (s : S) :
    IsSymbol (m s) := by
  obtain ⟨B, _, hB⟩ := hm.envelope
  exact ⟨hm.measurable.comp measurable_prodMk_left, B s, hB s⟩

private theorem Dominated.slice {m : Family S} (hm : Dominated ρ m) (r : ℝ≥0) :
    Integrable (fun s => m s r) ρ := by
  obtain ⟨B, hB, hbound⟩ := hm.envelope
  have hs : Measurable (fun s => m s r) := hm.measurable.comp measurable_prodMk_right
  exact hB.mono' hs.aestronglyMeasurable (.of_forall fun s => hbound s r)

private theorem Dominated.average_symbol [SFinite ρ] {m : Family S} (hm : Dominated ρ m) :
    IsSymbol (average ρ m) := by
  obtain ⟨B, hB, hbound⟩ := hm.envelope
  exact ⟨hm.measurable.stronglyMeasurable.integral_prod_left.measurable, ∫ s, B s ∂ρ,
    fun r => norm_integral_le_of_norm_le hB (.of_forall fun s => hbound s r)⟩

private theorem calculus_zero (hP : IsCalculus P) : P (fun _ => 0) = 0 := by
  simpa using hP.smul 0 (fun _ => 1) (show IsSymbol (fun _ => 1) from
    ⟨measurable_const, 1, fun _ => by simp⟩)

private theorem norm_orbit_le (hP : IsCalculus P) {m : ℝ≥0 → ℂ} (hm : IsSymbol m)
    {C : ℝ} (hC : ∀ r, ‖m r‖ ≤ C) (f : E) : ‖P m f‖ ≤ C * ‖f‖ :=
  ((P m).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (hP.norm_le m hm _ ((norm_nonneg _).trans (hC 0)) hC)
      (norm_nonneg _))

private theorem Commutes.zero (hP : IsCalculus P) : Commutes ρ P (fun _ _ => 0) := by
  refine ⟨⟨measurable_const, fun _ => 0, integrable_zero _ _ _, fun _ _ => by simp⟩, ?_⟩
  intro f
  have hzero : average ρ (fun _ _ => 0) = (fun _ => 0) := by
    funext r
    simp [average]
  simp [hzero, calculus_zero hP]

private theorem Commutes.add [SFinite ρ] (hP : IsCalculus P) {m n : Family S}
    (hm : Commutes ρ P m) (hn : Commutes ρ P n) :
    Commutes ρ P (fun s r => m s r + n s r) := by
  obtain ⟨B, hB, hb⟩ := hm.dominated.envelope
  obtain ⟨C, hC, hc⟩ := hn.dominated.envelope
  refine ⟨⟨hm.dominated.measurable.add hn.dominated.measurable,
    fun s => B s + C s, hB.add hC,
    fun s r => (norm_add_le _ _).trans (add_le_add (hb s r) (hc s r))⟩, fun f => ?_⟩
  have hop (s : S) : P (fun r => m s r + n s r) f = P (m s) f + P (n s) f := by
    rw [hP.add _ _ (hm.dominated.symbol s) (hn.dominated.symbol s)]
    rfl
  have havg : average ρ (fun s r => m s r + n s r) =
      fun r => average ρ m r + average ρ n r := by
    funext r
    exact integral_add (hm.dominated.slice r) (hn.dominated.slice r)
  simp_rw [hop]
  refine ⟨(hm.integral_eq f).1.add (hn.integral_eq f).1, ?_⟩
  rw [havg, hP.add _ _ hm.dominated.average_symbol hn.dominated.average_symbol,
    add_apply, (hm.integral_eq f).2, (hn.integral_eq f).2,
    integral_add (hm.integral_eq f).1 (hn.integral_eq f).1]

private theorem Commutes.smul [SFinite ρ] (hP : IsCalculus P) {m : Family S}
    (hm : Commutes ρ P m) (c : ℂ) : Commutes ρ P (fun s r => c * m s r) := by
  obtain ⟨B, hB, hb⟩ := hm.dominated.envelope
  refine ⟨⟨measurable_const.mul hm.dominated.measurable,
    fun s => ‖c‖ * B s, hB.const_mul _,
    fun s r => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb s r) (norm_nonneg _)⟩, fun f => ?_⟩
  have hop (s : S) : P (fun r => c * m s r) f = c • P (m s) f := by
    rw [hP.smul _ _ (hm.dominated.symbol s), smul_apply]
  have havg : average ρ (fun s r => c * m s r) = fun r => c * average ρ m r := by
    funext r
    exact integral_const_mul _ _
  simp_rw [hop]
  refine ⟨(hm.integral_eq f).1.smul c, ?_⟩
  rw [havg, hP.smul _ _ hm.dominated.average_symbol, smul_apply,
    (hm.integral_eq f).2, integral_smul]

private theorem Commutes.limit [SFinite ρ] (hP : IsCalculus P) {m : ℕ → Family S}
    {a : Family S} (hm : ∀ j, Commutes ρ P (m j)) (ha : Measurable (uncurry a))
    (B : S → ℝ) (hB : Integrable B ρ) (hb : ∀ j s r, ‖m j s r‖ ≤ B s)
    (ht : ∀ s r, Tendsto (fun j => m j s r) atTop (𝓝 (a s r))) : Commutes ρ P a := by
  have hba (s : S) (r : ℝ≥0) : ‖a s r‖ ≤ B s :=
    le_of_tendsto (ht s r).norm (.of_forall fun j => hb j s r)
  have had : Dominated ρ a := ⟨ha, B, hB, hba⟩
  have havg (r : ℝ≥0) : Tendsto (fun j => average ρ (m j) r) atTop (𝓝 (average ρ a r)) :=
    tendsto_integral_of_dominated_convergence B
      (fun j => ((hm j).dominated.slice r).aestronglyMeasurable) hB
      (fun j => .of_forall fun s => hb j s r) (.of_forall fun s => ht s r)
  have havgBound (j : ℕ) (r : ℝ≥0) : ‖average ρ (m j) r‖ ≤ ∫ s, B s ∂ρ :=
    norm_integral_le_of_norm_le hB (.of_forall fun s => hb j s r)
  refine ⟨had, fun f => ?_⟩
  have horbit (s : S) : Tendsto (fun j => P (m j s) f) atTop (𝓝 (P (a s) f)) :=
    hP.strong_limit _ _ (B s) (fun j => (hm j).dominated.symbol s) (had.symbol s)
      (fun j => hb j s) (ht s) f
  have hmeas (j : ℕ) : AEStronglyMeasurable (fun s => P (m j s) f) ρ :=
    ((hm j).integral_eq f).1.aestronglyMeasurable
  have hint := hB.mul_const ‖f‖
  refine ⟨hint.mono'
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas (.of_forall horbit))
    (.of_forall fun s => norm_orbit_le hP (had.symbol s) (hba s) f), ?_⟩
  have hleft := hP.strong_limit _ _ _ (fun j => (hm j).dominated.average_symbol)
    had.average_symbol havgBound havg f
  have hright := tendsto_integral_of_dominated_convergence _ hmeas hint
    (fun j => .of_forall fun s => norm_orbit_le hP ((hm j).dominated.symbol s) (hb j s) f)
    (.of_forall horbit)
  have heq (j : ℕ) := ((hm j).integral_eq f).2
  simp_rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright

private noncomputable def indicatorFamily (A : Set (S × ℝ≥0)) : Family S :=
  fun s r => A.indicator (fun _ => (1 : ℂ)) (s, r)

private theorem measurable_indicatorFamily {A : Set (S × ℝ≥0)} (hA : MeasurableSet A) :
    Measurable (uncurry (indicatorFamily A)) :=
  measurable_const.indicator hA

omit [MeasurableSpace S] in
private theorem norm_indicatorFamily_le (A : Set (S × ℝ≥0)) (s : S) (r : ℝ≥0) :
    ‖indicatorFamily A s r‖ ≤ 1 := by
  classical
  simp [indicatorFamily, Set.indicator_apply]
  split <;> simp

private theorem Commutes.rectangle [IsFiniteMeasure ρ] (hP : IsCalculus P)
    {U : Set S} {V : Set ℝ≥0} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    Commutes ρ P (indicatorFamily (U ×ˢ V)) := by
  let a : S → ℂ := U.indicator fun _ => 1
  let b : ℝ≥0 → ℂ := V.indicator fun _ => 1
  have hb : IsSymbol b := ⟨measurable_const.indicator hV, 1, fun r => by
    classical
    simp [b, Set.indicator_apply]
    split <;> simp⟩
  have ha : Integrable a ρ := (integrable_const (1 : ℂ)).indicator hU
  have heq (s : S) (r : ℝ≥0) : indicatorFamily (U ×ˢ V) s r = a s * b r := by
    classical
    by_cases hs : s ∈ U <;> by_cases hr : r ∈ V <;>
      simp [indicatorFamily, a, b, hs, hr]
  have hop (s : S) : P (indicatorFamily (U ×ˢ V) s) = a s • P b := by
    rw [show indicatorFamily (U ×ˢ V) s = (fun r => a s * b r) from funext (heq s)]
    exact hP.smul _ _ hb
  have havg : average ρ (indicatorFamily (U ×ˢ V)) = fun r => (∫ s, a s ∂ρ) * b r := by
    funext r
    simp only [average, heq, integral_mul_const]
  refine ⟨⟨measurable_indicatorFamily (hU.prod hV), fun _ => 1, integrable_const _,
    norm_indicatorFamily_le _⟩, fun f => ?_⟩
  simp_rw [hop, smul_apply]
  refine ⟨ha.smul_const _, ?_⟩
  rw [havg, hP.smul _ _ hb, smul_apply, integral_smul_const]


private theorem Commutes.indicator_iUnion [IsFiniteMeasure ρ] (hP : IsCalculus P)
    {A : ℕ → Set (S × ℝ≥0)} (hd : Pairwise (Disjoint on A))
    (hA : ∀ j, MeasurableSet (A j)) (h : ∀ j, Commutes ρ P (indicatorFamily (A j))) :
    Commutes ρ P (indicatorFamily (⋃ j, A j)) := by
  have hfinite (j : ℕ) : Commutes ρ P (indicatorFamily (Set.accumulate A j)) := by
    induction j with
    | zero => simpa using h 0
    | succ j ih =>
      have hh := ih.add hP (h (j + 1))
      change Commutes ρ P (fun s r => (Set.accumulate A (j + 1)).indicator (fun _ => 1) (s, r))
      rw [Set.accumulate_succ,
        Set.indicator_union_of_disjoint (Set.disjoint_accumulate hd (Nat.lt_succ_self j))]
      exact hh
  apply Commutes.limit hP hfinite (measurable_indicatorFamily (MeasurableSet.iUnion hA))
    (fun _ => 1) (integrable_const _) (fun _ => norm_indicatorFamily_le _)
  intro s r
  by_cases hsr : (s, r) ∈ ⋃ j, A j
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hsr
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with k hk
    have hmem : (s, r) ∈ Set.accumulate A k := Set.mem_accumulate.mpr ⟨j, hk, hj⟩
    simp [indicatorFamily, hmem, hsr]
  · have hmem (j : ℕ) : (s, r) ∉ Set.accumulate A j :=
      fun hj => hsr (Set.accumulate_subset_iUnion j hj)
    simp [indicatorFamily, hsr, hmem]

private theorem Commutes.indicator [IsFiniteMeasure ρ] (hP : IsCalculus P)
    {A : Set (S × ℝ≥0)} (hA : MeasurableSet A) : Commutes ρ P (indicatorFamily A) := by
  refine MeasurableSpace.induction_on_inter (C := fun A _ => Commutes ρ P (indicatorFamily A))
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ A hA
  · have heq : indicatorFamily (∅ : Set (S × ℝ≥0)) = (fun _ _ => 0) := by
      funext s r
      simp [indicatorFamily]
    rw [heq]
    exact Commutes.zero hP
  · rintro _ ⟨U, hU, V, hV, rfl⟩
    exact Commutes.rectangle hP hU hV
  · intro A _ ih
    have huniv : Commutes ρ P (indicatorFamily (Set.univ : Set (S × ℝ≥0))) := by
      simpa using Commutes.rectangle (ρ := ρ) hP
        (U := Set.univ) (V := Set.univ) MeasurableSet.univ MeasurableSet.univ
    have hh := huniv.add hP (ih.smul hP (-1))
    have heq : indicatorFamily Aᶜ =
        (fun s r => indicatorFamily Set.univ s r + (-1) * indicatorFamily A s r) := by
      funext s r
      simp [indicatorFamily, Set.indicator_compl, sub_eq_add_neg]
    rwa [heq]
  · intro A hd hA ih
    exact Commutes.indicator_iUnion hP hd hA ih

private theorem Commutes.simple [IsFiniteMeasure ρ] (hP : IsCalculus P)
    (m : SimpleFunc (S × ℝ≥0) ℂ) : Commutes ρ P (Function.curry m) := by
  induction m using SimpleFunc.induction with
  | @const c A hA =>
    have h := (Commutes.indicator (ρ := ρ) hP hA).smul hP c
    classical
    have heq :
        Function.curry (SimpleFunc.piecewise A hA (SimpleFunc.const _ c) (SimpleFunc.const _ 0)) =
          fun s r => c * indicatorFamily A s r := by
      funext s r
      by_cases hs : (s, r) ∈ A <;>
        simp [Function.curry, SimpleFunc.piecewise_apply, indicatorFamily, hs]
    exact heq ▸ h
  | @add x y _ hx hy =>
    exact hx.add hP hy

private theorem Commutes.finite [IsFiniteMeasure ρ] (hP : IsCalculus P) {m : Family S}
    (hm : Measurable (uncurry m)) (C : ℝ) (hC : ∀ s r, ‖m s r‖ ≤ C) :
    Commutes ρ P m := by
  have hzero : (0 : ℂ) ∈ (Set.univ : Set ℂ) := Set.mem_univ _
  let a (j : ℕ) := SimpleFunc.approxOn (uncurry m) hm Set.univ 0 hzero j
  refine Commutes.limit hP (m := fun j => Function.curry (a j)) (fun j => Commutes.simple hP (a j))
    hm (fun _ => C + C) (integrable_const _) (fun j s r => ?_) (fun s r => ?_)
  · exact (SimpleFunc.norm_approxOn_zero_le hm hzero (s, r) j).trans (add_le_add (hC s r) (hC s r))
  · exact SimpleFunc.tendsto_approxOn hm hzero (by simp)


private noncomputable def restrictFamily (U : Set S) (m : Family S) : Family S :=
  fun s r => U.indicator (fun t => m t r) s

private theorem Commutes.restrictLeft (hP : IsCalculus P) {U : Set S} (hU : MeasurableSet U)
    {m : Family S} (hm : Commutes (ρ.restrict U) P m) : Commutes ρ P (restrictFamily U m) := by
  obtain ⟨B, hB, hb⟩ := hm.dominated.envelope
  have hmeas : Measurable (uncurry (restrictFamily U m)) := by
    have heq : uncurry (restrictFamily U m) = (Prod.fst ⁻¹' U).indicator (uncurry m) := by
      funext x
      classical
      simp [uncurry, restrictFamily, Set.indicator_apply]
    rw [heq]
    exact hm.dominated.measurable.indicator (measurable_fst hU)
  have hbound (s : S) (r : ℝ≥0) : ‖restrictFamily U m s r‖ ≤ U.indicator B s := by
    classical
    by_cases hs : s ∈ U <;> simp [restrictFamily, hs, hb]
  have hop (f : E) :
      (fun s => P (restrictFamily U m s) f) = U.indicator (fun s => P (m s) f) := by
    funext s
    by_cases hs : s ∈ U
    · have heq : restrictFamily U m s = m s := by
        funext r
        simp [restrictFamily, hs]
      simp [heq, hs]
    · have heq : restrictFamily U m s = (fun _ => 0) := by
        funext r
        simp [restrictFamily, hs]
      simp [heq, hs, calculus_zero hP]
  have havg : average ρ (restrictFamily U m) = average (ρ.restrict U) m := by
    funext r
    exact integral_indicator hU
  refine ⟨⟨hmeas, U.indicator B, (integrable_indicator_iff hU).mpr hB, hbound⟩, fun f => ?_⟩
  rw [hop f, havg, integral_indicator hU]
  exact ⟨(integrable_indicator_iff hU).mpr (hm.integral_eq f).1, (hm.integral_eq f).2⟩

private noncomputable def cutoff (j : ℕ) (m : Family S) : Family S :=
  Function.curry ({x | ‖uncurry m x‖ ≤ (j : ℝ)}.indicator (uncurry m))

private theorem measurable_cutoff {m : Family S} (hm : Measurable (uncurry m)) (j : ℕ) :
    Measurable (uncurry (cutoff j m)) := by
  rw [cutoff, uncurry_curry]
  exact hm.indicator (measurableSet_le hm.norm measurable_const)

omit [MeasurableSpace S] in
private theorem norm_cutoff_le (j : ℕ) (m : Family S) (s : S) (r : ℝ≥0) :
    ‖cutoff j m s r‖ ≤ j := by
  classical
  by_cases h : ‖m s r‖ ≤ (j : ℝ) <;> simp [cutoff, Function.curry, uncurry, h]

private theorem Commutes.of_envelope [SigmaFinite ρ] (hP : IsCalculus P) {m : Family S}
    (hm : Measurable (uncurry m)) {B : S → ℝ} (hB : Integrable B ρ)
    (hb : ∀ s r, ‖m s r‖ ≤ B s) : Commutes ρ P m := by
  let a (j : ℕ) := restrictFamily (spanningSets ρ j) (cutoff j m)
  have hfinite (j : ℕ) : Commutes ρ P (a j) := by
    let : IsFiniteMeasure (ρ.restrict (spanningSets ρ j)) :=
      isFiniteMeasure_restrict.mpr (measure_spanningSets_lt_top ρ j).ne
    exact (Commutes.finite hP (measurable_cutoff hm j) j (norm_cutoff_le j m)).restrictLeft hP
      (measurableSet_spanningSets ρ j)
  refine Commutes.limit hP hfinite hm B hB (fun j s r => ?_) (fun s r => ?_)
  · classical
    have hnonneg : 0 ≤ B s := (norm_nonneg _).trans (hb s r)
    by_cases hs : s ∈ spanningSets ρ j <;> by_cases hr : ‖m s r‖ ≤ (j : ℝ) <;>
      simp [a, restrictFamily, cutoff, Function.curry, uncurry, hs, hr, hb, hnonneg]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_spanningSets ρ s,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (‖m s r‖)] with j hj hj'
    simp [a, restrictFamily, cutoff, Function.curry, uncurry, hj, hj']

end OperAverage

open OperAverage

universe u w

private theorem spectrumAverage : SpectrumAverage.Stmt.{u, w} := by
  intro E _ _ _ P hP S _ ρ _ m B hm hB hb
  have h := Commutes.of_envelope hP hm hB hb
  exact ⟨h.dominated.average_symbol, h.integral_eq⟩

theorem SpectrumAverage.proof : SpectrumAverage.Stmt := spectrumAverage

end SigmaModel.Bg
