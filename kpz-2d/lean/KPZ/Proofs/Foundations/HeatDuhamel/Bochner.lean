module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Bochner integration of probability-space Lp sections of a jointly measurable function.
The measurable-section argument works for an arbitrary probability space.
-/

public noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped ENNReal Topology symmDiff

namespace KPZ.Foundations.HeatDuhamel

section Sections

variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
  (P : Measure Ω) [IsFiniteMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def sliceIndicator {S : Set (T × Ω)} (hS : MeasurableSet S) (x : T) (c : ℝ) :
    Lp ℝ p P :=
  indicatorConstLp p (measurable_prodMk_left (x := x) hS) (measure_ne_top P _) c

omit [Fact (1 ≤ p)] in
private theorem coe_sliceIndicator {S : Set (T × Ω)} (hS : MeasurableSet S) (x : T) (c : ℝ) :
    ⇑(sliceIndicator P hS x c : Lp ℝ p P) =ᵐ[P]
      fun ω => S.indicator (fun _ => c) (x,ω) :=
  indicatorConstLp_coeFn

private theorem stronglyMeasurable_sliceIndicator (hp : p ≠ ∞) {S : Set (T × Ω)}
    (hS : MeasurableSet S) (c : ℝ) :
    StronglyMeasurable (fun x => sliceIndicator P hS x c : T → Lp ℝ p P) := by
  classical
  induction S, hS using MeasurableSpace.induction_on_inter
    generateFrom_prod.symm isPiSystem_prod with
  | empty =>
      have he : (fun x : T => sliceIndicator P MeasurableSet.empty x c : T → Lp ℝ p P) = 0 := by
        funext x
        apply Lp.ext
        filter_upwards [coe_sliceIndicator P (p := p) MeasurableSet.empty x c,
          Lp.coeFn_zero ℝ p P] with ω h₁ h₂
        change sliceIndicator P MeasurableSet.empty x c ω = (0 : Lp ℝ p P) ω
        rw [h₁, h₂, Set.indicator_empty', Pi.zero_apply, Pi.zero_apply]
      rw [he]
      exact stronglyMeasurable_zero
  | basic S hS =>
      obtain ⟨A, hA, B, hB, rfl⟩ := hS
      have he : (fun x : T => sliceIndicator P (hA.prod hB) x c : T → Lp ℝ p P) =
          A.indicator (fun _ => indicatorConstLp p hB (measure_ne_top P _) c) := by
        funext x
        apply Lp.ext
        filter_upwards [coe_sliceIndicator P (hA.prod hB) x c,
          indicatorConstLp_coeFn (p := p) (μ := P) (hs := hB) (hμs := measure_ne_top P B) (c := c),
          Lp.coeFn_zero ℝ p P] with ω h₁ h₂ h₀
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx, h₁, h₂]
          simp only [Set.indicator, Set.mem_prod, hx, true_and]
        · rw [indicator_of_notMem hx, h₁, h₀]
          simp only [Set.indicator, Set.mem_prod, hx, false_and, ite_false, Pi.zero_apply]
      rw [he]
      exact stronglyMeasurable_const.indicator hA
  | compl S hS ih =>
      have he : (fun x : T => sliceIndicator P hS.compl x c : T → Lp ℝ p P) =
          fun x => Lp.const p P c - sliceIndicator P hS x c := by
        funext x
        apply Lp.ext
        filter_upwards [coe_sliceIndicator P hS.compl x c, coe_sliceIndicator P hS x c,
          Lp.coeFn_const (p := p) (μ := P) (c := c),
          Lp.coeFn_sub (Lp.const p P c) (sliceIndicator P hS x c)] with ω h₁ h₂ h₃ h₄
        rw [h₁, h₄, Pi.sub_apply, h₂, h₃]
        by_cases hw : (x,ω) ∈ S <;> simp [Set.indicator, hw]
      rw [he]
      exact stronglyMeasurable_const.sub ih
  | iUnion S hDis hS ih =>
      let A (n : ℕ) := ⋃ k < n, S k
      have hA (n : ℕ) : MeasurableSet (A n) :=
        MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hS _
      have hsm (n : ℕ) : StronglyMeasurable (fun x => sliceIndicator P (hA n) x c : T → Lp ℝ p P) := by
        induction n with
        | zero =>
            have he : A 0 = ∅ := by simp [A]
            simp only [he, sliceIndicator, Set.preimage_empty, indicatorConstLp_empty]
            exact stronglyMeasurable_zero
        | succ n ihn =>
            have hd : Disjoint (A n) (S n) := by
              refine Set.disjoint_iUnion_left.mpr fun k => Set.disjoint_iUnion_left.mpr fun hk => ?_
              exact hDis (Nat.ne_of_lt hk)
            have he : A (n+1) = A n ∪ S n := by
              simp only [A, Set.biUnion_lt_succ]
            have hE (x : T) : (sliceIndicator P (hA (n+1)) x c : Lp ℝ p P) =
                sliceIndicator P (hA n) x c + sliceIndicator P (hS n) x c := by
              apply Lp.ext
              filter_upwards [coe_sliceIndicator P (hA (n+1)) x c, coe_sliceIndicator P (hA n) x c,
                coe_sliceIndicator P (hS n) x c,
                Lp.coeFn_add (sliceIndicator P (hA n) x c) (sliceIndicator P (hS n) x c)]
                with ω h₁ h₂ h₃ h₄
              rw [h₁, h₄, Pi.add_apply, h₂, h₃, he, Set.indicator_union_of_disjoint hd]
            simp_rw [hE]
            exact ihn.add (ih n)
      apply stronglyMeasurable_of_tendsto atTop hsm
      rw [tendsto_pi_nhds]
      intro x
      apply tendsto_indicatorConstLp_set hp
      let U := (fun ω : Ω => (x,ω)) ⁻¹' (⋃ k, S k)
      let W (n : ℕ) := (fun ω : Ω => (x,ω)) ⁻¹' A n
      have hmono : Monotone W := fun n m hnm => preimage_mono
        (Set.iUnion₂_mono' fun k hk => ⟨k, hk.trans_le hnm, Subset.rfl⟩)
      have hsum : (⋃ n, W n) = U := by
        ext ω
        simp only [W, U, A, mem_preimage, mem_iUnion]
        exact ⟨fun ⟨_, k, _, hk⟩ => ⟨k,hk⟩, fun ⟨k,hk⟩ => ⟨k+1,k,Nat.lt_succ_self k,hk⟩⟩
      have hsub (n : ℕ) : W n ⊆ U := hsum ▸ subset_iUnion W n
      have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
      rw [hsum] at ht
      have hdiff (n : ℕ) : P (W n ∆ U) = P U - P (W n) := by
        rw [symmDiff_of_le (hsub n), measure_sdiff (hsub n)
          (measurable_prodMk_left (hA n)).nullMeasurableSet (measure_ne_top P _)]
      change Tendsto (fun n => P (W n ∆ U)) atTop (𝓝 0)
      simp_rw [hdiff]
      exact (ENNReal.tendsto_const_sub_nhds_zero_iff (measure_ne_top P U)
        (fun n => measure_mono (hsub n))).mpr ht

private theorem stronglyMeasurable_simpleSlice (hp : p ≠ ∞)
    (F : SimpleFunc (T × Ω) ℝ) :
    ∃ G : T → Lp ℝ p P, StronglyMeasurable G ∧
      ∀ x, ⇑(G x) =ᵐ[P] fun ω => F (x,ω) := by
  induction F using SimpleFunc.induction with
  | const c hS =>
      refine ⟨fun x => sliceIndicator P hS x c,
        stronglyMeasurable_sliceIndicator P hp hS c, fun x => ?_⟩
      refine (coe_sliceIndicator P (p := p) hS x c).mono fun ω hω => ?_
      rw [hω]
      rfl
  | add _ hf hg =>
      obtain ⟨F, hF, hFe⟩ := hf
      obtain ⟨G, hG, hGe⟩ := hg
      exact ⟨fun x => F x + G x, hF.add hG, fun x =>
        (Lp.coeFn_add (F x) (G x)).trans ((hFe x).add (hGe x))⟩

private theorem stronglyMeasurable_lpSlice (hp : p ≠ ∞)
    {F : T × Ω → ℝ} (hF : Measurable F) (hFp : ∀ x, MemLp (fun ω => F (x,ω)) p P) :
    StronglyMeasurable (fun x => (hFp x).toLp (fun ω => F (x,ω))) := by
  let R := Set.range F ∪ {0}
  let g (n : ℕ) := SimpleFunc.approxOn F hF R 0 (by simp [R]) n
  have hex (n : ℕ) := stronglyMeasurable_simpleSlice P hp (g n)
  choose G hG hGe using hex
  apply stronglyMeasurable_of_tendsto atTop hG
  rw [tendsto_pi_nhds]
  intro x
  apply Lp.tendsto_Lp_of_tendsto_eLpNorm
  have he (n : ℕ) : eLpNorm (⇑(G n x) - fun ω => F (x,ω)) p P =
      eLpNorm (⇑(g n) ∘ Prod.mk x - F ∘ Prod.mk x) p P :=
    eLpNorm_congr_ae ((hGe n x).sub (Filter.EventuallyEq.rfl))
  simp_rw [he]
  have hm : Measurable (F ∘ Prod.mk x) := hF.comp measurable_prodMk_left
  have ht := SimpleFunc.tendsto_approxOn_Lp_eLpNorm hm (s := R) (y₀ := 0)
    (by simp [R]) hp (μ := P)
    (Filter.Eventually.of_forall fun ω => subset_closure (Or.inl ⟨(x,ω), rfl⟩))
    (by simp only [Function.comp_apply, sub_zero]; exact memLp_iff.mp (hFp x))
  exact ht

end Sections

private def lpSetIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : Set Ω) : Lp ℝ p P →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => ∫ ω in S, g ω ∂P
      map_add' := fun g h => by
        rw [integral_congr_ae ((Lp.coeFn_add g h).filter_mono (ae_mono Measure.restrict_le_self))]
        exact integral_add ((Lp.memLp g).integrable Fact.out).integrableOn
          ((Lp.memLp h).integrable Fact.out).integrableOn
      map_smul' := fun c g => by
        change (∫ ω in S, (c • g) ω ∂P) = c • ∫ ω in S, g ω ∂P
        rw [integral_congr_ae ((Lp.coeFn_smul c g).filter_mono (ae_mono Measure.restrict_le_self))]
        exact integral_smul c _ }
    1 (fun g => by
      change ‖∫ ω in S, g ω ∂P‖ ≤ 1 * ‖g‖
      rw [one_mul, Lp.norm_def]
      have hgi := (Lp.memLp g).integrable Fact.out
      have h₁ := eLpNorm_le_eLpNorm_of_exponent_le (f := ⇑g) (μ := P) (p := 1) (q := p) Fact.out
      calc
        ‖∫ ω in S, g ω ∂P‖ ≤ ∫ ω, ‖g ω‖ ∂P :=
          (norm_integral_le_integral_norm _).trans
            (setIntegral_le_integral hgi.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _))
        _ = (eLpNorm g 1 P).toReal := by
          rw [eLpNorm_one_eq_lintegral_enorm hgi.aestronglyMeasurable,
            integral_norm_eq_lintegral_enorm hgi.aestronglyMeasurable]
        _ ≤ _ := ENNReal.toReal_mono (Lp.memLp g).ne h₁)

theorem averaged_moment {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    {ν : Measure T} [IsProbabilityMeasure ν] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : T × Ω → ℝ} (hf : Measurable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {K : ℝ} (hK₀ : 0 ≤ K) (hK : ∀ s, eLpNorm (fun ω => f (s,ω)) p P ≤ ENNReal.ofReal K) :
    (∀ᵐ ω ∂P, Integrable (fun s => f (s,ω)) ν) ∧
      eLpNorm (fun ω => ∫ s, f (s,ω) ∂ν) p P ≤ ENNReal.ofReal K := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  have hFp (s : T) : MemLp (fun ω => f (s,ω)) p P :=
    (hK s).trans_lt ENNReal.ofReal_lt_top
  let F (s : T) := (hFp s).toLp (fun ω => f (s,ω))
  have hF : StronglyMeasurable F := stronglyMeasurable_lpSlice P hpt hf hFp
  have hFn (s : T) : ‖F s‖ ≤ K := by
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hFp s))]
    exact ENNReal.toReal_le_of_le_ofReal hK₀ (hK s)
  have hFi : Integrable F ν :=
    (integrable_const K).mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall hFn)
  have hProd : Integrable f (ν.prod P) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall fun s => (hFp s).integrable hp
    · refine (integrable_const K).mono' (hf.norm.stronglyMeasurable.integral_prod_right'
        (ν := P)).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
      have h := (hFp s).integrable hp
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
        integral_norm_eq_lintegral_enorm h.aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_enorm h.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hK₀
        ((eLpNorm_le_eLpNorm_of_exponent_le hp).trans (hK s))
  let J := ∫ s, F s ∂ν
  have hEq : ⇑J =ᵐ[P] fun ω => ∫ s, f (s,ω) ∂ν := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ ((Lp.memLp J).integrable hp)
      hProd.integral_prod_right (fun S _ _ => ?_)
    change lpSetIntegral P S J = _
    rw [← ContinuousLinearMap.integral_comp_comm (lpSetIntegral P S) hFi]
    have he (s : T) : lpSetIntegral P S (F s) = ∫ ω in S, f (s,ω) ∂P :=
      integral_congr_ae ((MemLp.coeFn_toLp (hFp s)).filter_mono (ae_mono Measure.restrict_le_self))
    simp_rw [he]
    exact integral_integral_swap (hProd.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))
  refine ⟨hProd.prod_left_ae, ?_⟩
  rw [← eLpNorm_congr_ae hEq, ← Lp.enorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((norm_integral_le_of_norm_le (integrable_const K)
    (Filter.Eventually.of_forall hFn)).trans_eq (by simp))

end KPZ.Foundations.HeatDuhamel
