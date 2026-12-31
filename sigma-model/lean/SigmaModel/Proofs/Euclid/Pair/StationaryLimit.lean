module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stationary limits of synchronous contractions
P2:L2570. Fixed marginals give tightness. Bounded Lipschitz tests suffice
to pass to a stationary limit.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace SigmaModel.EuclidPair

noncomputable section

variable {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace Ω]

/-- The law of a random update from an independent initial state. -/
def advance (η : ProbabilityMeasure Ω) (F : S × Ω → S) (_hF : Measurable F)
    (ρ : ProbabilityMeasure S) : ProbabilityMeasure S := by
  let μ := (ρ : Measure S).prod (η : Measure Ω)
  have : IsProbabilityMeasure μ := inferInstance
  exact ⟨μ.map F, inferInstance⟩

omit [MetricSpace S] [BorelSpace S] in
theorem advance_measure (η : ProbabilityMeasure Ω) (F : S × Ω → S) (hF : Measurable F)
    (ρ : ProbabilityMeasure S) :
    ((advance η F hF ρ : ProbabilityMeasure S) : Measure S) =
      ((ρ : Measure S).prod (η : Measure Ω)).map F := by
  unfold advance
  rfl

omit [MetricSpace S] [BorelSpace S] in
theorem advance_lintegral (η : ProbabilityMeasure Ω) (F : S × Ω → S)
    (hF : Measurable F) (ρ : ProbabilityMeasure S) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(advance η F hF ρ : Measure S) =
      ∫⁻ z, ∫⁻ ξ, f (F (z,ξ)) ∂(η : Measure Ω) ∂(ρ : Measure S) := by
  rw [advance_measure, lintegral_map hf hF]
  exact lintegral_prod _ (hf.comp hF).aemeasurable

theorem advance_integral (η : ProbabilityMeasure Ω) (F : S × Ω → S)
    (hF : Measurable F) (ρ : ProbabilityMeasure S) (f : BoundedContinuousFunction S ℝ) :
    ∫ z, f z ∂(advance η F hF ρ : Measure S) =
      ∫ z, ∫ ξ, f (F (z,ξ)) ∂(η : Measure Ω) ∂(ρ : Measure S) := by
  have hi : Integrable (fun z => f (F z)) ((ρ : Measure S).prod (η : Measure Ω)) := by
    apply Integrable.comp_measurable _ hF
    exact f.integrable _
  rw [advance_measure, integral_map hF.aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  exact integral_prod _ hi

omit [MetricSpace S] [BorelSpace S] in
/-- Semigroup property from the pointwise restart law. -/
theorem advance_comp (η : ProbabilityMeasure Ω) (F G H : S × Ω → S)
    (hF : Measurable F) (hG : Measurable G) (hH : Measurable H)
    (h : ∀ z, (η : Measure Ω).map (fun ξ => H (z,ξ)) =
      ((η : Measure Ω).prod (η : Measure Ω)).map (fun p => G (F (z,p.1),p.2)))
    (ρ : ProbabilityMeasure S) :
    advance η H hH ρ = advance η G hG (advance η F hF ρ) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun z => ∫⁻ ξ, f (G (z,ξ)) ∂(η : Measure Ω)) :=
    (hf.comp hG).lintegral_prod_right'
  rw [advance_lintegral _ _ _ _ hf, advance_lintegral _ _ _ _ hf,
    advance_lintegral _ _ _ _ hm]
  apply lintegral_congr
  intro z
  have ha : Measurable (fun ξ => H (z,ξ)) := hH.comp measurable_prodMk_left
  have hb : Measurable (fun p : Ω × Ω => G (F (z,p.1),p.2)) :=
    hG.comp ((hF.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  rw [← lintegral_map hf ha, h z, lintegral_map hf hb]
  exact lintegral_prod _ (hf.comp (hG.comp ((hF.comp
    (measurable_const.prodMk measurable_fst)).prodMk measurable_snd))).aemeasurable

/-- The noise-average of a bounded Lipschitz function is bounded and Lipschitz. -/
theorem average_test_lipschitz (η : ProbabilityMeasure Ω) (F : S × Ω → S)
    (hF : Measurable F) {K : ℝ≥0} (hK : ∀ ξ, LipschitzWith K (fun z => F (z,ξ)))
    (f : BoundedContinuousFunction S ℝ) {L : ℝ≥0} (hL : LipschitzWith L f) :
    LipschitzWith (L*K) (fun z => ∫ ξ, f (F (z,ξ)) ∂(η : Measure Ω)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z u
  have hi (z : S) : Integrable (fun ξ => f (F (z,ξ))) (η : Measure Ω) :=
    (f.integrable _).comp_measurable (hF.comp measurable_prodMk_left)
  rw [Real.dist_eq, ← integral_sub (hi z) (hi u), ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ ξ, ‖f (F (z,ξ)) - f (F (u,ξ))‖ ∂(η : Measure Ω) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ω, (L : ℝ) * ((K : ℝ) * dist z u) ∂(η : Measure Ω) := by
      apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const _)
      filter_upwards with ξ
      rw [← dist_eq_norm]
      exact (hL.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left ((hK ξ).dist_le_mul _ _) L.coe_nonneg)
    _ = _ := by simp [mul_assoc]

omit [MeasurableSpace S] [BorelSpace S] in
theorem average_test_bound (η : ProbabilityMeasure Ω) (F : S × Ω → S)
    (f : BoundedContinuousFunction S ℝ) (z : S) :
    ‖∫ ξ, f (F (z,ξ)) ∂(η : Measure Ω)‖ ≤ ‖f‖ := by
  calc
    _ ≤ ∫ ξ, ‖f (F (z,ξ))‖ ∂(η : Measure Ω) := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ω, ‖f‖ ∂(η : Measure Ω) :=
      integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const _)
        (.of_forall fun ξ => f.norm_coe_le_norm (F (z,ξ)))
    _ = _ := by simp

/-- Weak continuity of a random update that is uniformly Lipschitz in its state. -/
theorem advance_tendsto {J : Type*} {l : Filter J} [l.IsCountablyGenerated]
    (η : ProbabilityMeasure Ω) (F : S × Ω → S) (hF : Measurable F)
    {K : ℝ≥0} (hK : ∀ ξ, LipschitzWith K (fun z => F (z,ξ)))
    {ρs : J → ProbabilityMeasure S} {ρ : ProbabilityMeasure S}
    (hr : Tendsto ρs l (𝓝 ρ)) :
    Tendsto (fun j => advance η F hF (ρs j)) l (𝓝 (advance η F hF ρ)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro f hf ⟨L,hL⟩
  let g : BoundedContinuousFunction S ℝ := ⟨⟨f,hL.continuous⟩,hf⟩
  have hLg : LipschitzWith L g := hL
  let k : S → ℝ := fun z => ∫ ξ, g (F (z,ξ)) ∂(η : Measure Ω)
  have hlip : LipschitzWith (L*K) k := average_test_lipschitz η F hF hK g hLg
  have hb : ∃ C : ℝ, ∀ z u, dist (k z) (k u) ≤ C := by
    refine ⟨2*‖g‖, fun z u => ?_⟩
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      linarith [average_test_bound η F g z, average_test_bound η F g u])
  have hh := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hr) k hb ⟨_,hlip⟩
  change Tendsto (fun j => ∫ z, g z ∂(advance η F hF (ρs j) : Measure S)) l
    (𝓝 (∫ z, g z ∂(advance η F hF ρ : Measure S)))
  simp_rw [advance_integral]
  exact hh

/-- Two arbitrary initial laws become indistinguishable in bounded Lipschitz
tests when the common random updates contract to zero. -/
theorem advance_difference_tendsto (η : ProbabilityMeasure Ω)
    (F : ℕ → S × Ω → S) (hF : ∀ n, Measurable (F n))
    (K : ℕ → ℝ≥0) (hK : ∀ n ξ, LipschitzWith (K n) (fun z => F n (z,ξ)))
    (hlim : Tendsto (fun n => (K n : ℝ)) atTop (𝓝 0))
    (ρ σ : ProbabilityMeasure S) (f : BoundedContinuousFunction S ℝ)
    {L : ℝ≥0} (hL : LipschitzWith L f) :
    Tendsto (fun n => (∫ z, f z ∂(advance η (F n) (hF n) ρ : Measure S)) -
      ∫ z, f z ∂(advance η (F n) (hF n) σ : Measure S)) atTop (𝓝 0) := by
  let k (n : ℕ) (z : S) := ∫ ξ, f (F n (z,ξ)) ∂(η : Measure Ω)
  have hk (n : ℕ) : LipschitzWith (L*K n) (k n) :=
    average_test_lipschitz η (F n) (hF n) (hK n) f hL
  have hb (n : ℕ) (z : S) : ‖k n z‖ ≤ ‖f‖ := average_test_bound η (F n) f z
  let μ := (ρ : Measure S).prod (σ : Measure S)
  let D (n : ℕ) (z : S × S) := k n z.1 - k n z.2
  have hD (n : ℕ) : Measurable (D n) :=
    ((hk n).continuous.measurable.comp measurable_fst).sub
      ((hk n).continuous.measurable.comp measurable_snd)
  have hbound (n : ℕ) (z : S × S) : ‖D n z‖ ≤ 2*‖f‖ :=
    (norm_sub_le _ _).trans (by linarith [hb n z.1, hb n z.2])
  have hp (z : S × S) : Tendsto (fun n => D n z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) ?_
      (show Tendsto (fun n => (L : ℝ) * (K n : ℝ) * dist z.1 z.2) atTop (𝓝 0) by
        simpa using ((tendsto_const_nhds (x := (L : ℝ))).mul hlim).mul_const (dist z.1 z.2))
    intro n
    simpa only [D, ← dist_eq_norm, NNReal.coe_mul] using (hk n).dist_le_mul z.1 z.2
  have ht := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
    (fun _ => 2*‖f‖) (fun n => (hD n).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall (hbound n)) (.of_forall hp)
  simp only [integral_zero] at ht
  have hi (n : ℕ) : Integrable (D n) μ := by
    apply Integrable.mono' (integrable_const (2*‖f‖)) (hD n).aestronglyMeasurable
    exact .of_forall (hbound n)
  have hi' (n : ℕ) (ν : ProbabilityMeasure S) : Integrable (k n) (ν : Measure S) :=
    Integrable.mono' (integrable_const ‖f‖) (hk n).continuous.measurable.aestronglyMeasurable
      (.of_forall (hb n))
  have he (n : ℕ) : ∫ z, D n z ∂μ =
      (∫ z, k n z ∂(ρ : Measure S)) - ∫ z, k n z ∂(σ : Measure S) := by
    rw [integral_prod _ (hi n)]
    simp only [D, integral_sub (integrable_const _) (hi' n σ),
      integral_const, probReal_univ, one_smul]
    rw [integral_sub (hi' n ρ) (integrable_const _)]
    simp
  simp_rw [advance_integral]
  simpa only [he, k] using ht

/-- Any sequence with fixed marginals on Polish spaces has a weakly convergent
subsequence, with the same marginals in the limit. -/
theorem coupling_subsequence {A B : Type*} [MetricSpace A] [MetricSpace B]
    [CompleteSpace A] [CompleteSpace B] [SecondCountableTopology A] [SecondCountableTopology B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B)
    (ρ : ℕ → ProbabilityMeasure (A × B))
    (hμ : ∀ n, (ρ n).map Prod.fst = μ) (hν : ∀ n, (ρ n).map Prod.snd = ν) :
    ∃ ρ₀ : ProbabilityMeasure (A × B), ∃ a : ℕ → ℕ, StrictMono a ∧
      Tendsto (ρ ∘ a) atTop (𝓝 ρ₀) ∧ ρ₀.map Prod.fst = μ ∧ ρ₀.map Prod.snd = ν := by
  have ht : IsTightMeasureSet {((r : ProbabilityMeasure (A × B)) : Measure (A × B)) |
      r ∈ range ρ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hε' : 0 < ε / 2 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
    obtain ⟨K,hK,hKm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (μ : Measure A))) (ε/2) hε'
    obtain ⟨L,hL,hLm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (isTightMeasureSet_singleton (μ := (ν : Measure B))) (ε/2) hε'
    refine ⟨K ×ˢ L, hK.prod hL, ?_⟩
    rintro _ ⟨r,⟨n,rfl⟩,rfl⟩
    calc
      _ ≤ (ρ n : Measure (A × B)) (Prod.fst ⁻¹' Kᶜ ∪ Prod.snd ⁻¹' Lᶜ) := by
        apply measure_mono
        intro z hz
        by_cases hk : z.1 ∈ K
        · exact Or.inr (fun hl => hz ⟨hk,hl⟩)
        · exact Or.inl hk
      _ ≤ (ρ n : Measure (A × B)) (Prod.fst ⁻¹' Kᶜ) +
          (ρ n : Measure (A × B)) (Prod.snd ⁻¹' Lᶜ) := measure_union_le _ _
      _ ≤ ε/2 + ε/2 := by
        rw [← Measure.map_apply measurable_fst hK.isClosed.measurableSet.compl,
          ← Measure.map_apply measurable_snd hL.isClosed.measurableSet.compl,
          ← ProbabilityMeasure.toMeasure_map, ← ProbabilityMeasure.toMeasure_map,
          hμ n, hν n]
        exact add_le_add (hKm _ (mem_singleton _)) (hLm _ (mem_singleton _))
      _ = ε := ENNReal.add_halves _
  obtain ⟨r,_,a,ha,hr⟩ := (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  refine ⟨r,a,ha,hr,?_,?_⟩
  · have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hr continuous_fst
    simp only [Function.comp_apply, hμ] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hr continuous_snd
    simp only [Function.comp_apply, hν] at h
    exact tendsto_nhds_unique h tendsto_const_nhds

/-- A weak cluster point of a contracting random semigroup orbit is invariant. -/
theorem cluster_stationary (η : ProbabilityMeasure Ω)
    (F : ℝ → S × Ω → S) (hm : ∀ t, Measurable (F t))
    (K : ℝ → ℝ≥0) (hK : ∀ t ≥ 0, ∀ ξ, LipschitzWith (K t) (fun z => F t (z,ξ)))
    (hlim : Tendsto (fun n : ℕ => (K n : ℝ)) atTop (𝓝 0))
    (hsem : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ ρ : ProbabilityMeasure S,
      advance η (F (s+t)) (hm (s+t)) ρ =
        advance η (F t) (hm t) (advance η (F s) (hm s) ρ))
    (ρ r : ProbabilityMeasure S) {a : ℕ → ℕ} (ha : StrictMono a)
    (hr : Tendsto (fun n => advance η (F (a n)) (hm (a n)) ρ) atTop (𝓝 r))
    (t : ℝ) (ht : 0 ≤ t) :
    advance η (F t) (hm t) r = r := by
  let u (n : ℕ) := advance η (F (a n)) (hm (a n)) ρ
  let v (n : ℕ) := advance η (F (a n)) (hm (a n)) (advance η (F t) (hm t) ρ)
  have he (n : ℕ) : v n = advance η (F t) (hm t) (u n) := by
    dsimp [u,v]
    rw [← hsem t (a n) ht (Nat.cast_nonneg _), add_comm,
      hsem (a n) t (Nat.cast_nonneg _) ht]
  have hv : Tendsto v atTop (𝓝 (advance η (F t) (hm t) r)) := by
    change Tendsto (fun n => v n) atTop _
    simp_rw [he]
    exact advance_tendsto η (F t) (hm t) (hK t ht) hr
  have hv' : Tendsto v atTop (𝓝 r) := by
    apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
    intro f hf ⟨L,hL⟩
    let g : BoundedContinuousFunction S ℝ := ⟨⟨f,hL.continuous⟩,hf⟩
    have hh := (advance_difference_tendsto η (fun n : ℕ => F n) (fun n => hm n)
      (fun n => K n) (fun n => hK n (Nat.cast_nonneg _)) hlim
      (advance η (F t) (hm t) ρ) ρ g hL).comp ha.tendsto_atTop
    have hh' := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hr) f hf ⟨L,hL⟩
    have heq : (fun n => ∫ z, f z ∂(v n : Measure S)) =
        fun n => ((∫ z, g z ∂(v n : Measure S)) - ∫ z, g z ∂(u n : Measure S)) +
          ∫ z, f z ∂(u n : Measure S) := by
      funext n
      have hfg : (⇑g : S → ℝ) = f := rfl
      simp only [hfg]
      ring
    rw [heq]
    have hd : Tendsto (fun n => (∫ z, g z ∂(v n : Measure S)) -
        ∫ z, g z ∂(u n : Measure S)) atTop (𝓝 0) := hh
    simpa only [zero_add] using hd.add hh'
  exact tendsto_nhds_unique hv hv'

end

end SigmaModel.EuclidPair


