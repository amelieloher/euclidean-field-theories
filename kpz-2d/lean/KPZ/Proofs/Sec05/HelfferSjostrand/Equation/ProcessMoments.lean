module

public import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Process
import KPZ.Proofs.Sec05.HelfferSjostrand.Equation.Moments

/-!
# Moment bounds and continuity of the tangent drift

The drift in the two tested processes of (2.4) is a continuous, polynomially bounded function
of the spatial derivatives of the two heights through order two.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace KPZ.HelfferSjostrand.Equation

open Foundations Foundations.FlowExistence

attribute [local instance] secondCountable_spatialJets

private theorem enorm_prod_pow_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : E × F) (p : ℕ) : ‖x‖ₑ ^ p ≤ ‖x.1‖ₑ ^ p + ‖x.2‖ₑ ^ p := by
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · have hn : ‖x‖ = ‖x.2‖ := max_eq_right h
    rw [← ofReal_norm, hn, ofReal_norm]
    exact le_add_self
  · have hn : ‖x‖ = ‖x.1‖ := max_eq_left h
    rw [← ofReal_norm, hn, ofReal_norm]
    exact le_self_add

namespace TangentPaths

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {h : Height} {a : PeriodicHeight l}

variable (U : TangentPaths P η d v ξ h a)

private theorem jets_moments (hstart : SmoothStart.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) (T : ℝ) (p : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∫⁻ ω, ‖U.jets (t, ω)‖ₑ ^ p ∂P ≤ C := by
  obtain ⟨C, hC, hC'⟩ := jets_moment hstart hd hv hdl hlt hξ U.periodic U.smooth
    U.H_measurable U.H_smooth U.H_ae T p
  obtain ⟨D, hD, hD'⟩ := jets_moment hstart hd hv hdl hlt hξ U.periodicShift U.smoothShift
    U.HShift_measurable U.HShift_smooth U.HShift_ae T p
  refine ⟨C + D, ENNReal.add_ne_top.mpr ⟨hC, hD⟩, fun t ht => ?_⟩
  have hm₀ : Measurable (fun ω => jetsOn l (U.H (t, ω))) := (measurable_jetsOn l).comp
    (U.H_measurable.comp ((measurable_const (a := t)).prodMk measurable_id))
  have hnorm : Continuous (fun J : SpatialJets l => ‖J‖ₑ) := by
    simp only [← ofReal_norm]
    exact ENNReal.continuous_ofReal.comp (continuous_norm (E := SpatialJets l))
  have hm : Measurable (fun ω => ‖jetsOn l (U.H (t, ω))‖ₑ ^ p) :=
    (hnorm.measurable.comp hm₀).pow_const p
  calc
    (∫⁻ ω, ‖U.jets (t, ω)‖ₑ ^ p ∂P) ≤
        ∫⁻ ω, ‖jetsOn l (U.H (t, ω))‖ₑ ^ p + ‖jetsOn l (U.HShift (t, ω))‖ₑ ^ p ∂P :=
      lintegral_mono fun ω => enorm_prod_pow_le (U.jets (t, ω)) _
    _ ≤ _ := by
      rw [lintegral_add_left hm]
      exact add_le_add (hC' t ht) (hD' t ht)

private theorem jets_tendsto_initial (hstart : SmoothStart.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P) :
    TendstoInMeasure P (fun t ω => U.jets (t, ω)) (𝓝[>] 0)
      (fun _ => (jetsOn l h, jetsOn l U.hShift)) := by
  have hmU (t : ℝ) : Measurable (fun ω => U.jets (t, ω)) :=
    U.jets_measurable.comp ((measurable_const (a := t)).prodMk measurable_id)
  let V : Ω → PairJets l := fun _ => (jetsOn l h, jetsOn l U.hShift)
  change TendstoInMeasure P (fun t ω => U.jets (t, ω)) (𝓝[>] 0) V
  have hV : AEStronglyMeasurable V P := aestronglyMeasurable_const
  refine tendstoInMeasure_of_square (E := PairJets l) (U := fun t ω => U.jets (t, ω))
    (V := V) (fun t => (hmU t).aestronglyMeasurable) hV ?_
  have h₁ := jets_square_start hstart hd hv hdl hlt hξ U.periodic U.smooth
    U.H_measurable U.H_smooth (fun t ht => U.H_ae t ht.le)
  have h₂ := jets_square_start hstart hd hv hdl hlt hξ U.periodicShift U.smoothShift
    U.HShift_measurable U.HShift_smooth (fun t ht => U.HShift_ae t ht.le)
  have ht := h₁.add h₂
  rw [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
  intro t
  let g (ω : Ω) := jetsOn l (U.H (t, ω)) - jetsOn l h
  let g' (ω : Ω) := jetsOn l (U.HShift (t, ω)) - jetsOn l U.hShift
  change (∫⁻ ω, ‖(g ω, g' ω)‖ₑ ^ 2 ∂P) ≤ (∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P) + ∫⁻ ω, ‖g' ω‖ₑ ^ 2 ∂P
  have hm : Measurable g := (((measurable_jetsOn l).comp U.H_measurable).comp
    ((measurable_const (a := t)).prodMk measurable_id)).sub_const _
  have hnorm : Continuous (fun J : SpatialJets l => ‖J‖ₑ) := by
    simp only [← ofReal_norm]
    exact ENNReal.continuous_ofReal.comp (continuous_norm (E := SpatialJets l))
  have hm' : Measurable (fun ω => ‖g ω‖ₑ ^ 2) := (hnorm.measurable.comp hm).pow_const 2
  rw [← lintegral_add_left hm']
  exact lintegral_mono fun ω => enorm_prod_pow_le (g ω, g' ω) _

/-- Uniform moments of a polynomially bounded observation of the two heights. -/
public theorem observation_moments (hstart : SmoothStart.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    {E : Type*} [NormedAddCommGroup E] {G : PairJets l → E}
    {C : ℝ} (hC : 0 ≤ C) (N : ℕ) (hG : ∀ J, ‖G J‖ ≤ C * (1 + ‖J‖) ^ N) (T : ℝ) (p : ℕ) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ t ∈ Icc 0 T, ∫⁻ ω, ‖G (U.jets (t, ω))‖ₑ ^ p ∂P ≤ M := by
  obtain ⟨A, hA, hAb⟩ := U.jets_moments hstart hd hv hdl hlt hξ T (N * p)
  refine ⟨ENNReal.ofReal ((C * 2 ^ N) ^ p) * (1 + A), by finiteness, fun t ht => ?_⟩
  have hm := U.jets_measurable.comp ((measurable_const (a := t)).prodMk measurable_id)
  exact (lintegral_polynomial_bound hC N p hm (ae_of_all _ fun _ => hG _)).trans (by
    gcongr
    exact hAb t ht)

private theorem translated_polynomial_bound {A E : Type*} [NormedAddCommGroup A]
    [NormedAddCommGroup E] {G : A → E} {C : ℝ} {N : ℕ}
    (hG : ∀ J, ‖G J‖ ≤ C * (1 + ‖J‖) ^ N) (B : E) (J : A) :
    ‖G J - B‖ ≤ (C + ‖B‖) * (1 + ‖J‖) ^ N := calc
  ‖G J - B‖ ≤ ‖G J‖ + ‖B‖ := norm_sub_le _ _
  _ ≤ C * (1 + ‖J‖) ^ N + ‖B‖ * (1 + ‖J‖) ^ N :=
    add_le_add (hG J) (le_mul_of_one_le_right (norm_nonneg B)
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg J))))
  _ = _ := by rw [add_mul]

/-- Mean-square continuity for a continuous observable of the two jet fields at the initial time. -/
public theorem observation_square_initial (hstart : SmoothStart.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {G : PairJets l → E} (hGc : Continuous G) {C : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (hG : ∀ J, ‖G J‖ ≤ C * (1 + ‖J‖) ^ N) :
    Tendsto (fun t => ∫⁻ ω, ‖G (U.jets (t, ω)) - G (jetsOn l h, jetsOn l U.hShift)‖ₑ ^ 2 ∂P)
      (𝓝[>] 0) (𝓝 0) := by
  let V : PairJets l := (jetsOn l h, jetsOn l U.hShift)
  let B : E := G V
  have hb : ∀ J : PairJets l, ‖G J - B‖ ≤ (C + ‖B‖) * (1 + ‖J‖) ^ N :=
    translated_polynomial_bound (A := PairJets l) (G := G) (C := C) (N := N) hG B
  obtain ⟨M, hM, hMb⟩ := U.observation_moments (G := fun J => G J - B) hstart
    hd hv hdl hlt hξ (add_nonneg hC (norm_nonneg B)) N hb 1 4
  have hm (t : ℝ) : Measurable (fun ω => G (U.jets (t, ω))) :=
    hGc.measurable.comp (U.jets_measurable.comp ((measurable_const (a := t)).prodMk measurable_id))
  have hV : Measurable (fun _ : Ω => G V) := measurable_const
  have hMem : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Icc 0 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with t ht ht'
    exact ⟨(show 0 < t from ht).le, (show t < 1 from ht').le⟩
  have hmb : ∀ᶠ t : ℝ in 𝓝[>] 0, ∫⁻ ω, ‖G (U.jets (t, ω)) - G V‖ₑ ^ 4 ∂P ≤ M :=
    hMem.mono hMb
  apply tendsto_of_subseq_tendsto
  intro q hq
  have hp := U.jets_tendsto_initial hstart hd hv hdl hlt hξ
  obtain ⟨k, hk, ha⟩ := (hp.comp hq).exists_seq_tendsto_ae
  refine ⟨k, ?_⟩
  have hqa : ∀ᵐ ω ∂P, Tendsto (fun n => G (U.jets (q (k n), ω))) atTop (𝓝 B) :=
    ha.mono fun ω hw => (hGc.tendsto V).comp hw
  have hbm : ∀ᶠ n in atTop, ∫⁻ ω, ‖G (U.jets (q (k n), ω)) - B‖ₑ ^ 4 ∂P ≤ M :=
    (hq.comp hk.tendsto_atTop).eventually hmb
  exact square_tendsto_of_ae (fun n => hm (q (k n))) hV hM hbm hqa

private theorem enorm_sub_four_le {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x - y‖ₑ ^ 4 ≤ 8 * (‖x‖ₑ ^ 4 + ‖y‖ₑ ^ 4) := by
  have h : ‖x - y‖ ^ 4 ≤ 8 * (‖x‖ ^ 4 + ‖y‖ ^ 4) := calc
    ‖x - y‖ ^ 4 ≤ (‖x‖ + ‖y‖) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
    _ ≤ (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (add_sq_le) _
    _ = 4 * (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 := by ring
    _ ≤ _ := by
      have H := add_sq_le (a := ‖x‖ ^ 2) (b := ‖y‖ ^ 2)
      nlinarith only [H]
  have H := ENNReal.ofReal_le_ofReal h
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _),
    ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm] using H

/-- Mean-square continuity on `[0, T]` of a continuous, polynomially bounded observable of the two
tuples of spatial derivatives. -/
public theorem observation_square_continuous (hstart : SmoothStart.Stmt) (hd : 0 < d) (hv : 0 ≤ v)
    (hdl : ENNReal.ofReal d ≤ l) (hlt : l < ⊤) (hξ : IsRegularWhiteNoise l ξ P)
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {G : PairJets l → E} (hGc : Continuous G) {C : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (hG : ∀ J, ‖G J‖ ≤ C * (1 + ‖J‖) ^ N) {t T : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun s => ∫⁻ ω, ‖G (U.jets (s, ω)) - G (U.jets (t, ω))‖ₑ ^ 2 ∂P)
      (𝓝[Icc 0 T] t) (𝓝 0) := by
  let X (s : ℝ) (ω : Ω) : E := G (U.jets (s, ω))
  change Tendsto (fun s => ∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ 2 ∂P) (𝓝[Icc 0 T] t) (𝓝 0)
  rcases ht.1.eq_or_lt with rfl | htpos
  · have he (ω : Ω) : X 0 ω = G (jetsOn l h, jetsOn l U.hShift) := by
      unfold X jets H HShift startedHeight
      simp only [lt_irrefl, ite_false]
    simp_rw [he]
    change Tendsto (fun s => ∫⁻ ω, ‖X s ω - G (jetsOn l h, jetsOn l U.hShift)‖ₑ ^ 2 ∂P)
      (𝓝[Icc 0 T] 0) (𝓝 0)
    have hset : Icc (0 : ℝ) T = {0} ∪ Ioc 0 T := by
      ext r
      simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
      constructor
      · rintro ⟨hr, hT⟩
        rcases hr.eq_or_lt with h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨h, hT⟩
      · rintro (rfl | ⟨hr, hT⟩)
        · exact ⟨le_rfl, ht.2⟩
        · exact ⟨hr.le, hT⟩
    rw [hset, nhdsWithin_union, tendsto_sup]
    refine ⟨?_, ?_⟩
    · rw [nhdsWithin_singleton, tendsto_pure_left]
      simp only [he, sub_self, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero]
      exact fun _ hs => mem_of_mem_nhds hs
    · exact (U.observation_square_initial (G := G) hstart hd hv hdl hlt hξ
        hGc hC N hG).mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)
  · obtain ⟨M, hM, hMb⟩ := U.observation_moments (G := G) hstart hd hv hdl hlt hξ hC N hG T 4
    have hm (s : ℝ) : Measurable (X s) :=
      hGc.measurable.comp (U.jets_measurable.comp
        ((measurable_const (a := s)).prodMk measurable_id))
    refine square_tendsto_of_ae hm (hm t) (M := 8 * (M + M)) (by finiteness) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      calc
        (∫⁻ ω, ‖X s ω - X t ω‖ₑ ^ 4 ∂P) ≤
            ∫⁻ ω, 8 * (‖X s ω‖ₑ ^ 4 + ‖X t ω‖ₑ ^ 4) ∂P :=
          lintegral_mono fun ω => enorm_sub_four_le _ _
        _ ≤ _ := by
          have hm₁ : Measurable (fun ω => ‖X s ω‖ₑ ^ 4) := (hm s).enorm.pow_const _
          have hm₂ : Measurable (fun ω => ‖X t ω‖ₑ ^ 4) := (hm t).enorm.pow_const _
          have hma : Measurable (fun ω => ‖X s ω‖ₑ ^ 4 + ‖X t ω‖ₑ ^ 4) := hm₁.add hm₂
          rw [lintegral_const_mul _ hma, lintegral_add_left hm₁]
          gcongr
          · exact hMb s hs
          · exact hMb t ht
    · exact ae_of_all _ fun ω => ((hGc.tendsto _).comp
        ((U.jets_continuousOn ω).continuousAt (Ioi_mem_nhds htpos))).mono_left nhdsWithin_le_nhds

end TangentPaths

end KPZ.HelfferSjostrand.Equation
