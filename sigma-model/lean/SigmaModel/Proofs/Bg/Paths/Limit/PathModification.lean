module

public import SigmaModel.Proofs.Bg.Paths.Limit.Dyadic

/-!
# `PathModification`

The continuous versions used at L8266 and L8297 follow by summing the
dyadic increments as in L8274–L8276. The original moment bound identifies
the path's evaluations with the given process on the same probability space.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace SigmaModel.Bg

open PathLimitDyadic

private theorem exists_path_of_summable_grid {T : ℝ} (hT : 0 ≤ T) (hT0 : 0 < T)
    {H : Type*} [NormedAddCommGroup H] [CompleteSpace H] (y : Set.Icc (0 : ℝ) T → H)
    (hfinite : ∑' j, maxIncrement hT y j ≠ ⊤) :
    ∃ f : C(Set.Icc (0 : ℝ) T, H), ∀ t,
      Tendsto (fun j => y (grid hT j (floorIndex j t))) atTop (𝓝 (f t)) := by
  have hsucc : ∑' j, maxIncrement hT y (j + 1) ≠ ⊤ := by
    have hsum := hfinite
    rw [tsum_eq_zero_add' ENNReal.summable] at hsum
    exact ((ENNReal.add_ne_top).mp hsum).2
  have hlim (t : Set.Icc (0 : ℝ) T) : ∃ z,
      Tendsto (fun j => y (grid hT j (floorIndex j t))) atTop (𝓝 z) :=
    cauchySeq_tendsto_of_complete
      (cauchySeq_of_edist_le_of_tsum_ne_top _ (floor_edist_succ_le hT hT0 y t) hsucc)
  choose f hf using hlim
  refine ⟨⟨f, ?_⟩, hf⟩
  rw [EMetric.continuous_iff]
  intro t ε hε
  have htail : Tendsto (fun j => 2 * ∑' i, maxIncrement hT y (j + i)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_sum_nat_add _ hfinite
    simp_rw [add_comm] at h
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul h
      (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  obtain ⟨j, hj⟩ := ((tendsto_order.1 htail).2 ε hε).exists
  refine ⟨ENNReal.ofReal (T / 2 ^ j), by positivity, fun s hs => ?_⟩
  have hst : dist t s ≤ T / 2 ^ j := by
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hs
    rw [dist_comm]
    exact hs.le
  exact (near_limit_le hT hT0 (hf t) (hf s) j hst).trans_lt hj

private theorem ae_finite_grid_sum {T : ℝ} (hT : 0 ≤ T) (hT0 : 0 < T)
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} (X : Set.Icc (0 : ℝ) T → Ω → H)
    {p q : ℝ} {C : ℝ≥0} (hp : 0 < p) (hq : 1 < q) (hX : ∀ t, AEMeasurable (X t) P)
    (hmom : ∀ s t, (∫⁻ o, ‖X t o - X s o‖ₑ ^ p ∂P) ≤ C * edist s t ^ q) :
    ∀ᵐ o ∂P, ∑' j, maxIncrement hT (fun t => X t o) j ≠ ⊤ := by
  obtain ⟨v, w, hv, hv1, hw, hw1, hwp, hvv⟩ := geometric_factors p q hp hq
  have hbound := tail_moment hT (fun o t => X t o) hX p q C hp hq hT0 hmom
    v w hv hv1 hw hw1 hwp hvv 0
  simp only [zero_add] at hbound
  have hmeas : AEMeasurable (fun o => (∑' j, maxIncrement hT (fun t => X t o) j) ^ p) P :=
    (AEMeasurable.tsum fun j =>
      maxIncrement_aemeasurable hT (fun o t => X t o) hX j).pow_const p
  have hfin := ae_lt_top' hmeas (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))) hbound)
  filter_upwards [hfin] with o ho
  intro htop
  exact ho.ne (by rw [htop, ENNReal.top_rpow_of_pos hp])

private theorem ae_eq_of_grid_tendsto {T : ℝ} (hT : 0 ≤ T) (hT0 : 0 < T)
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} (X : Set.Icc (0 : ℝ) T → Ω → H)
    {p q : ℝ} {C : ℝ≥0} (hp : 0 < p) (hq : 1 < q) (hX : ∀ t, AEMeasurable (X t) P)
    (hmom : ∀ s t, (∫⁻ o, ‖X t o - X s o‖ₑ ^ p ∂P) ≤ C * edist s t ^ q)
    (t : Set.Icc (0 : ℝ) T) {Z : Ω → H} (hZ : AEMeasurable Z P)
    (hlim : ∀ᵐ o ∂P, Tendsto (fun j => X (grid hT j (floorIndex j t)) o) atTop (𝓝 (Z o))) :
    Z =ᵐ[P] X t := by
  let a (j : ℕ) := grid hT j (floorIndex j t)
  let F (j : ℕ) (o : Ω) := edist (X (a j) o) (X t o) ^ p
  have hF : ∀ j, AEMeasurable (F j) P :=
    fun j => ((hX (a j)).edist (hX t)).pow_const p
  have hFlim : ∀ᵐ o ∂P, liminf (fun j => F j o) atTop = edist (Z o) (X t o) ^ p :=
    hlim.mono fun o ho => ((ho.edist tendsto_const_nhds).ennrpow_const p).liminf_eq
  have hb : ∀ j, (∫⁻ o, F j o ∂P) ≤ C * edist t (a j) ^ q := by
    intro j
    simpa only [F, edist_eq_enorm_sub] using hmom t (a j)
  have hb0 : Tendsto (fun j => (C : ℝ≥0∞) * edist t (a j) ^ q) atTop (𝓝 0) := by
    have ha : Tendsto (fun j => edist t (a j)) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
      simpa only [edist_self] using hconst.edist (tendsto_floorGrid hT hT0 t)
    exact (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos ENNReal.coe_ne_top (by linarith)).comp ha
  have hintegral : (∫⁻ o, edist (Z o) (X t o) ^ p ∂P) = 0 := by
    refine bot_unique ?_
    calc
      (∫⁻ o, edist (Z o) (X t o) ^ p ∂P) = ∫⁻ o, liminf (fun j => F j o) atTop ∂P :=
        lintegral_congr_ae (hFlim.mono fun _ ho => ho.symm)
      _ ≤ liminf (fun j => ∫⁻ o, F j o ∂P) atTop := lintegral_liminf_le' hF
      _ ≤ 0 := by
        rw [← hb0.liminf_eq]
        exact liminf_le_liminf (.of_forall hb)
  have hz := (lintegral_eq_zero_iff' ((hZ.edist (hX t)).pow_const p)).mp hintegral
  filter_upwards [hz] with o ho
  exact edist_eq_zero.mp ((ENNReal.rpow_eq_zero_iff_of_pos hp).mp ho)

private theorem exists_measurable_grid_limit {T : ℝ} (hT : 0 ≤ T) (hT0 : 0 < T)
    {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [CompleteSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {P : Measure Ω}
    (X : Set.Icc (0 : ℝ) T → Ω → H) (hX : ∀ t, AEMeasurable (X t) P)
    (hfin : ∀ᵐ o ∂P, ∑' j, maxIncrement hT (fun t => X t o) j ≠ ⊤) :
    ∃ Y : Ω → C(Set.Icc (0 : ℝ) T, H), Measurable Y ∧
      ∀ᵐ o ∂P, ∀ t, Tendsto (fun j => X (grid hT j (floorIndex j t)) o) atTop (𝓝 (Y o t)) := by
  classical
  let R (j i : ℕ) := (hX (grid hT j i)).mk (X (grid hT j i))
  have hR (j i : ℕ) : Measurable (R j i) := (hX (grid hT j i)).measurable_mk
  have hRae : ∀ᵐ o ∂P, ∀ j i, X (grid hT j i) o = R j i o :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => (hX (grid hT j i)).ae_eq_mk
  have hgood : ∀ᵐ o ∂P,
      (∑' j, maxIncrement hT (fun t => X t o) j ≠ ⊤) ∧
        (∀ j i, X (grid hT j i) o = R j i o) := hfin.and hRae
  obtain ⟨G, hGae, hG, hgood⟩ := hgood.exists_measurable_mem
  have hexists (o : Ω) : ∃ y : C(Set.Icc (0 : ℝ) T, H), ∀ t,
      Tendsto (fun j => if o ∈ G then R j (floorIndex j t) o else 0) atTop (𝓝 (y t)) := by
    by_cases ho : o ∈ G
    · obtain ⟨y, hy⟩ := exists_path_of_summable_grid hT hT0 (fun t => X t o) (hgood o ho).1
      refine ⟨y, fun t => ?_⟩
      simpa only [ite_eq_left ho, ← (hgood o ho).2] using hy t
    · exact ⟨ContinuousMap.const _ 0, fun t => by simp [ho]⟩
  choose Y hY using hexists
  refine ⟨Y, ContinuousMap.measurable_iff_eval.mpr (fun t => ?_), ?_⟩
  · exact measurable_of_tendsto_metrizable
      (fun j => (hR j (floorIndex j t)).ite hG measurable_const)
      (tendsto_pi_nhds.mpr fun o => hY o t)
  · filter_upwards [hGae] with o ho t
    simpa only [ite_eq_left ho, ← (hgood o ho).2] using hY o t

/-- A measurable continuous modification for the increment bound used at L8266 and L8297. -/
theorem PathModification.proof : PathModification.Stmt := by
  intro Ω H _ _ _ _ _ _ _ P _ T hT I X p q C hp hq hX hmom
  rcases hT.eq_or_lt with hzero | hT0
  · let t₀ : I := ⟨0, le_rfl, hT⟩
    have ht (t : I) : t = t₀ := by
      apply Subtype.ext
      exact le_antisymm (t.2.2.trans hzero.ge) t.2.1
    have hconst : Measurable (ContinuousMap.const I : H → C(I, H)) :=
      ContinuousMap.measurable_iff_eval.mpr fun _ => measurable_id
    refine ⟨fun o => ContinuousMap.const I (X t₀ o), hconst.comp_aemeasurable (hX t₀), fun t => ?_⟩
    rw [ht t]
    exact Filter.EventuallyEq.rfl
  · have hfin := ae_finite_grid_sum hT hT0 X hp hq hX hmom
    obtain ⟨Y, hY, hlim⟩ := exists_measurable_grid_limit hT hT0 X hX hfin
    refine ⟨Y, hY.aemeasurable, fun t => ?_⟩
    exact ae_eq_of_grid_tendsto hT hT0 X hp hq hX hmom t
      (((ContinuousMap.measurable_eval t).comp hY).aemeasurable) (hlim.mono fun _ ho => ho t)

end SigmaModel.Bg
