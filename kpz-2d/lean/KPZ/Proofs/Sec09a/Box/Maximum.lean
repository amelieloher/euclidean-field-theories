module

public import KPZ.Proofs.Sec09a.Box.Density
public import KPZ.Proofs.Sec09a.Box.Select
public import KPZ.Proofs.Sec09a.Box.Slabs
import KPZ.Proofs.Foundations.TwoEnded.Convex
import KPZ.Proofs.Sec08.Rough.Height

/-!
# Lemma 9.4: the maximum over the squares and the two outer heights

From the proof of Lemma 9.4: "Let `M` be the maximum on their product of
`𝔉_{t,2t}`, attained at `(x,y)` chosen from the middle noise alone. … Given the middle noise both
outer heights have the law of `𝔉_t`. … both exceed … with conditional probability at least `7/8`."

Here the middle slab is `[0,t]` (the cuts are `-t, 0, t, 2t`) and the maximiser is replaced by the
first term of a dense sequence of the product of the squares at which `𝔉_{0,t}` exceeds the level
(`Select.lean`). `maximum_outer` bounds the probability that the maximum exceeds the level by
`8/7` times the probability that some term of the sequence exceeds it while both outer heights are
at least `ℓ`, where `P[𝔉_t < ℓ] ≤ 1/16`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Box

private theorem seven_eighths {a b : ℝ≥0∞} (ha : a ≠ ⊤)
    (h : a ≤ b + a * (1 / 16) + a * (1 / 16)) : 7 / 8 * a ≤ b := by
  rcases eq_or_ne b ⊤ with hb | hb
  · simp [hb]
  have h16 : (1 / 16 : ℝ≥0∞) ≠ ⊤ := by simp
  have hfin : b + a * (1 / 16) + a * (1 / 16) ≠ ⊤ := by finiteness
  have := (ENNReal.toReal_le_toReal ha hfin).2 h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add hb (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_div] at this
  rw [← ENNReal.toReal_le_toReal (by finiteness) hb, ENNReal.toReal_mul, ENNReal.toReal_div]
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat] at this ⊢
  linarith

/-- The sum over the first-exceedance events: the abstract probabilistic step. -/
theorem core_sum {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G FL FR : ℕ → Ω → ℝ) (hG : ∀ j, Measurable (G j)) (hFL : ∀ j, Measurable (FL j))
    (hFR : ∀ j, Measurable (FR j)) (Lv ℓ : ℝ)
    (hLind : ∀ m, P (firstExceed G Lv m ∩ {ω | FL m ω < ℓ}) =
      P (firstExceed G Lv m) * P {ω | FL m ω < ℓ})
    (hRind : ∀ m, P (firstExceed G Lv m ∩ {ω | FR m ω < ℓ}) =
      P (firstExceed G Lv m) * P {ω | FR m ω < ℓ})
    (hLp : ∀ m, P {ω | FL m ω < ℓ} ≤ 1 / 16) (hRp : ∀ m, P {ω | FR m ω < ℓ} ≤ 1 / 16) :
    7 / 8 * P {ω | ∃ m, Lv < G m ω} ≤
      P {ω | ∃ m, Lv < G m ω ∧ ℓ ≤ FL m ω ∧ ℓ ≤ FR m ω} := by
  set H := firstExceed G Lv with hH
  have hHm : ∀ m, MeasurableSet (H m) := measurableSet_firstExceed hG Lv
  have hHd := pairwise_disjoint_firstExceed G Lv
  set O : ℕ → Set Ω := fun m => H m ∩ ({ω | ℓ ≤ FL m ω} ∩ {ω | ℓ ≤ FR m ω}) with hO
  have hOm : ∀ m, MeasurableSet (O m) := fun m =>
    (hHm m).inter ((measurableSet_le measurable_const (hFL m)).inter
      (measurableSet_le measurable_const (hFR m)))
  have hOd : Pairwise (Function.onFun Disjoint O) := fun m m' hmm' =>
    (hHd hmm').mono Set.inter_subset_left Set.inter_subset_left
  have hper : ∀ m, 7 / 8 * P (H m) ≤ P (O m) := by
    intro m
    refine seven_eighths (measure_ne_top P _) ?_
    have hsub : H m ⊆ O m ∪ (H m ∩ {ω | FL m ω < ℓ}) ∪ (H m ∩ {ω | FR m ω < ℓ}) := by
      intro ω hω
      by_cases h1 : ℓ ≤ FL m ω
      · by_cases h2 : ℓ ≤ FR m ω
        · exact Or.inl (Or.inl ⟨hω, h1, h2⟩)
        · exact Or.inr ⟨hω, not_le.1 h2⟩
      · exact Or.inl (Or.inr ⟨hω, not_le.1 h1⟩)
    calc P (H m) ≤ P (O m ∪ (H m ∩ {ω | FL m ω < ℓ}) ∪ (H m ∩ {ω | FR m ω < ℓ})) :=
          measure_mono hsub
      _ ≤ P (O m) + P (H m ∩ {ω | FL m ω < ℓ}) + P (H m ∩ {ω | FR m ω < ℓ}) :=
          (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
      _ ≤ _ := by
          rw [hLind m, hRind m]
          gcongr
          · exact hLp m
          · exact hRp m
  calc 7 / 8 * P {ω | ∃ m, Lv < G m ω} = 7 / 8 * ∑' m, P (H m) := by
        rw [← iUnion_firstExceed, measure_iUnion hHd hHm]
    _ = ∑' m, 7 / 8 * P (H m) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' m, P (O m) := ENNReal.tsum_le_tsum hper
    _ = P (⋃ m, O m) := (measure_iUnion hOd hOm).symm
    _ ≤ _ := by
        refine measure_mono ?_
        intro ω hω
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hω
        have h1 : Lv < G m ω ∧ ∀ j < m, G j ω ≤ Lv := hm.1
        exact ⟨m, h1.1, hm.2.1, hm.2.2⟩

/-- **The maximum over the squares and both outer heights** (the proof of Lemma 9.4). There is a
sequence `e` in the product of the squares such that `7/8` of the probability that some point of
the product exceeds `Lv` is at most the probability that, for some `m`, the middle height at `e m`
exceeds `Lv` while both outer heights, from `startPoint` to the first and from the second to
`endPoint`, are at least `ℓ`. -/
theorem maximum_outer {η : Mollifier} {d v : ℝ} (hd : 0 < d) (hv : 0 < v) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : NoiseSpace ⊤ → Ω → ℝ}
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {t : ℝ} (ht : 2 ≤ t) (c₁ c₂ : Plane) {a₁ a₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (Lv ℓ : ℝ)
    (hlow : P {ω | twoEndedHeight η d v ξ 0 t 0 0 ω < ℓ} ≤ 1 / 16) :
    ∃ e : ℕ → Plane × Plane, (∀ m, (e m).1 ∈ closedSquare c₁ a₁ ∧ (e m).2 ∈ closedSquare c₂ a₂) ∧
      7 / 8 * P {ω | ∃ x ∈ closedSquare c₁ a₁, ∃ y ∈ closedSquare c₂ a₂,
          Lv < twoEndedHeight η d v ξ 0 t x y ω} ≤
        P {ω | ∃ m, Lv < twoEndedHeight η d v ξ 0 t (e m).1 (e m).2 ω ∧
          ℓ ≤ twoEndedHeight η d v ξ (-t) 0 (startPoint c₁ c₂) (e m).1 ω ∧
          ℓ ≤ twoEndedHeight η d v ξ t (2 * t) (e m).2 (endPoint c₁ c₂) ω} := by
  have hv0 : 0 ≤ v := hv.le
  have hdl : ENNReal.ofReal d ≤ (⊤ : ℝ≥0∞) := le_top
  have hw := hξ.toIsWhiteNoise
  have hmem : ∀ (c : Plane) (a : ℝ), 0 ≤ a → c ∈ closedSquare c a := fun c a ha j => by
    simp only [sub_self, abs_zero]; positivity
  obtain ⟨e, he, hdense⟩ := exists_dense_seq_exceed
    (closedSquare c₁ a₁ ×ˢ closedSquare c₂ a₂) ⟨(c₁, c₂), hmem c₁ a₁ ha₁, hmem c₂ a₂ ha₂⟩
  refine ⟨e, he, ?_⟩
  set G : ℕ → Ω → ℝ := fun m => twoEndedHeight η d v ξ 0 t (e m).1 (e m).2 with hGdef
  set FL : ℕ → Ω → ℝ := fun m => twoEndedHeight η d v ξ (-t) 0 (startPoint c₁ c₂) (e m).1
    with hFLdef
  set FR : ℕ → Ω → ℝ := fun m => twoEndedHeight η d v ξ t (2 * t) (e m).2 (endPoint c₁ c₂)
    with hFRdef
  have hst0 : (0 : ℝ) + 2 ≤ t := by linarith
  have hstL : -t + 2 ≤ 0 := by linarith
  have hstR : t + 2 ≤ 2 * t := by linarith
  have hGm : ∀ j, Measurable (G j) := fun j =>
    KPZ.Rough.measurable_height hd hv0 hdl hw hst0 _ _
  have hFLm : ∀ j, Measurable (FL j) := fun j =>
    KPZ.Rough.measurable_height hd hv0 hdl hw hstL _ _
  have hFRm : ∀ j, Measurable (FR j) := fun j =>
    KPZ.Rough.measurable_height hd hv0 hdl hw hstR _ _
  -- the event is the union over the dense sequence
  have hcont := (KPZ.Foundations.twoEndedConvex η d v ⊤ hd hv0 hdl Ω P ξ hw 0 t hst0).2.2.2
  have hevent : {ω | ∃ x ∈ closedSquare c₁ a₁, ∃ y ∈ closedSquare c₂ a₂,
      Lv < twoEndedHeight η d v ξ 0 t x y ω} = {ω | ∃ m, Lv < G m ω} := by
    ext ω
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      obtain ⟨m, hm⟩ := hdense (fun z => twoEndedHeight η d v ξ 0 t z.1 z.2 ω) (hcont ω) Lv
        ⟨(x, y), ⟨hx, hy⟩, hxy⟩
      exact ⟨m, hm⟩
    · rintro ⟨m, hm⟩
      exact ⟨(e m).1, (he m).1, (e m).2, (he m).2, hm⟩
  rw [hevent]
  -- versions and independence
  choose fG hfGm hfGae using fun j => exists_version (η := η) (d := d) (v := v) hd hv0 hξ hst0
    (e j).1 (e j).2
  choose fL hfLm hfLae using fun j => exists_version (η := η) (d := d) (v := v) hd hv0 hξ hstL
    (startPoint c₁ c₂) (e j).1
  choose fR hfRm hfRae using fun j => exists_version (η := η) (d := d) (v := v) hd hv0 hξ hstR
    (e j).2 (endPoint c₁ c₂)
  have hind1 := indep_mid_left hw ht
  have hind2 := indep_mid_right hw ht
  have hGae : ∀ᵐ ω ∂P, ∀ j, G j ω = fG j ω := ae_all_iff.2 hfGae
  have hH : ∀ m, firstExceed G Lv m =ᵐ[P] firstExceed fG Lv m := firstExceed_ae_eq hGae Lv
  have hHm' : ∀ m, MeasurableSet[noiseSigma ξ (region 0 t)] (firstExceed fG Lv m) := fun m =>
    measurableSet_firstExceed (mΩ := noiseSigma ξ (region 0 t)) hfGm Lv m
  refine core_sum P G FL FR hGm hFLm hFRm Lv ℓ ?_ ?_ ?_ ?_
  · intro m
    refine indep_inter (B := {ω | FL m ω < ℓ}) (A := firstExceed G Lv m) hind1 (hHm' m) ((hfLm m) (measurableSet_Iio (a := ℓ))) (hH m) ?_
    exact (hfLae m).mono fun ω h => by
      show (FL m ω < ℓ) = (fL m ω < ℓ)
      rw [show FL m ω = fL m ω from h]
  · intro m
    refine indep_inter (B := {ω | FR m ω < ℓ}) (A := firstExceed G Lv m) hind2 (hHm' m) ((hfRm m) (measurableSet_Iio (a := ℓ))) (hH m) ?_
    exact (hfRae m).mono fun ω h => by
      show (FR m ω < ℓ) = (fR m ω < ℓ)
      rw [show FR m ω = fR m ω from h]
  · intro m
    have := height_event_law (η := η) (d := d) (v := v) hd hv0 hdl hw hstL (startPoint c₁ c₂)
      (e m).1 (S := Set.Iio ℓ) measurableSet_Iio
    rw [show (0 : ℝ) - -t = t by ring] at this
    exact this.trans_le hlow
  · intro m
    have := height_event_law (η := η) (d := d) (v := v) hd hv0 hdl hw hstR (e m).2
      (endPoint c₁ c₂) (S := Set.Iio ℓ) measurableSet_Iio
    rw [show 2 * t - t = t by ring] at this
    exact this.trans_le hlow

end KPZ.Box
