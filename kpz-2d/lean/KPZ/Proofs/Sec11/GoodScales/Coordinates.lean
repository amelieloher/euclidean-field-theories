module

public import KPZ.Statements.Sec11.Existence
public import KPZ.Statements.Sec11.Units
import KPZ.Statements.Sec11.LimitInstances

/-! Affine changes of coordinates for the meeting tests. -/

noncomputable section

open MeasureTheory Set

namespace KPZ.GoodScalesProof

public theorem value_rescale (r q : ℝ) (hr : 0 < r)
    (Z : Landscape × LimitHeight) (s t : ℝ) (hst : s < t) (x y : Plane) :
    landscapeValue (rescaleLimit r q hr Z).1 s t hst x y =
      q⁻¹ * landscapeValue Z.1 (r * s) (r * t) (mul_lt_mul_of_pos_left hst hr)
        (Real.sqrt (r * q) • x) (Real.sqrt (r * q) • y) := rfl

public theorem gain_rescale (r q : ℝ) (hr : 0 < r) (hq : 0 < q)
    (Z : Landscape × LimitHeight) (s t : ℝ) (hst : s < t) (x y : Plane) :
    landscapeGain (rescaleLimit r q hr Z).1 s t hst x y =
      q⁻¹ * landscapeGain Z.1 (r * s) (r * t) (mul_lt_mul_of_pos_left hst hr)
        (Real.sqrt (r * q) • x) (Real.sqrt (r * q) • y) := by
  unfold landscapeGain landscapeValue
  simp only [rescaleLimit, ContinuousMap.smul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    smul_eq_mul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (mul_nonneg hr.le hq.le)]
  rw [show r * t - r * s = r * (t - s) by ring]
  field_simp [hr.ne', hq.ne', (sub_pos.mpr hst).ne']

public theorem measurable_translate (a : ℝ) :
    Measurable (translateLimit a (0 : Plane)) := by
  unfold translateLimit
  fun_prop

public theorem translate_strongLimit {η : Mollifier} {Cw : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → Landscape × LimitHeight} (hZ : IsStrongLimit η Cw P Z) (a : ℝ)
    (hlaw : P.map (translateLimit a 0 ∘ Z) = P.map Z) :
    IsStrongLimit η Cw P (translateLimit a 0 ∘ Z) := by
  obtain ⟨S, hS, hm, hconv⟩ := hZ
  refine ⟨S, hS, (measurable_translate a).comp hm, fun k m ts hs => ?_⟩
  let f := fun w : Landscape × LimitHeight =>
    ((fun i => kernelSlice w.1 (ts i)), fun j => limitHeightSlice w.2 (hs j))
  have hf : Measurable f := by
    apply Measurable.prodMk
    · exact measurable_pi_iff.mpr fun i => Continuous.measurable (by
        unfold kernelSlice
        fun_prop)
    · exact measurable_pi_iff.mpr fun j => Continuous.measurable (by
        unfold limitHeightSlice
        fun_prop)
  have he : P.map (f ∘ (translateLimit a 0 ∘ Z)) = P.map (f ∘ Z) := by
    rw [← Measure.map_map hf ((measurable_translate a).comp hm), hlaw, Measure.map_map hf hm]
  refine ⟨(hconv k m ts hs).forall_aemeasurable,
    (hf.comp ((measurable_translate a).comp hm)).aemeasurable, ?_⟩
  convert (hconv k m ts hs).tendsto using 2
  congr 1
  exact Subtype.ext he

public theorem sigma_le {Ω : Type} [m : MeasurableSpace Ω] {L : Ω → Landscape}
    (hL : Measurable L) (I : Set ℝ) : landscapeSigma L I ≤ m := by
  refine iSup_le fun st => ?_
  exact (Continuous.measurable (show Continuous (fun l : Landscape => kernelSlice l st.1) by
    unfold kernelSlice
    fun_prop)).comp hL |>.comap_le

public theorem sigma_mono {Ω : Type} {L : Ω → Landscape} {I J : Set ℝ}
    (h : I ⊆ J) : landscapeSigma L I ≤ landscapeSigma L J := by
  refine iSup_le fun st => ?_
  exact le_iSup (fun st' : {st : OrderedTimes // st.1.1 ∈ J ∧ st.1.2 ∈ J} =>
    MeasurableSpace.comap (fun ω => kernelSlice (L ω) st'.1) inferInstance)
      ⟨st.1, h st.2.1, h st.2.2⟩

private theorem optimal_of_affine
    {L F : Landscape} {X Y : Path} {a r c : ℝ} (hr : 0 < r)
    (hval : ∀ (s t : ℝ) (hst : s < t),
      landscapeValue F s t hst (Y s) (Y t) =
        c * landscapeValue L (r * s + a) (r * t + a) (add_lt_add_left (mul_lt_mul_of_pos_left hst hr) a) (X (r * s + a)) (X (r * t + a)))
    {s t : ℝ} (hst : s < t)
    (hX : IsOptimalPath L (r * s + a) (r * t + a) (add_lt_add_left (mul_lt_mul_of_pos_left hst hr) a) X) :
    IsOptimalPath F s t hst Y := by
  intro n u hu h0 h1
  let v := fun i => r * u i + a
  have hv : StrictMono v := fun i j hij => add_lt_add_left (mul_lt_mul_of_pos_left (hu hij) hr) _
  have hx := hX n v hv (by simp only [v, h0]) (by simp only [v, h1])
  simp_rw [hval]
  rw [← Finset.mul_sum]
  exact congrArg (c * ·) hx

public theorem good_of_good_in_units {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (Z : Landscape × LimitHeight)
    (hgood : IsGoodScaleAt (rescaleLimit r q hr Z).1 0 1 1) :
    IsGoodScaleAt Z.1 0 r q := by
  intro s t s' t' hst hst' X Y hs hs' ht ht' hX hY
  let b := Real.sqrt (r * q)
  have hb : 0 < b := Real.sqrt_pos.2 (mul_pos hr hq)
  have hscale : b / r = Real.sqrt (q / r) := by
    dsimp [b]
    rw [show r * q = q * r by ring, Real.sqrt_mul hq.le, Real.sqrt_div hq.le]
    have he := Real.sq_sqrt hr.le
    field_simp [Real.sqrt_ne_zero'.2 hr, hr.ne']
    nlinarith only [he]
  have htime (u : ℝ) : r * (u / r) = u := by field_simp
  have hpath (W : Path) : ∃ V : Path, ∀ u, V u = b⁻¹ • W (r * u) := by
    refine ⟨⟨fun u => b⁻¹ • W (r * u), by fun_prop⟩, fun _ => rfl⟩
  have prepare (s t : ℝ) (hst : s < t) (W : Path)
      (hs : IsAllowedStart 0 r q s (W s)) (ht : IsAllowedEnd 0 r q t (W t))
      (hW : IsOptimalPath Z.1 s t hst W) :
      ∃ V : Path, (∀ u, V u = b⁻¹ • W (r * u)) ∧
        IsAllowedStart 0 1 1 (s / r) (V (s / r)) ∧ IsAllowedEnd 0 1 1 (t / r) (V (t / r)) ∧
        IsOptimalPath (rescaleLimit r q hr Z).1 (s / r) (t / r) (div_lt_div_of_pos_right hst hr) V := by
    obtain ⟨V, hV⟩ := hpath W
    obtain ⟨hs, hns⟩ := hs
    obtain ⟨ht, ht', hnt⟩ := ht
    refine ⟨V, hV, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (div_le_iff₀ hr).2 (by linarith)
    · rw [hV, htime, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
      simp only [div_one, Real.sqrt_one, mul_one, zero_sub]
      rw [← div_eq_inv_mul, div_le_iff₀ hb, ← hscale] at *
      convert hns using 1
      ring
    · exact (le_div_iff₀ hr).2 (by linarith)
    · exact div_nonpos_of_nonpos_of_nonneg ht' hr.le
    · rw [hV, htime, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
      simp only [one_mul, Real.sqrt_one]
      rw [← div_eq_inv_mul, div_le_one hb]
      exact hnt
    · refine optimal_of_affine (L := Z.1) (X := W) (a := 0) (r := r) (c := q⁻¹) hr ?_ (div_lt_div_of_pos_right hst hr) ?_
      · intro u v huv
        have hc : Real.sqrt (r * q) * b⁻¹ = 1 := mul_inv_cancel₀ hb.ne'
        simp only [value_rescale, hV, smul_smul, hc, one_smul, add_zero]
      · simpa only [add_zero, htime] using hW
  obtain ⟨V, hV, hsV, htV, hoptV⟩ := prepare s t hst X hs ht hX
  obtain ⟨W, hW, hsW, htW, hoptW⟩ := prepare s' t' hst' Y hs' ht' hY
  obtain ⟨u, hu, he⟩ := hgood _ _ _ _ _ _ V W hsV hsW htV htW hoptV hoptW
  refine ⟨r * u, ⟨?_, ?_⟩, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hu.1 hr.le
    linarith
  · have h := mul_le_mul_of_nonneg_left hu.2 hr.le
    linarith
  · rw [hV, hW] at he
    simpa only [smul_smul, mul_inv_cancel₀ hb.ne', one_smul] using congrArg (b • ·) he

private def shiftPath (a : ℝ) (X : Path) : Path :=
  ⟨fun u => X (u + a), by fun_prop⟩

private theorem value_translate (a : ℝ) (Z : Landscape × LimitHeight)
    (s t : ℝ) (hst : s < t) (x y : Plane) :
    landscapeValue (translateLimit a 0 Z).1 s t hst x y =
      landscapeValue Z.1 (s + a) (t + a) (add_lt_add_left hst a) x y := by
  simp only [landscapeValue, translateLimit, ContinuousMap.comp_apply, ContinuousMap.coe_mk, add_zero]

private theorem optimal_translate (a : ℝ) (Z : Landscape × LimitHeight) (X : Path)
    (s t : ℝ) (hst : s < t)
    (hX : IsOptimalPath Z.1 (s + a) (t + a) (add_lt_add_left hst a) X) :
    IsOptimalPath (translateLimit a 0 Z).1 s t hst (shiftPath a X) := by
  refine optimal_of_affine (a := a) (r := 1) (c := 1) (L := Z.1) (X := X) zero_lt_one ?_ hst ?_
  · intro u v huv
    simp only [one_mul, value_translate, shiftPath, ContinuousMap.coe_mk]
  · simpa only [one_mul] using hX

public theorem good_of_good_translated (a r q : ℝ) (Z : Landscape × LimitHeight)
    (hg : IsGoodScaleAt (translateLimit a 0 Z).1 0 r q) : IsGoodScaleAt Z.1 a r q := by
  intro s t s' t' hst hst' X Y hs hs' ht ht' hX hY
  have he (u : ℝ) : u - a + a = u := sub_add_cancel _ _
  have sallowed (s : ℝ) (X : Path) (h : IsAllowedStart a r q s (X s)) :
      IsAllowedStart 0 r q (s - a) (shiftPath a X (s - a)) := by
    refine ⟨by linarith [h.1], ?_⟩
    simpa only [shiftPath, ContinuousMap.coe_mk, he, zero_sub, neg_sub] using h.2
  have tallowed (t : ℝ) (X : Path) (h : IsAllowedEnd a r q t (X t)) :
      IsAllowedEnd 0 r q (t - a) (shiftPath a X (t - a)) := by
    exact ⟨by linarith [h.1], by linarith [h.2.1], by
      simpa only [shiftPath, ContinuousMap.coe_mk, he] using h.2.2⟩
  have opt (s t : ℝ) (X : Path) (hst : s < t) (h : IsOptimalPath Z.1 s t hst X) :
      IsOptimalPath (translateLimit a 0 Z).1 (s - a) (t - a) (sub_lt_sub_right hst a)
        (shiftPath a X) := by
    apply optimal_translate
    simpa only [he] using h
  obtain ⟨u, hu, hXY⟩ := hg _ _ _ _ _ _ (shiftPath a X) (shiftPath a Y)
    (sallowed s X hs) (sallowed s' Y hs') (tallowed t X ht) (tallowed t' Y ht')
    (opt s t X hst hX) (opt s' t' Y hst' hY)
  exact ⟨u + a, ⟨by linarith [hu.1], by linarith [hu.2]⟩, hXY⟩

public theorem meeting_of_translated (a α ζ z : ℝ) (Z : Landscape × LimitHeight)
    (hm : IsMeetingInterval (translateLimit a 0 Z).1 0 α ζ z) :
    IsMeetingInterval Z.1 a α ζ z := by
  unfold IsMeetingInterval at hm
  simp only [zero_add] at hm
  obtain ⟨_, hzero, hgain, hpaths⟩ := hm
  have hg (x y : Plane) :
      landscapeGain (translateLimit a 0 Z).1 0 1 zero_lt_one x y =
        landscapeGain Z.1 a (a + 1) (by linarith) x y := by
    simp only [landscapeGain, value_translate, zero_add, add_comm 1 a]
    simp only [add_sub_cancel_left, sub_zero]
  refine ⟨by linarith, by rwa [hg] at hzero, fun x y => by simpa only [hg] using hgain x y, ?_⟩
  intro X Y hX hY hb hx hy
  have hh (W : Path) (hW : IsOptimalPath Z.1 a (a + 1) (by linarith) W) :
      IsOptimalPath (translateLimit a 0 Z).1 0 1 zero_lt_one (shiftPath a W) := by
    apply optimal_translate
    simpa only [zero_add, add_comm 1 a] using hW
  have hb' (u : ℝ) (hu : u ∈ ({0, 1} : Set ℝ)) :
      ‖shiftPath a X u‖ ≤ z ^ (4 : ℕ) ∧ ‖shiftPath a Y u‖ ≤ z ^ (4 : ℕ) := by
    apply hb (u + a)
    rcases (show u = 0 ∨ u = 1 by simpa only [mem_insert_iff, mem_singleton_iff] using hu) with rfl | rfl
    · simp
    · simp [add_comm 1 a]
  obtain ⟨u, hu, he⟩ := hpaths (shiftPath a X) (shiftPath a Y) (hh X hX) (hh Y hY) hb'
    (by simpa only [hg, shiftPath, ContinuousMap.coe_mk, zero_add, add_comm 1 a] using hx)
    (by simpa only [hg, shiftPath, ContinuousMap.coe_mk, zero_add, add_comm 1 a] using hy)
  exact ⟨u + a, ⟨by linarith [hu.1], by linarith [hu.2]⟩, he⟩

public theorem sigma_affine {Ω : Type} [MeasurableSpace Ω] (Z : Ω → Landscape × LimitHeight)
    (r q a : ℝ) (hr : 0 < r) {I J : Set ℝ}
    (hIJ : ∀ s ∈ I, r * s + a ∈ J) :
    landscapeSigma (fun ω => (rescaleLimit r q hr (translateLimit a 0 (Z ω))).1) I ≤
      landscapeSigma (fun ω => (Z ω).1) J := by
  apply iSup_le
  intro st
  apply Measurable.comap_le
  let : MeasurableSpace Ω := landscapeSigma (fun ω => (Z ω).1) J
  apply ContinuousMap.measurable_iff_eval.2
  intro p
  let v : OrderedTimes := ⟨(r * st.1.1.1 + a, r * st.1.1.2 + a),
    add_lt_add_left (mul_lt_mul_of_pos_left st.1.2 hr) a⟩
  have hv : Measurable[landscapeSigma (fun ω => (Z ω).1) J]
      (fun ω => kernelSlice (Z ω).1 v) := by
    intro A hA
    exact (le_iSup (fun u : {u : OrderedTimes // u.1.1 ∈ J ∧ u.1.2 ∈ J} =>
        MeasurableSpace.comap (fun ω => kernelSlice (Z ω).1 u.1) inferInstance)
        ⟨v, hIJ _ st.2.1, hIJ _ st.2.2⟩) _ (comap_measurable _ hA)
  change Measurable[landscapeSigma (fun ω => (Z ω).1) J] (fun ω =>
    landscapeValue (rescaleLimit r q hr (translateLimit a 0 (Z ω))).1 _ _ st.1.2 p.1 p.2)
  simp_rw [value_rescale, value_translate]
  exact measurable_const.mul ((ContinuousMap.measurable_eval (X := Plane × Plane) _).comp hv)

end KPZ.GoodScalesProof
