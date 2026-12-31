module

public import KPZ.Statements.Sec11.Meetings
import KPZ.Proofs.Foundations.PathEvents.Projection
import KPZ.Statements.Sec11.LimitInstances
import Mathlib.Topology.Maps.Proper.Basic

/-! Completed measurability for the failure of a good scale. -/

open MeasureTheory Set TopologicalSpace

namespace KPZ.GoodScalesProof

private theorem isClosed_optimal :
    IsClosed {p : Landscape × (OrderedTimes × Path) |
      IsOptimalPath p.1 p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2} := by
  let Part (n : ℕ) := {u : Fin (n + 2) → ℝ //
    StrictMono u ∧ u 0 = 0 ∧ u (Fin.last (n + 1)) = 1}
  let v (n : ℕ) (u : Part n) (st : OrderedTimes) (i : Fin (n + 2)) :=
    st.1.1 + (st.1.2 - st.1.1) * u.1 i
  have hmono (n : ℕ) (u : Part n) (st : OrderedTimes) : StrictMono (v n u st) := by
    intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_left (u.2.1 hij) (sub_pos.mpr st.2)) _
  have hv0 (n : ℕ) (u : Part n) (st : OrderedTimes) : v n u st 0 = st.1.1 := by
    simp only [v, u.2.2.1, mul_zero, add_zero]
  have hv1 (n : ℕ) (u : Part n) (st : OrderedTimes) : v n u st (Fin.last (n + 1)) = st.1.2 := by
    simp only [v, u.2.2.2, mul_one]
    ring
  let val (p : Landscape × (OrderedTimes × Path)) :=
    landscapeValue p.1 p.2.1.1.1 p.2.1.1.2 p.2.1.2 (p.2.2 p.2.1.1.1) (p.2.2 p.2.1.1.2)
  let partVal (n : ℕ) (u : Part n) (i : Fin (n + 1)) (p : Landscape × (OrderedTimes × Path)) :=
    landscapeValue p.1 (v n u p.2.1 i.castSucc) (v n u p.2.1 i.succ)
      (hmono n u p.2.1 Fin.castSucc_lt_succ)
      (p.2.2 (v n u p.2.1 i.castSucc)) (p.2.2 (v n u p.2.1 i.succ))
  have he : {p : Landscape × (OrderedTimes × Path) |
      IsOptimalPath p.1 p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2} =
      ⋂ (n : ℕ) (u : Part n), {p | val p = ∑ i, partVal n u i p} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h n u => h n (v n u p.2.1) (hmono n u p.2.1) (hv0 n u p.2.1) (hv1 n u p.2.1), ?_⟩
    intro h n w hw h0 h1
    let d := p.2.1.1.2 - p.2.1.1.1
    have hd : 0 < d := sub_pos.mpr p.2.1.2
    let u : Part n := ⟨fun i => (w i - p.2.1.1.1) / d,
      fun i j hij => div_lt_div_of_pos_right (sub_lt_sub_right (hw hij) _) hd,
      by dsimp only; rw [h0, sub_self, zero_div], by dsimp only; rw [h1, div_self hd.ne']⟩
    have huv : v n u p.2.1 = w := by
      funext i
      change p.2.1.1.1 + d * ((w i - p.2.1.1.1) / d) = w i
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd.ne']
      ring
    have hh := h n u
    dsimp only [val, partVal] at hh
    simpa only [huv] using hh
  rw [he]
  refine isClosed_iInter fun n => isClosed_iInter fun u => isClosed_eq ?_ ?_
  · unfold val landscapeValue
    change Continuous (fun p : Landscape × (OrderedTimes × Path) =>
      p.1 (p.2.1, (p.2.2 p.2.1.1.1, p.2.2 p.2.1.1.2)))
    fun_prop
  · apply continuous_finsetSum
    intro i _
    unfold partVal landscapeValue v
    exact continuous_eval.comp (continuous_fst.prodMk (by fun_prop))

private theorem isOpen_nonmeeting (I : Set ℝ) (hI : IsCompact I) :
    IsOpen {p : Path × Path | ¬ PathsMeetIn I p.1 p.2} := by
  let : CompactSpace I := isCompact_iff_compactSpace.mp hI
  let A : Set ((Path × Path) × I) := {p | p.1.1 p.2 = p.1.2 p.2}
  have hc : IsClosed A := isClosed_eq (by fun_prop) (by fun_prop)
  have he : {p : Path × Path | PathsMeetIn I p.1 p.2} = Prod.fst '' A := by
    ext p
    constructor
    · rintro ⟨u, hu, he⟩
      exact ⟨(p, ⟨u, hu⟩), he, rfl⟩
    · rintro ⟨⟨q, u⟩, he, hqp⟩
      change q = p at hqp
      subst p
      exact ⟨u, u.property, he⟩
  have hclosed : IsClosed {p : Path × Path | PathsMeetIn I p.1 p.2} :=
    he ▸ isClosedMap_fst_of_compactSpace _ hc
  exact hclosed.isOpen_compl

private instance : PolishSpace OrderedTimes :=
  (isOpen_lt continuous_fst continuous_snd : IsOpen {p : ℝ × ℝ | p.1 < p.2}).polishSpace

private abbrev Witness := (OrderedTimes × Path) × (OrderedTimes × Path)

public theorem notGood_nullMeasurable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : Ω → Landscape} (hL : Measurable L) (τ r q : ℝ) :
    NullMeasurableSet {ω | ¬ IsGoodScaleAt (L ω) τ r q} P := by
  let A : Set (Landscape × Witness) := {p |
    IsOptimalPath p.1 p.2.1.1.1.1 p.2.1.1.1.2 p.2.1.1.2 p.2.1.2 ∧
    IsOptimalPath p.1 p.2.2.1.1.1 p.2.2.1.1.2 p.2.2.1.2 p.2.2.2 ∧
    IsAllowedStart τ r q p.2.1.1.1.1 (p.2.1.2 p.2.1.1.1.1) ∧
    IsAllowedStart τ r q p.2.2.1.1.1 (p.2.2.2 p.2.2.1.1.1) ∧
    IsAllowedEnd τ r q p.2.1.1.1.2 (p.2.1.2 p.2.1.1.1.2) ∧
    IsAllowedEnd τ r q p.2.2.1.1.2 (p.2.2.2 p.2.2.1.1.2) ∧
    ¬ PathsMeetIn (Icc (τ - 2 * r) (τ - r)) p.2.1.2 p.2.2.2}
  have hstart : IsClosed {p : OrderedTimes × Path | IsAllowedStart τ r q p.1.1.1 (p.2 p.1.1.1)} :=
    (isClosed_le (f := fun p : OrderedTimes × Path => p.1.1.1) (by fun_prop)
      (continuous_const (y := τ - 8 * r))).inter
      (isClosed_le (f := fun p : OrderedTimes × Path => ‖p.2 p.1.1.1‖)
        (g := fun p => (τ - p.1.1.1) * Real.sqrt (q / r)) (by fun_prop) (by fun_prop))
  have hend : IsClosed {p : OrderedTimes × Path | IsAllowedEnd τ r q p.1.1.2 (p.2 p.1.1.2)} :=
    (isClosed_le (g := fun p : OrderedTimes × Path => p.1.1.2)
      (continuous_const (y := τ - r / 4)) (by fun_prop)).inter
      ((isClosed_le (f := fun p : OrderedTimes × Path => p.1.1.2)
        (by fun_prop) (continuous_const (y := τ))).inter
      (isClosed_le (f := fun p : OrderedTimes × Path => ‖p.2 p.1.1.2‖)
        (by fun_prop) (continuous_const (y := Real.sqrt (r * q)))))
  have hmX : Measurable (fun p : Landscape × Witness => (p.1, p.2.1)) := by fun_prop
  have hmY : Measurable (fun p : Landscape × Witness => (p.1, p.2.2)) := by fun_prop
  have hX : Measurable (fun p : Landscape × Witness => p.2.1) := by fun_prop
  have hY : Measurable (fun p : Landscape × Witness => p.2.2) := by fun_prop
  have hXY : Measurable (fun p : Landscape × Witness => (p.2.1.2, p.2.2.2)) := by fun_prop
  have hA : MeasurableSet A :=
    (isClosed_optimal.measurableSet.preimage hmX).inter
      ((isClosed_optimal.measurableSet.preimage hmY).inter
        ((hstart.measurableSet.preimage hX).inter ((hstart.measurableSet.preimage hY).inter
          ((hend.measurableSet.preimage hX).inter ((hend.measurableSet.preimage hY).inter
            ((isOpen_nonmeeting _ isCompact_Icc).measurableSet.preimage hXY))))))
  obtain ⟨B, hB, he⟩ := Foundations.projectionMeasurable Ω P _ le_rfl Landscape Witness L hL A hA
  have hset : L ⁻¹' (Prod.fst '' A) = {ω | ¬ IsGoodScaleAt (L ω) τ r q} := by
    ext ω
    constructor
    · rintro ⟨⟨F, ⟨⟨⟨s,t⟩,hst⟩,X⟩, ⟨⟨⟨s',t'⟩,hst'⟩,Y⟩⟩, hF, rfl⟩ hg
      exact hF.2.2.2.2.2.2 (hg s t s' t' hst hst' X Y hF.2.2.1 hF.2.2.2.1
        hF.2.2.2.2.1 hF.2.2.2.2.2.1 hF.1 hF.2.1)
    · intro hg
      classical
      simp only [mem_ofPred_eq, IsGoodScaleAt, not_forall] at hg
      obtain ⟨s, t, s', t', hst, hst', X, Y, hs, hs', ht, ht', hX, hY, hn⟩ := hg
      exact ⟨(L ω, (⟨(s,t),hst⟩,X), (⟨(s',t'),hst'⟩,Y)),
        ⟨hX, hY, hs, hs', ht, ht', hn⟩, rfl⟩
  rw [hset] at he
  exact hB.nullMeasurableSet.congr he.symm

private abbrev WindowTimes := {st : OrderedTimes // st.1.1 ∈ Icc (0 : ℝ) 1 ∧ st.1.2 ∈ Icc (0 : ℝ) 1}

private theorem windowTimes_closed :
    IsClosed {st : OrderedTimes | st.1.1 ∈ Icc (0 : ℝ) 1 ∧ st.1.2 ∈ Icc (0 : ℝ) 1} :=
  (isClosed_Icc.preimage (by fun_prop)).inter (isClosed_Icc.preimage (by fun_prop))

private instance : LocallyCompactSpace WindowTimes := windowTimes_closed.locallyCompactSpace
private instance : PolishSpace WindowTimes := windowTimes_closed.polishSpace

private abbrev Window := C(WindowTimes × (Plane × Plane), ℝ)

private instance : PolishSpace Window where

private def window (L : Landscape) : Window :=
  L.comp ⟨fun p => (p.1.1, p.2), by fun_prop⟩

private theorem continuous_window : Continuous window := by
  unfold window
  fun_prop

private theorem window_measurable {Ω : Type} (L : Ω → Landscape) :
    Measurable[landscapeSigma L (Icc 0 1)] (fun ω => window (L ω)) := by
  let : MeasurableSpace Ω := landscapeSigma L (Icc 0 1)
  apply ContinuousMap.measurable_iff_eval.2
  intro p
  have hm : Measurable (fun ω => kernelSlice (L ω) p.1.1) :=
    Measurable.of_comap_le (le_iSup (fun st : WindowTimes =>
      MeasurableSpace.comap (fun ω => kernelSlice (L ω) st.1) inferInstance) p.1)
  exact (ContinuousMap.measurable_eval (X := Plane × Plane) p.2).comp hm

private theorem val_eq_of_window {F L : Landscape} (h : window F = window L)
    (s t : ℝ) (hst : s < t) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (x y : Plane) :
    landscapeValue F s t hst x y = landscapeValue L s t hst x y :=
  congrArg (fun w : Window => w (⟨⟨(s,t),hst⟩,hs,ht⟩, (x,y))) h

private theorem gain_eq_of_window {F L : Landscape} (h : window F = window L) (x y : Plane) :
    landscapeGain F 0 1 zero_lt_one x y = landscapeGain L 0 1 zero_lt_one x y := by
  unfold landscapeGain
  rw [val_eq_of_window h _ _ _ (by norm_num) (by norm_num)]

private theorem optimal_eq_of_window {F L : Landscape} (h : window F = window L) (X : Path) :
    IsOptimalPath F 0 1 zero_lt_one X ↔ IsOptimalPath L 0 1 zero_lt_one X := by
  have transfer {F L : Landscape} (h : window F = window L) :
      IsOptimalPath F 0 1 zero_lt_one X → IsOptimalPath L 0 1 zero_lt_one X := by
    intro hop n u hu h0 h1
    have huI (i : Fin (n + 2)) : u i ∈ Icc (0 : ℝ) 1 := by
      exact ⟨h0 ▸ hu.monotone (Fin.zero_le i), h1 ▸ hu.monotone (Fin.le_last i)⟩
    rw [← val_eq_of_window h _ _ _ (by norm_num) (by norm_num), hop n u hu h0 h1]
    exact Finset.sum_congr rfl fun i _ =>
      val_eq_of_window h _ _ _ (huI i.castSucc) (huI i.succ) _ _
  exact ⟨transfer h, transfer h.symm⟩

private theorem window_project {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : Ω → Landscape} (hL : Measurable L)
    {W : Type} [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
    {A : Set (Landscape × W)} (hA : MeasurableSet A)
    (hlocal : ∀ F G, window F = window G → ∀ w, (F,w) ∈ A ↔ (G,w) ∈ A) :
    ∃ B : Set Ω, MeasurableSet[landscapeSigma L (Icc 0 1)] B ∧
      {ω | ∃ w, (L ω,w) ∈ A} =ᵐ[P] B := by
  let A' : Set (Window × (Landscape × W)) := {p | p.1 = window p.2.1 ∧ p.2 ∈ A}
  have hA' : MeasurableSet A' :=
    (isClosed_eq continuous_fst (continuous_window.comp (continuous_fst.comp continuous_snd)))
      |>.measurableSet.inter (hA.preimage measurable_snd)
  have hle : landscapeSigma L (Icc 0 1) ≤ ‹MeasurableSpace Ω› := by
    apply iSup_le
    intro st
    exact (Continuous.measurable (show Continuous (fun l : Landscape => kernelSlice l st.1) by
      unfold kernelSlice
      fun_prop)).comp hL |>.comap_le
  obtain ⟨B,hB,he⟩ := Foundations.projectionMeasurable Ω P _ hle Window (Landscape × W)
    (fun ω => window (L ω)) (window_measurable L) A' hA'
  refine ⟨B, hB, ?_⟩
  have hset : (fun ω => window (L ω)) ⁻¹' (Prod.fst '' A') =
      {ω | ∃ w, (L ω,w) ∈ A} := by
    ext ω
    constructor
    · rintro ⟨⟨_, F, w⟩, ⟨h1,h2⟩, h3⟩
      exact ⟨w, (hlocal _ _ (h1.symm.trans h3) w).mp h2⟩
    · rintro ⟨w, hw⟩
      exact ⟨(window (L ω), L ω, w), ⟨rfl,hw⟩, rfl⟩
  rwa [hset] at he

private def crossingFailure (z : ℝ) : Set (Landscape × (Path × Path)) := {p |
  IsOptimalPath p.1 0 1 zero_lt_one p.2.1 ∧ IsOptimalPath p.1 0 1 zero_lt_one p.2.2 ∧
  (∀ u ∈ ({0, 1} : Set ℝ), ‖p.2.1 u‖ ≤ z ^ (4 : ℕ) ∧ ‖p.2.2 u‖ ≤ z ^ (4 : ℕ)) ∧
  (99 / 100 : ℝ) * z ≤ landscapeGain p.1 0 1 zero_lt_one (p.2.1 0) (p.2.1 1) ∧
  (99 / 100 : ℝ) * z ≤ landscapeGain p.1 0 1 zero_lt_one (p.2.2 0) (p.2.2 1) ∧
  ¬ PathsMeetIn (Icc 0 1) p.2.1 p.2.2}

private theorem crossingFailure_measurable (z : ℝ) : MeasurableSet (crossingFailure z) := by
  let st : OrderedTimes := ⟨(0,1), zero_lt_one⟩
  have hx : Continuous (fun p : Landscape × (Path × Path) => (p.1, st, p.2.1)) := by fun_prop
  have hy : Continuous (fun p : Landscape × (Path × Path) => (p.1, st, p.2.2)) := by fun_prop
  have hb (u : ℝ) : IsClosed {p : Landscape × (Path × Path) |
      ‖p.2.1 u‖ ≤ z ^ (4 : ℕ) ∧ ‖p.2.2 u‖ ≤ z ^ (4 : ℕ)} :=
    (isClosed_le (f := fun p : Landscape × (Path × Path) => ‖p.2.1 u‖)
      (by fun_prop) (continuous_const (y := z ^ (4 : ℕ)))).inter
        (isClosed_le (f := fun p : Landscape × (Path × Path) => ‖p.2.2 u‖)
          (by fun_prop) (continuous_const (y := z ^ (4 : ℕ))))
  have hb' : IsClosed {p : Landscape × (Path × Path) |
      ∀ u ∈ ({0, 1} : Set ℝ), ‖p.2.1 u‖ ≤ z ^ (4 : ℕ) ∧ ‖p.2.2 u‖ ≤ z ^ (4 : ℕ)} := by
    have he : {p : Landscape × (Path × Path) |
        ∀ u ∈ ({0, 1} : Set ℝ), ‖p.2.1 u‖ ≤ z ^ (4 : ℕ) ∧ ‖p.2.2 u‖ ≤ z ^ (4 : ℕ)} =
        ⋂ u : ({0, 1} : Set ℝ), {p | ‖p.2.1 (u : ℝ)‖ ≤ z ^ (4 : ℕ) ∧ ‖p.2.2 (u : ℝ)‖ ≤ z ^ (4 : ℕ)} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
    rw [he]
    exact isClosed_iInter fun u => hb u
  have hgain : Continuous (fun p : Landscape × Path =>
      landscapeGain p.1 0 1 zero_lt_one (p.2 0) (p.2 1)) := by
    unfold landscapeGain landscapeValue
    fun_prop
  have hxg := isClosed_le (continuous_const (y := 99 / 100 * z))
    (hgain.comp (show Continuous (fun p : Landscape × (Path × Path) => (p.1,p.2.1)) by fun_prop))
  have hyg := isClosed_le (continuous_const (y := 99 / 100 * z))
    (hgain.comp (show Continuous (fun p : Landscape × (Path × Path) => (p.1,p.2.2)) by fun_prop))
  exact (isClosed_optimal.measurableSet.preimage hx.measurable).inter
    ((isClosed_optimal.measurableSet.preimage hy.measurable).inter
      (hb'.measurableSet.inter (hxg.measurableSet.inter (hyg.measurableSet.inter
        ((isOpen_nonmeeting (Icc 0 1) isCompact_Icc).measurableSet.preimage measurable_snd)))))

public theorem meeting_rep {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {L : Ω → Landscape} (hL : Measurable L) (α ζ z : ℝ) :
    ∃ B : Set Ω, MeasurableSet[landscapeSigma L (Icc 0 1)] B ∧
      {ω | IsMeetingInterval (L ω) 0 α ζ z} =ᵐ[P] B := by
  obtain ⟨B, hB, hrep⟩ := window_project P hL (crossingFailure_measurable z) (by
    intro F G h w
    simp only [crossingFailure, mem_ofPred_eq, optimal_eq_of_window h, gain_eq_of_window h])
  let D : Set Window := {w | z ≤ w (⟨⟨(0,1),zero_lt_one⟩, by norm_num, by norm_num⟩, (0,0)) ∧
    ∀ x y, w (⟨⟨(0,1),zero_lt_one⟩, by norm_num, by norm_num⟩, (x,y)) +
      ‖x - y‖ ^ 2 / (2 * (1 - 0)) ≤ (1 + ζ) * z + (1 + ‖x‖ + ‖y‖) ^ α}
  have hD : IsClosed D := by
    let t : WindowTimes := ⟨⟨(0,1),zero_lt_one⟩, by norm_num, by norm_num⟩
    have he : D = {w : Window | z ≤ w (t, (0,0))} ∩ ⋂ (x : Plane) (y : Plane),
        {w : Window | w (t, (x,y)) + ‖x - y‖ ^ 2 / (2 * (1 - 0)) ≤
          (1 + ζ) * z + (1 + ‖x‖ + ‖y‖) ^ α} := by
      ext w
      simp only [D, t, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [he]
    exact (isClosed_le continuous_const (continuous_eval_const _)).inter
      (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((continuous_eval_const _).add continuous_const) continuous_const)
  refine ⟨(fun ω => window (L ω)) ⁻¹' D ∩ Bᶜ, (window_measurable L hD.measurableSet).inter hB.compl, ?_⟩
  filter_upwards [hrep] with ω hω
  classical
  have hlast : ω ∉ B ↔ ¬ ∃ w, (L ω, w) ∈ crossingFailure z := not_congr hω.symm.to_iff
  simp only [mem_inter_iff, mem_preimage, mem_compl_iff, hlast, D, mem_ofPred_eq,
    IsMeetingInterval, zero_add, crossingFailure, not_exists, Prod.forall]
  simp only [window, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  simp only [landscapeGain, landscapeValue, sub_self, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero]
  apply propext
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    exact ⟨⟨h1,h2⟩, fun X Y h => h.2.2.2.2.2 (h3 X Y h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1)⟩
  · rintro ⟨⟨h1,h2⟩,h3⟩
    refine ⟨zero_lt_one,h1,h2, fun X Y hx hy hb hX hY => ?_⟩
    exact not_not.mp fun hn => h3 X Y ⟨hx,hy,hb,hX,hY,hn⟩

end KPZ.GoodScalesProof
