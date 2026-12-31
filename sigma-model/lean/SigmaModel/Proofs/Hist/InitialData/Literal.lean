module

public import SigmaModel.Proofs.Hist.Data.Basic
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import SigmaModel.Proofs.Compact.Minimum.Chart

/-!
# Literal fields for HistoryInitialData (P2:L1482–1506, L1809–1815)

The first stage uses the whole spin product, the nearest-neighbour energy,
and constant incoming cutoffs.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist

namespace SigmaModel.HistoryInitialData

variable {R n : ℕ} [NeZero R]
  {t : Tests} {b : ℝ} {rules : InitialLabel R → MoveRule (Site R R) Empty (Site R R) id noObs n}
  {E : PathEquivs rules} {budget cap : ℕ}

theorem energy_eq (hb : b ≠ 0) (r : State (Site R R) Empty n) :
    (initialData t b rules E budget cap).energy r = torusEnergy 1 r.1 := by
  unfold initialData
  simp only [torusEnergy, energyOn, bondEnergy, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  field_simp

theorem energy_fields :
    Measurable (initialData t b rules E budget cap).energy ∧
      SmoothOn (initialData t b rules E budget cap).energy
        (initialData t b rules E budget cap).chart := by
  let d := initialData t b rules E budget cap
  have hc : Continuous d.energy :=
    ((continuous_energyOn b Finset.univ).comp continuous_fst).div_const b
  refine ⟨hc.measurable, ?_⟩
  unfold SmoothOn
  let A : Set ((Site R R ⊕ Empty) → Amb n) := ambientChart Set.univ
  change ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension (d.energy ∘ splitState)) A
  have hhat (x : Site R R) :
      ContDiffOn ℝ (↑(⊤ : ENat)) (fun v : (Site R R ⊕ Empty) → Amb n => hat (v (Sum.inl x))) A := by
    intro v hv
    obtain ⟨hv, -⟩ := hv
    have he := (contDiff_apply ℝ (Amb n) (n := (↑(⊤ : ENat) : WithTop ENat))
      (Sum.inl x : Site R R ⊕ Empty)).contDiffAt (x := v)
    exact ((CompactMinimumTools.hat_contDiffAt (hv (Sum.inl x))).comp v he).contDiffWithinAt
  have hs (x y : Site R R) :
      ContDiffOn ℝ (↑(⊤ : ENat)) (fun v : (Site R R ⊕ Empty) → Amb n =>
        b / 2 * ‖hat (v (Sum.inl x)) - hat (v (Sum.inl y))‖ ^ 2) A :=
    contDiffOn_const.mul ((contDiff_norm_sq ℝ).comp_contDiffOn ((hhat x).sub (hhat y)))
  have hsum : ContDiffOn ℝ (↑(⊤ : ENat)) (fun v : (Site R R ⊕ Empty) → Amb n =>
      ∑ i : Fin 2, ∑ x ∈ bondsMeeting (Finset.univ : Finset (Site R R)) i,
        b / 2 * ‖hat (v (Sum.inl x)) - hat (v (Sum.inl (x + step R R i)))‖ ^ 2) A :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun x _ => hs x _
  apply (hsum.div_const b).congr
  rintro v ⟨hv, -⟩
  simp only [normalizedExtension, dite_eq_left hv, Function.comp_apply, d, initialData,
    splitState, torusEnergy, energyOn, bondEnergy, unitSpin]

theorem normalizer (hn : 0 < n) :
    Integrable (initialData t b rules E budget cap).inWeight
        (initialData t b rules E budget cap).area ∧
      0 < ∫ r, (initialData t b rules E budget cap).inWeight r
        ∂(initialData t b rules E budget cap).area := by
  let d := initialData t b rules E budget cap
  let := isProbabilityMeasure_sphUnif hn
  let : IsProbabilityMeasure d.area := by
    unfold d StepData.area productUnif
    infer_instance
  have hw (r : State (Site R R) Empty n) : d.inWeight r = Real.exp (-b * d.energy r) := by
    simp [StepData.inWeight, d, initialData]
  have hc : Continuous d.energy :=
    ((continuous_energyOn b Finset.univ).comp continuous_fst).div_const b
  have hcw : Continuous d.inWeight := by
    rw [funext hw]
    exact Real.continuous_exp.comp (continuous_const.mul hc)
  have hi := hcw.integrable_of_hasCompactSupport (μ := d.area)
    (HasCompactSupport.of_compactSpace _)
  have hp (r : State (Site R R) Empty n) : 0 < d.inWeight r := hw r ▸ Real.exp_pos _
  refine ⟨hi, (integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun r => (hp r).le) hi).mpr ?_⟩
  rw [show Function.support d.inWeight = Set.univ by ext r; simp [(hp r).ne']]
  simp

theorem output_measurable :
    MeasurableSet (initialData t b rules E budget cap).output :=
  ((CompactLaws.isOpen_ecut_lt t.rate (8 * t.T)).preimage continuous_fst).measurableSet

theorem pass_output (ht : t.Valid) (hg : CutoffGuards (R := R) (n := n) t)
    (hpass : ∀ j r, (rules j).pass r = t.initialPass b r.1 j)
    (r : State (Site R R) Empty n) (hp : ∀ j, 0 < (rules j).pass r) :
    r ∈ (initialData t b rules E budget cap).output := by
  have hT : 0 < t.T := ht.2.2.2.2.2.2.2.1
  change Ecut t.rate r.1 < 8 * t.T
  apply (CompactLaws.ecut_lt_iff _ _ _).mpr
  intro x
  have hx := hp (Sum.inr x)
  rw [hpass] at hx
  change 0 < t.cut.f (t.Ezero r.1 x / t.T) at hx
  have hE : t.Ezero r.1 x / t.T < 2 := by
    by_contra! h
    rw [t.cut.zero _ h] at hx
    exact (lt_irrefl 0) hx
  have hE' := (div_lt_iff₀ hT).mp hE
  linarith [(hg.2.2 r.1 x).2]

theorem cutoff_smooth (z : Site R R ⊕ Empty) :
    SmoothOn ((initialData t b rules E budget cap).cutoff z) Set.univ := by
  unfold SmoothOn
  refine (contDiffOn_const (c := (1 : ℝ))).congr ?_
  rintro v ⟨hv, -⟩
  simp [normalizedExtension, hv, initialData]

theorem cutoff_jet {m : ℕ} (I : Fin m → Site R R ⊕ Empty) (v : Fin m → Amb n)
    (r : State (Site R R) Empty n) (z : Site R R ⊕ Empty) :
    |jointJet ((initialData t b rules E budget cap).cutoff z) r I v| ≤ 1 := by
  let q := joinState r
  let f : Config (Site R R ⊕ Empty) n → ℝ :=
    (initialData t b rules E budget cap).cutoff z ∘ splitState
  let x : (Site R R ⊕ Empty) → Amb n := fun z => q z
  have hx : x ∈ ambientChart Set.univ :=
    CompactMinimumTools.chart_ambient_coe _ (Set.mem_univ q)
  have he : Filter.EventuallyEq (nhds x) (normalizedExtension f) (fun _ => (1 : ℝ)) := by
    filter_upwards [(CompactMinimumTools.isOpen_ambientChart isOpen_univ).eventually_mem hx]
      with y hy
    obtain ⟨hy, -⟩ := hy
    simp [normalizedExtension, hy, f, initialData]
  have hj := (he.iteratedFDeriv ℝ m).eq_of_nhds
  change |iteratedFDeriv ℝ m (normalizedExtension f) x (fun i => Pi.single (I i) (v i))| ≤ 1
  rw [hj]
  by_cases hm : m = 0
  · subst m
    simp [iteratedFDeriv_zero_apply]
  · rw [iteratedFDeriv_const_of_ne hm]
    simp

theorem labels_le
    (hcentre : ∀ j, (rules j).centre = (initialPassData (n := n) t b).centre j)
    (x : Site R R) : (Finset.univ.filter fun j => (rules j).centre = x).card ≤ 3 := by
  classical
  let S : Finset (InitialLabel R) :=
    {Sum.inr x} ∪ (Finset.univ : Finset (Fin 2)).image (fun i => Sum.inl (x, i))
  have hs : (Finset.univ.filter fun j => (rules j).centre = x) ⊆ S := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    rw [hcentre] at h
    rcases j with ⟨y, i⟩ | y
    · change y = x at h
      subst y
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · change y = x at h
      subst y
      exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  refine (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans ?_)
  have hi := Finset.card_image_le (s := (Finset.univ : Finset (Fin 2)))
    (f := fun i => (Sum.inl (x, i) : InitialLabel R))
  simpa using Nat.add_le_add_left hi 1

theorem block_size (x : Site R R) :
    (Finset.univ.filter fun z => (initialData t b rules E budget cap).blockOf z = x).card ≤ 1 := by
  classical
  have h : (Finset.univ.filter fun z =>
      (initialData t b rules E budget cap).blockOf z = x) ⊆ {Sum.inl x} := by
    intro z hz
    have he := (Finset.mem_filter.mp hz).2
    rcases z with y | y
    · change y = x at he
      subst y
      exact Finset.mem_singleton_self _
    · exact y.elim
  simpa using Finset.card_le_card h

theorem cutoff_count (j : InitialLabel R) :
    (Finset.univ.filter fun z =>
      ((initialData t b rules E budget cap).cutoffPatch z ∩ (rules j).moving).Nonempty).card ≤
      (rules j).moving.card := by
  classical
  have h : (Finset.univ.filter fun z =>
      ((initialData t b rules E budget cap).cutoffPatch z ∩ (rules j).moving).Nonempty) ⊆
      (rules j).moving.map (Function.Embedding.inl : Site R R ↪ Site R R ⊕ Empty) := by
    intro z hz
    have hn := (Finset.mem_filter.mp hz).2
    rcases z with x | y
    · change ({x} ∩ (rules j).moving).Nonempty at hn
      obtain ⟨w, hw⟩ := hn
      obtain ⟨hwx, hwm⟩ := Finset.mem_inter.mp hw
      have he := Finset.mem_singleton.mp hwx
      subst w
      exact Finset.mem_map.mpr ⟨x, hwm, rfl⟩
    · exact y.elim
  simpa using Finset.card_le_card h

end SigmaModel.HistoryInitialData
