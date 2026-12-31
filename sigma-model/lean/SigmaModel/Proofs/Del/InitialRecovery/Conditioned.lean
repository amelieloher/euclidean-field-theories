module

public import SigmaModel.Defs.Del.History
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import SigmaModel.Proofs.Del.InitialRecovery.Incoming
import SigmaModel.Proofs.Hist.LocalAgreement.Retained
import SigmaModel.Proofs.Hist.LocalAgreement.Coverage

/-!
# The history law of the first change restricted to histories missing a set (P2:L3871–3887)

`π_q^P` is `π_q` conditioned on no history meeting `P`. It does not depend on the spins of `q`
inside a set `A` whose bonds stay in `P`, and recovery leaves the spins on `P` unchanged.
-/

public section

namespace SigmaModel.DelInitialRecovery

open MeasureTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Del
  SigmaModel.InitialHistoryInput
open scoped ENNReal

variable {R n : ℕ} [NeZero R] [LinearOrder (InitialLabel R)]
  {d : StepData (Site R R) Empty (Site R R) (InitialLabel R) n} {t : Tests}
  {C c₀ cPath : ℝ} {P : ℕ}

/-- The collections with no history meeting `Q`. -/
@[expose] def missing (d : NoNoise R n (InitialLabel R)) (Q : Finset (Site R R)) :
    Set d.Collection :=
  {γ | ∀ g ∈ memberList γ, g ∉ avoiding d Q}

theorem mem_memberList (γ : d.Collection) (g : d.Word) :
    g ∈ memberList γ ↔ ∃ j, γ j = Sum.inr g := by
  unfold memberList members
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j, -, hj⟩
    exact ⟨j, Sum.getRight?_eq_some_iff.mp hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by simp [hj], by simp [hj]⟩

theorem measurableSet_avoiding (Q : Finset (Site R R)) : MeasurableSet (avoiding d Q) :=
  (HistoryLocalAgreement.measurable_shape d fun s =>
    (s.1.biUnion (fun j => (d.rules j).patch) ∩ Q).Nonempty).setOf

theorem measurableSet_missing (Q : Finset (Site R R)) : MeasurableSet (missing d Q) := by
  have h : missing d Q = ⋂ j, (fun γ : d.Collection => γ j) ⁻¹'
      {a | Sum.elim (fun _ => True) (fun g => g ∉ avoiding d Q) a} := by
    ext γ
    simp only [missing, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, mem_memberList]
    constructor
    · intro h j
      rcases hj : γ j with a | g
      · trivial
      · exact h g ⟨j, hj⟩
    · rintro h g ⟨j, hj⟩
      have := h j
      rwa [hj] at this
  rw [h]
  refine MeasurableSet.iInter fun j => (measurable_pi_apply j) ?_
  refine measurableSet_sum_iff.mpr ⟨?_, ?_⟩
  · exact MeasurableSet.const True
  · exact (measurableSet_avoiding Q).compl

/-- The weight with excluded histories is the restriction of the full weight. -/
theorem weight_avoiding (Q : Finset (Site R R)) (r : State (Site R R) Empty n) :
    d.weight (avoiding d Q) r = (missing d Q).indicator (d.weight ∅ r) := by
  classical
  funext γ
  have h : d.active (avoiding d Q) r γ ↔ d.active ∅ r γ ∧ γ ∈ missing d Q := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, fun g hg => ⟨Set.notMem_empty g, (h3 g hg).2⟩⟩, fun g hg => (h3 g hg).1⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, h2, fun g hg => ⟨h4 g hg, (h3 g hg).2⟩⟩
  unfold Set.indicator StepData.weight
  by_cases hm : γ ∈ missing d Q
  · rw [ite_eq_left hm]
    exact if_congr (h.trans (and_iff_left hm)) rfl rfl
  · rw [ite_eq_right hm, ite_eq_right fun ha => hm (h.mp ha).2]

/-- The facts of p.cpt.history used at the first change. -/
structure Laws (d : StepData (Site R R) Empty (Site R R) (InitialLabel R) n) : Prop where
  finite : IsFiniteMeasure (d.weights ∅).reference
  weight : ∀ Q, Measurable (Function.uncurry (d.weight (avoiding d Q)))
  full : Measurable (Function.uncurry (d.weight ∅))
  undo : Measurable (Function.uncurry (d.weights ∅).undo)
  nonneg : ∀ r γ, 0 ≤ d.weight ∅ r γ
  integrable : ∀ r, Integrable (d.weight ∅ r) (d.weights ∅).reference
  one_le : ∀ Q r, 1 ≤ d.Z (avoiding d Q) r
  prob : ∀ r, IsProbabilityMeasure (d.π ∅ r)
  probQ : ∀ Q r, IsProbabilityMeasure (d.π (avoiding d Q) r)
  active : ∀ r, ∀ᵐ γ ∂d.π ∅ r, d.active ∅ r γ
  activeQ : ∀ Q r, ∀ᵐ γ ∂d.π (avoiding d Q) r, d.active (avoiding d Q) r γ

theorem laws (hn : 3 ≤ n) (hR : 3 ≤ R) (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcP : 0 < cPath)
    (rp : RuleProperties d C P c₀ cPath) (rs : RuleSmooth d C P) (hch : d.chart = Set.univ) :
    Laws d := by
  have hmem (r : State (Site R R) Empty n) : r ∈ d.chart := by rw [hch]; trivial
  have h := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcP R hR _ _ _ d rp rs
  obtain ⟨hfin, -, hw, hu, hnn, hr⟩ := h ∅ MeasurableSet.empty
  refine ⟨hfin, fun Q => (h _ (measurableSet_avoiding Q)).2.2.1, hw, hu,
    fun r γ => hnn r (hmem r) γ, fun r => (hr r (hmem r)).1,
    fun Q r => ((h _ (measurableSet_avoiding Q)).2.2.2.2.2 r (hmem r)).2.1,
    fun r => (hr r (hmem r)).2.2.1,
    fun Q r => ((h _ (measurableSet_avoiding Q)).2.2.2.2.2 r (hmem r)).2.2.1,
    fun r => (hr r (hmem r)).2.2.2,
    fun Q r => ((h _ (measurableSet_avoiding Q)).2.2.2.2.2 r (hmem r)).2.2.2⟩

/-- The restricted law is the conditioned law. -/
theorem π_avoiding (L : Laws d) (Q : Finset (Site R R)) (r : State (Site R R) Empty n) :
    d.π (avoiding d Q) r =
      ENNReal.ofReal (d.Z ∅ r / d.Z (avoiding d Q) r) • (d.π ∅ r).restrict (missing d Q) := by
  have hZ : 0 < d.Z ∅ r := by
    have h := L.one_le ∅ r
    have he : avoiding d ∅ = ∅ := by
      ext g
      simp [avoiding]
    rw [he] at h
    linarith
  have hZQ : 0 < d.Z (avoiding d Q) r := zero_lt_one.trans_le (L.one_le Q r)
  have hwm : Measurable (d.weight ∅ r) := L.full.comp measurable_prodMk_left
  change (d.weights ∅).reference.withDensity
      (fun γ => ENNReal.ofReal (d.weight (avoiding d Q) r γ / d.Z (avoiding d Q) r)) =
    _ • ((d.weights ∅).reference.withDensity
      (fun γ => ENNReal.ofReal (d.weight ∅ r γ / d.Z ∅ r))).restrict (missing d Q)
  rw [restrict_withDensity (measurableSet_missing Q),
    ← withDensity_indicator (measurableSet_missing Q),
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg _ (funext fun γ => ?_)
  rw [weight_avoiding, Pi.smul_apply, smul_eq_mul]
  by_cases hm : γ ∈ missing d Q
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm,
      ← ENNReal.ofReal_mul (div_nonneg hZ.le hZQ.le)]
    congr 1
    field_simp
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]
    simp

/-- The conditioning probability is the ratio of the partition functions. -/
theorem measureReal_missing (L : Laws d) (Q : Finset (Site R R))
    (r : State (Site R R) Empty n) :
    (d.π ∅ r).real (missing d Q) = d.Z (avoiding d Q) r / d.Z ∅ r := by
  have hZ : 0 < d.Z ∅ r := by
    have h := L.one_le ∅ r
    have he : avoiding d ∅ = ∅ := by
      ext g
      simp [avoiding]
    rw [he] at h
    linarith
  have hZQ : 0 < d.Z (avoiding d Q) r := zero_lt_one.trans_le (L.one_le Q r)
  have h1 := L.probQ Q r
  have h2 := congrArg (fun μ : Measure d.Collection => μ Set.univ) (π_avoiding L Q r)
  simp only [measure_univ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at h2
  have h3 := congrArg ENNReal.toReal h2
  rw [ENNReal.toReal_one, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg hZ.le hZQ.le)] at h3
  change ((d.π ∅ r) (missing d Q)).toReal = _
  field_simp at h3 ⊢
  linarith

/-! ### Locality -/

private theorem sites_subset_compl {Q : Finset (Site R R)} {g : d.Word}
    (h : g ∉ avoiding d Q) : g.sites ⊆ Finset.univ \ Q := by
  intro x hx
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hq => h ?_⟩
  exact ⟨x, Finset.mem_inter.mpr ⟨hx, hq⟩⟩

/-- Recovery by histories missing `Q` leaves the field on `Q` unchanged. -/
theorem undo_agree_on (rp : RuleProperties d C P c₀ cPath) {Q : Finset (Site R R)}
    {γ : d.Collection} (hv : Collection.Valid d.cap γ) (hm : γ ∈ missing d Q)
    (r : State (Site R R) Empty n) : d.Agree Q r (Collection.undo γ r) := by
  have h := HistoryLocalAgreement.undo_fixed rp (B := Finset.univ \ Q) (r := r) γ fun g hg => by
    obtain ⟨j, hj⟩ := (mem_memberList γ g).mp hg
    exact ⟨(hv.1 j g hj).1.1, sites_subset_compl (hm g hg)⟩
  intro z hz
  exact h z (by simpa using hz)

/-- The weight of a collection missing `Q` does not depend on the field inside `A`. -/
theorem weight_local (rp : RuleProperties d C P c₀ cPath) (hstep : InitialStep d t)
    {A Q : Finset (Site R R)} (hAQ : A ⊆ Q)
    (hnear : ∀ e : Bond R, e.1 ∈ A ∨ e.tip ∈ A → e.1 ∈ Q ∧ e.tip ∈ Q)
    {r r' : State (Site R R) Empty n} (hrr : d.Agree (Finset.univ \ A) r r')
    {γ : d.Collection} (hm : γ ∈ missing d Q) : d.weight ∅ r γ = d.weight ∅ r' γ := by
  have hb : d.b ≠ 0 := by
    have := rp.positive.2.1
    positivity
  have hch : d.chart = Set.univ := hstep.2.2.1
  have hblock : d.block = id := hstep.1
  have hlw (hv : Collection.Valid d.cap γ) (g : d.Word) (hg : g ∈ memberList γ) :
      d.localWeight g r = d.localWeight g r' := by
    obtain ⟨j, hj⟩ := (mem_memberList γ g).mp hg
    refine HistoryLocalAgreement.localWeight_eq_of_agree rp g (hv.1 j g hj).1 fun z hz => ?_
    refine hrr z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hA => ?_⟩)
    exact (Finset.mem_sdiff.mp (sites_subset_compl (hm g hg) hz)).2 (hAQ hA)
  have hact : d.active ∅ r γ ↔ d.active ∅ r' γ := by
    unfold StepData.active
    rw [hch]
    simp only [Set.mem_univ, true_and]
    refine and_congr_right fun hv => ?_
    exact forall₂_congr fun g hg => by rw [hlw hv g hg]
  unfold StepData.weight
  by_cases ha : d.active ∅ r γ
  swap
  · rw [ite_eq_right ha, ite_eq_right (mt hact.mpr ha)]
  have hv : Collection.Valid d.cap γ := ha.2.1
  rw [ite_eq_left ha, ite_eq_left (hact.mp ha)]
  congr 1
  swap
  · exact congrArg List.prod (List.map_congr_left fun g hg => hlw hv g hg)
  have hu := HistoryLocalAgreement.undo_agree rp γ hrr
  have hQ := undo_agree_on rp hv hm r
  have hQ' := undo_agree_on rp hv hm r'
  have hfine (s s' : State (Site R R) Empty n) (B : Finset (Site R R)) (h : d.Agree B s s')
      (x : Site R R) (hx : x ∈ B) : s.1 x = s'.1 x :=
    h (Sum.inl x) (by simpa [StepData.blockOf, hblock] using hx)
  have hE : d.energy (Collection.undo γ r) - d.energy r =
      d.energy (Collection.undo γ r') - d.energy r' := by
    simp only [energy_eq hstep hb, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : e.1 ∈ A ∨ e.tip ∈ A
    · obtain ⟨h1, h2⟩ := hnear e he
      rw [← hfine _ _ _ hQ _ h1, ← hfine _ _ _ hQ _ h2, ← hfine _ _ _ hQ' _ h1,
        ← hfine _ _ _ hQ' _ h2, sub_self, sub_self]
    · rw [not_or] at he
      have h1 : e.1 ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he.1⟩
      have h2 : e.tip ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he.2⟩
      rw [hfine _ _ _ hu _ h1, hfine _ _ _ hu _ h2, hfine _ _ _ hrr _ h1,
        hfine _ _ _ hrr _ h2]
  unfold StepData.exponent
  rw [hE]

/-- The restricted law does not depend on the field inside `A`. -/
theorem π_local (rp : RuleProperties d C P c₀ cPath) (hstep : InitialStep d t)
    {A Q : Finset (Site R R)} (hAQ : A ⊆ Q)
    (hnear : ∀ e : Bond R, e.1 ∈ A ∨ e.tip ∈ A → e.1 ∈ Q ∧ e.tip ∈ Q)
    {r r' : State (Site R R) Empty n} (hrr : d.Agree (Finset.univ \ A) r r') :
    d.π (avoiding d Q) r = d.π (avoiding d Q) r' := by
  have hw : d.weight (avoiding d Q) r = d.weight (avoiding d Q) r' := by
    rw [weight_avoiding, weight_avoiding]
    funext γ
    by_cases hm : γ ∈ missing d Q
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm,
        weight_local rp hstep hAQ hnear hrr hm]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]
  have hZ : d.Z (avoiding d Q) r = d.Z (avoiding d Q) r' :=
    congrArg (fun w : d.Collection → ℝ => ∫ γ, w γ ∂(d.weights ∅).reference) hw
  change (d.weights ∅).reference.withDensity
      (fun γ => ENNReal.ofReal (d.weight (avoiding d Q) r γ / d.Z (avoiding d Q) r)) =
    (d.weights ∅).reference.withDensity
      (fun γ => ENNReal.ofReal (d.weight (avoiding d Q) r' γ / d.Z (avoiding d Q) r'))
  rw [hw, hZ]

end SigmaModel.DelInitialRecovery
