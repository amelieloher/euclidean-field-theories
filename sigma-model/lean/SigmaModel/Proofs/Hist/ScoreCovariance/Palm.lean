module

public import SigmaModel.Defs.Hist.Deletion
public import SigmaModel.Statements.Hist.Rates

/-!
# Insertion balance for integrable tests

Tools for HistoryScoreCovariance (P2:L1997–2016, L2129–2134): finiteness of the history
references, measurability of insertion and deletion, the history law at a fixed endpoint, and
the Palm balance P2:L2054–2058 extended from nonnegative to integrable complex tests.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.HistoryScoreCovariance

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]

/-- A fibre inclusion of a countable disjoint union is a measurable embedding. -/
theorem measurableEmbedding_sigmaMk {ι : Type*} [Countable ι] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (i : ι) :
    MeasurableEmbedding (Sigma.mk i : β i → Sigma β) where
  injective := sigma_mk_injective
  measurable := Measurable.of_le_map (iInf_le _ i)
  measurableSet_image' := by
    intro s hs
    refine MeasurableSpace.measurableSet_iInf.mpr fun k => ?_
    change MeasurableSet (Sigma.mk k ⁻¹' (Sigma.mk i '' s))
    by_cases h : k = i
    · subst h
      rwa [Set.preimage_image_eq _ sigma_mk_injective]
    · have : Sigma.mk k ⁻¹' (Sigma.mk i '' s) = (∅ : Set (β k)) := by
        ext x
        simp [Ne.symm h]
      rw [this]
      exact .empty

/-- Measurability on a product with a countable disjoint union, fibre by fibre. -/
theorem measurable_prod_sigma {α ι γ : Type*} [Countable ι] {β : ι → Type*}
    [MeasurableSpace α] [∀ i, MeasurableSpace (β i)] [MeasurableSpace γ]
    {f : α × Sigma β → γ} (hf : ∀ i, Measurable fun p : α × β i => f (p.1, ⟨i, p.2⟩)) :
    Measurable f := by
  intro t ht
  have h : f ⁻¹' t = ⋃ i, Prod.map id (Sigma.mk i) ''
      ((fun p : α × β i => f (p.1, ⟨i, p.2⟩)) ⁻¹' t) := by
    ext ⟨a, i, b⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · exact fun h => ⟨i, (a, b), h, rfl⟩
    · rintro ⟨k, ⟨a', b'⟩, hm, he⟩
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      rwa [he] at hm
  rw [h]
  exact .iUnion fun i => (MeasurableEmbedding.id.prodMap
    (measurableEmbedding_sigmaMk i)).measurableSet_image.mpr (hf i ht)

variable (d : StepData X Y (Site R R) J n)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
theorem measurable_erase (j : J) :
    Measurable fun γ : d.Collection => Collection.erase γ j :=
  measurable_update_left

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_insert :
    Measurable fun z : d.Collection × d.Word => Collection.insert z.1 z.2 := by
  classical
  refine measurable_prod_sigma fun s => ?_
  by_cases h : s.failures.Nonempty
  · simp only [Collection.insert, dite_eq_left h]
    refine Measurable.of_eval fun k => ?_
    by_cases hk : k = s.failures.min' h
    · subst hk
      simp only [Function.update_self]
      exact measurable_inr.comp
        ((measurableEmbedding_sigmaMk s).measurable.comp measurable_snd)
    · simp only [Function.update_of_ne hk]
      exact (measurable_pi_apply k).comp measurable_fst
  · simp only [Collection.insert, dite_eq_right h]
    exact measurable_fst

/-- The deletion sum over the members of a collection. -/
def deleteSum {β : Type*} [AddCommMonoid β] (F : d.Collection × d.Word → β)
    (γ : d.Collection) : β :=
  ∑ j : J, Sum.elim (fun _ => 0) (fun g => F (Collection.erase γ j, g)) (γ j)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem measurable_deleteSum {β : Type*} [AddCommMonoid β] [MeasurableSpace β]
    [MeasurableAdd₂ β] {F : d.Collection × d.Word → β} (hF : Measurable F) :
    Measurable (deleteSum d F) := by
  refine Finset.measurable_sum _ fun j _ => ?_
  have h : Measurable fun z : d.Collection × (Unit ⊕ d.Word) =>
      Sum.elim (fun _ => (0 : β)) (fun g => F (Collection.erase z.1 j, g)) z.2 := by
    have h' : Measurable (Sum.elim (fun _ : d.Collection × Unit => (0 : β))
        (fun p : d.Collection × d.Word => F (Collection.erase p.1 j, p.2))) :=
      measurable_const.sumElim
        (hF.comp (((measurable_erase d j).comp measurable_fst).prodMk measurable_snd))
    convert h'.comp (MeasurableEquiv.prodSumDistrib d.Collection Unit d.Word).measurable
      using 1
    funext z
    obtain ⟨γ, u | g⟩ := z <;> rfl
  exact h.comp (measurable_id.prodMk (measurable_pi_apply j))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem deleteSum_map {β β' : Type*} [AddCommMonoid β] [AddCommMonoid β']
    (φ : β →+ β') (F : d.Collection × d.Word → β) (γ : d.Collection) :
    φ (deleteSum d F γ) = deleteSum d (fun z => φ (F z)) γ := by
  rw [deleteSum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases γ j <;> simp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem deleteSum_sub (F G : d.Collection × d.Word → ℝ) (γ : d.Collection) :
    deleteSum d (fun z => F z - G z) γ = deleteSum d F γ - deleteSum d G γ := by
  rw [deleteSum, deleteSum, deleteSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases γ j <;> simp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem deleteSum_nonneg {F : d.Collection × d.Word → ℝ} (hF : ∀ z, 0 ≤ F z)
    (γ : d.Collection) : 0 ≤ deleteSum d F γ := by
  refine Finset.sum_nonneg fun j _ => ?_
  cases γ j
  · exact le_rfl
  · exact hF _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem deleteSum_ofReal {F : d.Collection × d.Word → ℝ} (hF : ∀ z, 0 ≤ F z)
    (γ : d.Collection) :
    deleteSum d (fun z => ENNReal.ofReal (F z)) γ = ENNReal.ofReal (deleteSum d F γ) := by
  rw [deleteSum, deleteSum, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun j _ => ?_
    cases γ j <;> simp
  · intro j _
    cases γ j
    · exact le_rfl
    · exact hF _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The word reference has finite mass at a fixed volume. -/
theorem isFiniteMeasure_historyReference (h : ∀ j, (d.rules j).Normalized) :
    IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap) := by
  have : ∀ j, IsProbabilityMeasure (d.rules j).reference := fun j => (h j).1
  have : IsFiniteMeasure priorityReference := by
    unfold priorityReference
    exact ⟨by simp [Real.volume_Icc]⟩
  have : ∀ (s : Shape J d.budget) (i : Fin s.2.1.val),
      IsFiniteMeasure (markReference (rules := d.rules) s i) := by
    intro s i
    unfold markReference
    split <;> infer_instance
  have : IsFiniteMeasure (wordReference (rules := d.rules) (budget := d.budget)) := by
    unfold wordReference
    rw [Measure.sum_fintype]
    infer_instance
  unfold historyReference
  infer_instance

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Birth rates are nonnegative. -/
theorem rate_nonneg (E : Set d.Word) (r : State X Y n) (γ : d.Collection) (g : d.Word) :
    0 ≤ d.rate E r γ g := by
  classical
  unfold StepData.rate
  split
  · next h => exact mul_nonneg h.2.2.2.1.le (Real.exp_pos _).le
  · exact le_rfl

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem admits_of_rate_ne_zero {E : Set d.Word} {r : State X Y n} {γ : d.Collection}
    {g : d.Word} (h : d.rate E r γ g ≠ 0) : d.admits E r γ g := by
  classical
  by_contra hn
  exact h (by simp [StepData.rate, hn])

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem rate_mul_delta (E : Set d.Word) (r : State X Y n) (F : d.Collection → ℂ)
    (γ : d.Collection) (g : d.Word) :
    (d.rate E r γ g : ℂ) * d.delta E r F γ g =
      (d.rate E r γ g : ℂ) * (F (Collection.insert γ g) - F γ) := by
  classical
  by_cases h : d.admits E r γ g
  · simp [StepData.delta, h]
  · simp [StepData.rate, h]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem weight_nonneg (E : Set d.Word) (r : State X Y n) (γ : d.Collection) :
    0 ≤ d.weight E r γ := by
  classical
  unfold StepData.weight
  split
  · next h =>
    refine mul_nonneg (Real.exp_pos _).le (List.prod_nonneg fun a ha => ?_)
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    exact (h.2.2 g hg).2.le
  · exact le_rfl

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem active_of_weight_ne_zero {E : Set d.Word} {r : State X Y n} {γ : d.Collection}
    (h : d.weight E r γ ≠ 0) : d.active E r γ := by
  classical
  by_contra hn
  exact h (by simp [StepData.weight, hn])

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The history law is either zero or a probability, and is carried by active states. -/
theorem law_cases (E : Set d.Word) (r : State X Y n) :
    d.π E r = 0 ∨ IsProbabilityMeasure (d.π E r) ∧ ∀ᵐ γ ∂d.π E r, d.active E r γ := by
  set h := d.weights E with hh
  have hw : ∀ γ, 0 ≤ h.weight r γ := weight_nonneg d E r
  have hπ : d.π E r =
      h.reference.withDensity fun γ => ENNReal.ofReal (h.weight r γ / h.Z r) := rfl
  by_cases hZ : h.Z r = 0
  · left
    rw [hπ, hZ]
    simp
  · right
    have hi : Integrable (h.weight r) h.reference := by
      by_contra hn
      exact hZ (integral_undef hn)
    have hZ0 : 0 ≤ h.Z r := integral_nonneg hw
    refine ⟨⟨?_⟩, ?_⟩
    · rw [hπ, withDensity_apply _ .univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
          (.of_forall fun γ => div_nonneg (hw γ) hZ0), integral_div]
      change ENNReal.ofReal (h.Z r / h.Z r) = 1
      rw [div_self hZ, ENNReal.ofReal_one]
    · rw [hπ, ae_withDensity_iff' (hi.div_const _).aemeasurable.ennreal_ofReal]
      refine .of_forall fun γ hγ => active_of_weight_ne_zero d fun h0 => hγ ?_
      change ENNReal.ofReal (d.weight E r γ / h.Z r) = 0
      rw [h0]
      simp

/-- The insertion measure on a collection together with the inserted word. -/
noncomputable def birthMeasure (E : Set d.Word) (r : State X Y n) :
    Measure (d.Collection × d.Word) :=
  ((d.π E r).prod (historyReference (rules := d.rules) (budget := d.budget) d.cap)).withDensity
    fun z => ENNReal.ofReal (d.rate E r z.1 z.2)

/-- P2:L2054–2058, in the form of an identity of the two measures. -/
def Balanced (E : Set d.Word) (r : State X Y n) : Prop :=
  ∀ F : d.Collection × d.Word → ℝ≥0∞, Measurable F →
    ∫⁻ γ, deleteSum d F γ ∂d.π E r = ∫⁻ z, F z ∂birthMeasure d E r

theorem balanced {C c₀ cPath : ℝ} {P : ℕ} (hB : HistoryInsertionBalance.Stmt) (hn : 3 ≤ n)
    (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcP : 0 < cPath) (hR : 3 ≤ R)
    (hp : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    {E : Set d.Word} (hE : MeasurableSet E) {r : State X Y n} (hr : r ∈ d.chart)
    (hm : Measurable fun z : d.Collection × d.Word => d.rate E r z.1 z.2) :
    Balanced d E r := by
  intro F hF
  have := isFiniteMeasure_historyReference d hp.normalized
  have h := hB n hn C P c₀ cPath hC hc₀ hcP R hR X Y J d hp hs E hE r hr F hF
  refine Eq.trans ?_ (h.trans ?_)
  · refine lintegral_congr fun γ => Finset.sum_congr rfl fun j _ => ?_
    cases γ j <;> rfl
  rw [birthMeasure, lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hF,
    lintegral_prod _ (hm.ennreal_ofReal.mul hF).aemeasurable]
  rfl

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem palm_pos {E : Set d.Word} {r : State X Y n} (hb : Balanced d E r)
    {H : d.Collection × d.Word → ℝ} (hH : Measurable H) (h0 : ∀ z, 0 ≤ H z)
    (hi : Integrable H (birthMeasure d E r)) :
    Integrable (deleteSum d H) (d.π E r) ∧
      ∫ γ, deleteSum d H γ ∂d.π E r = ∫ z, H z ∂birthMeasure d E r := by
  have h1 := hb _ hH.ennreal_ofReal
  simp_rw [deleteSum_ofReal d h0] at h1
  have hm := (measurable_deleteSum d hH).aestronglyMeasurable (μ := d.π E r)
  have h2 : ∀ᵐ γ ∂d.π E r, 0 ≤ deleteSum d H γ := .of_forall (deleteSum_nonneg d h0)
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal h2, h1]
    exact (hasFiniteIntegral_iff_ofReal (.of_forall h0)).mp hi.hasFiniteIntegral
  · rw [integral_eq_lintegral_of_nonneg_ae h2 hm, h1,
      integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hi.aestronglyMeasurable]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem palm_real {E : Set d.Word} {r : State X Y n} (hb : Balanced d E r)
    {H : d.Collection × d.Word → ℝ} (hH : Measurable H)
    (hi : Integrable H (birthMeasure d E r)) :
    Integrable (deleteSum d H) (d.π E r) ∧
      ∫ γ, deleteSum d H γ ∂d.π E r = ∫ z, H z ∂birthMeasure d E r := by
  have hp := palm_pos d hb (H := fun z => max (H z) 0) (hH.max measurable_const)
    (fun z => le_max_right _ _) hi.pos_part
  have hq := palm_pos d hb (H := fun z => max (-H z) 0) (hH.neg.max measurable_const)
    (fun z => le_max_right _ _) hi.neg_part
  have he : H = fun z => max (H z) 0 - max (-H z) 0 := by
    funext z
    rcases le_total 0 (H z) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hd : deleteSum d H = fun γ => deleteSum d (fun z => max (H z) 0) γ -
      deleteSum d (fun z => max (-H z) 0) γ := by
    funext γ
    rw [← deleteSum_sub, ← he]
  refine ⟨hd ▸ hp.1.sub hq.1, ?_⟩
  rw [hd, integral_sub hp.1 hq.1, hp.2, hq.2, ← integral_sub hi.pos_part hi.neg_part, ← he]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The balance for integrable complex tests. -/
theorem palm_complex {E : Set d.Word} {r : State X Y n} (hb : Balanced d E r)
    {H : d.Collection × d.Word → ℂ} (hH : Measurable H)
    (hi : Integrable H (birthMeasure d E r)) :
    Integrable (deleteSum d H) (d.π E r) ∧
      ∫ γ, deleteSum d H γ ∂d.π E r = ∫ z, H z ∂birthMeasure d E r := by
  have hre := palm_real d hb (H := fun z => (H z).re) (Complex.measurable_re.comp hH) hi.re
  have him := palm_real d hb (H := fun z => (H z).im) (Complex.measurable_im.comp hH) hi.im
  have e1 : (fun γ => (deleteSum d H γ).re) = deleteSum d (fun z => (H z).re) :=
    funext (deleteSum_map d Complex.reAddGroupHom H)
  have e2 : (fun γ => (deleteSum d H γ).im) = deleteSum d (fun z => (H z).im) :=
    funext (deleteSum_map d Complex.imAddGroupHom H)
  have hI : Integrable (deleteSum d H) (d.π E r) := by
    have h1 : Integrable (fun γ => ((deleteSum d H γ).re : ℂ) +
        (deleteSum d H γ).im * Complex.I) (d.π E r) :=
      ((e1 ▸ hre.1).ofReal).add (((e2 ▸ him.1).ofReal).mul_const _)
    simpa only [Complex.re_add_im] using h1
  refine ⟨hI, Complex.ext ?_ ?_⟩
  · have a := integral_re hI
    have b := integral_re hi
    simp only [RCLike.re_to_complex] at a b
    rw [← a, ← b, e1]
    exact hre.2
  · have a := integral_im hI
    have b := integral_im hi
    simp only [RCLike.im_to_complex] at a b
    rw [← a, ← b, e2]
    exact him.2

end SigmaModel.HistoryScoreCovariance
