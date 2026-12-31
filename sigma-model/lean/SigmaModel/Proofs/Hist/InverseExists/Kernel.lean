module

public import SigmaModel.Proofs.Hist.InverseExists.Measurable
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# HistoryInverseExists: the uniformized holding kernel
P2:L2061–2064, L2082. One step of the discrete chain: a member is removed or a
history is added with probability `ε` times its rate, otherwise the collection
is kept. The strength of the step depends only on the volume and the budget.
Inactive collections move as the empty collection does.
-/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact
open scoped ENNReal

namespace SigmaModel.HistoryInverseExists

open Hist

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n) (E : Set d.Word)

/-- The reference measure of one added history. -/
@[expose] noncomputable def ref : Measure d.Word :=
  historyReference (rules := d.rules) (budget := d.budget) d.cap

/-- The generator on real tests at an active state. -/
@[expose] noncomputable def gen (r : State X Y n) (f : d.Collection → ℝ)
    (γ : d.Collection) : ℝ :=
  (∑ j ∈ members γ, (f (Collection.erase γ j) - f γ)) +
    ∫ g, d.rate E r γ g * (f (Collection.insert γ g) - f γ) ∂ref d

/-- What the construction needs from the step at all states. -/
structure Setting : Prop where
  weight : Measurable (Function.uncurry (d.weight E))
  rate_le : ∀ r γ g, d.rate E r γ g ≤ 1
  prob : ∀ j, IsProbabilityMeasure (d.rules j).reference

/-- The step of the uniformization. -/
@[expose] noncomputable def step : ℝ :=
  ((Fintype.card J : ℝ) + (ref d).real Set.univ + 1)⁻¹

variable {d E}

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma rate_nonneg (r : State X Y n) (γ : d.Collection) (g : d.Word) :
    0 ≤ d.rate E r γ g := by
  classical
  unfold StepData.rate
  split_ifs with h
  · exact mul_nonneg h.2.2.2.1.le (Real.exp_pos _).le
  · exact le_rfl

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma rate_of_not {r : State X Y n} {γ : d.Collection} {g : d.Word}
    (h : ¬d.admits E r γ g) : d.rate E r γ g = 0 := by
  classical
  unfold StepData.rate
  exact ite_eq_right h

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma Setting.finite (S : Setting d E) : IsFiniteMeasure (ref d) :=
  finite_historyReference S.prob d.cap

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma step_pos : 0 < step d :=
  inv_pos.mpr (by have := measureReal_nonneg (μ := ref d) (s := Set.univ); positivity)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma step_le_one : step d ≤ 1 := by
  refine inv_le_one_of_one_le₀ ?_
  have := measureReal_nonneg (μ := ref d) (s := Set.univ)
  have : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  linarith

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma step_mul : step d * ((Fintype.card J : ℝ) + (ref d).real Set.univ) ≤ 1 := by
  have h1 := measureReal_nonneg (μ := ref d) (s := Set.univ)
  have h2 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  unfold step
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma measurableSet_active (S : Setting d E) :
    MeasurableSet {z : State X Y n × d.Collection | d.active E z.1 z.2} := by
  have h : {z : State X Y n × d.Collection | d.active E z.1 z.2} =
      {z | 0 < Function.uncurry (d.weight E) z} := by
    ext z
    exact weight_pos_iff.symm
  rw [h]
  exact measurableSet_lt measurable_const S.weight

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma measurableSet_addable :
    MeasurableSet {z : d.Collection × d.Word | Addable z.2 z.1} := by
  have h : {z : d.Collection × d.Word | Addable z.2 z.1} =
      {z | (fun a (s : Shape J d.budget) => s.failures.Nonempty ∧
        ∀ j t, a j = some t → Disjoint s.1 t.1) (fun j => slotShape (z.1 j)) z.2.1} := by
    refine Set.ext fun z => ?_
    obtain ⟨γ, g⟩ := z
    simp only [Set.mem_ofPred_eq]
    unfold Addable Word.compatible
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j t ht => ?_⟩
      rcases hs : γ j with u | k
      · simp [slotShape, hs] at ht
      · simp only [slotShape, hs, Sum.elim_inr, Option.some.injEq] at ht
        rw [← ht]
        exact h2 j k hs
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun j k hk => h2 j k.1 (by simp [slotShape, hk])⟩
  rw [h]
  exact measurableSet_shapes (rules := d.rules) (budget := d.budget)
    (fun a s => s.failures.Nonempty ∧ ∀ j t, a j = some t → Disjoint s.1 t.1)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The birth rate is jointly measurable in the field, the state and the history. -/
lemma measurable_rate (S : Setting d E) :
    Measurable (fun p : (State X Y n × d.Collection) × d.Word =>
      d.rate E p.1.1 p.1.2 p.2) := by
  classical
  have hw : Measurable (fun z : State X Y n × d.Collection => d.weight E z.1 z.2) := S.weight
  have hpair : Measurable (fun p : (State X Y n × d.Collection) × d.Word => (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hins : Measurable (fun p : (State X Y n × d.Collection) × d.Word =>
      (p.1.1, Collection.insert p.1.2 p.2)) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_insert_comp (measurable_snd.comp measurable_fst) measurable_snd)
  have hnum : Measurable (fun p : (State X Y n × d.Collection) × d.Word =>
      d.weight E p.1.1 (Collection.insert p.1.2 p.2)) :=
    Measurable.comp (g := fun z : State X Y n × d.Collection => d.weight E z.1 z.2)
      (f := fun p : (State X Y n × d.Collection) × d.Word =>
        (p.1.1, Collection.insert p.1.2 p.2)) hw hins
  have hden : Measurable (fun p : (State X Y n × d.Collection) × d.Word =>
      d.weight E p.1.1 p.1.2) :=
    Measurable.comp (g := fun z : State X Y n × d.Collection => d.weight E z.1 z.2)
      (f := Prod.fst) hw measurable_fst
  have hset : MeasurableSet
      {p : (State X Y n × d.Collection) × d.Word | Addable p.2 p.1.2} :=
    hpair measurableSet_addable
  have h : (fun p : (State X Y n × d.Collection) × d.Word => d.rate E p.1.1 p.1.2 p.2) =
      fun p => if Addable p.2 p.1.2 then
        d.weight E p.1.1 (Collection.insert p.1.2 p.2) / d.weight E p.1.1 p.1.2 else 0 :=
    funext fun p => rate_eq
  rw [h]
  exact Measurable.ite hset (hnum.div hden) measurable_const

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma measurable_rate_word (S : Setting d E) (r : State X Y n) (γ : d.Collection) :
    Measurable (fun g => d.rate E r γ g) :=
  (measurable_rate S).comp (measurable_const.prodMk measurable_id :
    Measurable fun g : d.Word => ((r, γ), g))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [NeZero R] in
lemma measurable_insert_word (γ : d.Collection) :
    Measurable (fun g : d.Word => Collection.insert γ g) :=
  measurable_insert_comp measurable_const measurable_id

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma integrable_rate_mul (S : Setting d E) (r : State X Y n) (γ : d.Collection)
    {φ : d.Word → ℝ} (hφ : Measurable φ) {M : ℝ} (hM : ∀ g, |φ g| ≤ M) :
    Integrable (fun g => d.rate E r γ g * φ g) (ref d) := by
  have := S.finite
  refine Integrable.of_bound
    ((measurable_rate_word S r γ).mul hφ).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rate_nonneg r γ g), ← one_mul M]
  exact mul_le_mul (S.rate_le r γ g) (hM g) (abs_nonneg _) zero_le_one

variable (d E)

/-- The substochastic jump part. -/
@[expose] noncomputable def jump (z : State X Y n × d.Collection) : Measure d.Collection :=
  (∑ j ∈ members z.2, ENNReal.ofReal (step d) • Measure.dirac (Collection.erase z.2 j)) +
    ((ref d).withDensity fun g => ENNReal.ofReal (step d * d.rate E z.1 z.2 g)).map
      (fun g => Collection.insert z.2 g)

/-- The jump part completed by holding. -/
@[expose] noncomputable def held (z : State X Y n × d.Collection) : Measure d.Collection :=
  jump d E z + (1 - jump d E z Set.univ) • Measure.dirac z.2

/-- Inactive collections are replaced by the empty one. -/
@[expose] noncomputable def base (z : State X Y n × d.Collection) :
    State X Y n × d.Collection := by
  classical
  exact (z.1, if d.active E z.1 z.2 then z.2 else empty)

variable {d E}

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma base_active {r : State X Y n} {γ : d.Collection} (h : d.active E r γ) :
    base d E (r, γ) = (r, γ) := by
  classical
  unfold base
  rw [ite_eq_left h]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma base_inactive {r : State X Y n} {γ : d.Collection} (h : ¬d.active E r γ) :
    base d E (r, γ) = (r, empty) := by
  classical
  unfold base
  rw [ite_eq_right h]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma jump_apply (z : State X Y n × d.Collection)
    {A : Set d.Collection} (hA : MeasurableSet A) :
    jump d E z A =
      (∑ j : J, (members z.2 : Set J).indicator
        (fun j => ENNReal.ofReal (step d) * A.indicator 1 (Collection.erase z.2 j)) j) +
      ∫⁻ g, ENNReal.ofReal (step d * d.rate E z.1 z.2 g) *
        A.indicator 1 (Collection.insert z.2 g) ∂ref d := by
  unfold jump
  rw [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Finset.sum_indicator_subset _ (Finset.subset_univ _),
    Measure.map_apply (measurable_insert_word _) hA,
    withDensity_apply _ (measurable_insert_word _ hA),
    ← lintegral_indicator (measurable_insert_word _ hA)]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
  · refine lintegral_congr fun g => ?_
    by_cases hg : Collection.insert z.2 g ∈ A <;> simp [hg]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma measurable_jump (S : Setting d E) {A : Set d.Collection} (hA : MeasurableSet A) :
    Measurable (fun z : State X Y n × d.Collection => jump d E z A) := by
  have := S.finite
  have h1 : Measurable (A.indicator (1 : d.Collection → ℝ≥0∞)) :=
    measurable_one.indicator hA
  have h : (fun z : State X Y n × d.Collection => jump d E z A) = fun z =>
      (∑ j : J, {w : State X Y n × d.Collection | j ∈ members w.2}.indicator
        (fun w => ENNReal.ofReal (step d) * A.indicator 1 (Collection.erase w.2 j)) z) +
      ∫⁻ g, ENNReal.ofReal (step d * d.rate E z.1 z.2 g) *
        A.indicator 1 (Collection.insert z.2 g) ∂ref d := by
    funext z
    rw [jump_apply z hA]
    congr 1
  rw [h]
  refine (Finset.measurable_fun_sum _ fun j _ => ?_).add ?_
  · refine Measurable.indicator ?_ (measurable_snd (measurableSet_mem_members j))
    exact (h1.comp ((measurable_collection_erase j).comp measurable_snd)).const_mul _
  · refine Measurable.lintegral_prod_right' (ν := ref d)
      (f := fun p : (State X Y n × d.Collection) × d.Word =>
        ENNReal.ofReal (step d * d.rate E p.1.1 p.1.2 p.2) *
          A.indicator 1 (Collection.insert p.1.2 p.2)) ?_
    refine (((measurable_rate S).const_mul _).ennreal_ofReal).mul (h1.comp ?_)
    exact measurable_insert_comp (measurable_snd.comp measurable_fst) measurable_snd

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma jump_univ (S : Setting d E) (z : State X Y n × d.Collection) :
    jump d E z Set.univ = ENNReal.ofReal
      (step d * ((members z.2).card + ∫ g, d.rate E z.1 z.2 g ∂ref d)) := by
  have := S.finite
  have hi : Integrable (fun g => d.rate E z.1 z.2 g) (ref d) := by
    simpa using integrable_rate_mul S z.1 z.2 (φ := fun _ => 1) measurable_const (M := 1)
      (by simp)
  have h0 : 0 ≤ ∫ g, d.rate E z.1 z.2 g ∂ref d := integral_nonneg fun g => rate_nonneg _ _ _
  rw [jump_apply z MeasurableSet.univ, mul_add,
    ENNReal.ofReal_add (mul_nonneg step_pos.le (Nat.cast_nonneg _))
      (mul_nonneg step_pos.le h0),
    ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
      (Filter.Eventually.of_forall fun g => mul_nonneg step_pos.le (rate_nonneg _ _ _))]
  congr 1
  · rw [Finset.sum_indicator_subset _ (Finset.subset_univ (members z.2))]
    simp [mul_comm]
  · simp

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma jump_le_one (S : Setting d E) (z : State X Y n × d.Collection) :
    jump d E z Set.univ ≤ 1 := by
  have := S.finite
  rw [jump_univ S, ENNReal.ofReal_le_one]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) step_pos.le) step_mul
  · exact_mod_cast Finset.card_le_univ _
  · have h := norm_integral_le_of_norm_le_const (μ := ref d) (C := 1)
      (f := fun g => d.rate E z.1 z.2 g) (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (rate_nonneg _ _ _)]
        exact S.rate_le _ _ _)
    rw [one_mul] at h
    exact (Real.le_norm_self _).trans h

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma measurable_base (S : Setting d E) : Measurable (base d E) := by
  classical
  exact measurable_fst.prodMk
    (Measurable.ite (measurableSet_active S) measurable_snd measurable_const)

/-- The holding kernel, jointly in the field and the collection. -/
@[expose] noncomputable def kernel (S : Setting d E) :
    Kernel (State X Y n × d.Collection) d.Collection where
  toFun z := held d E (base d E z)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h : Measurable (fun z : State X Y n × d.Collection => held d E z A) := by
      simp only [held, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hA]
      exact (measurable_jump S hA).add
        ((measurable_const.sub (measurable_jump S MeasurableSet.univ)).mul
          ((measurable_one.indicator hA).comp measurable_snd))
    exact h.comp (measurable_base S)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma kernel_apply (S : Setting d E) (z : State X Y n × d.Collection) :
    kernel S z = held d E (base d E z) := rfl

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
lemma markov_kernel (S : Setting d E) : IsMarkovKernel (kernel S) := by
  refine ⟨fun z => ⟨?_⟩⟩
  rw [kernel_apply, held, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  exact add_tsub_cancel_of_le (jump_le_one S _)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- One step of the chain at an active state is `1 + ε 𝒢`. -/
lemma integral_kernel (S : Setting d E) {r : State X Y n} {γ : d.Collection}
    (hγ : d.active E r γ) {f : d.Collection → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) :
    ∫ x, f x ∂kernel S (r, γ) = f γ + step d * gen d E r f γ := by
  have := S.finite
  have := markov_kernel S
  have hint : ∀ (ν : Measure d.Collection) [IsFiniteMeasure ν], Integrable f ν :=
    fun ν _ => Integrable.of_bound hf.aestronglyMeasurable M
      (Filter.Eventually.of_forall hM)
  have hfin : IsFiniteMeasure (jump d E (r, γ)) :=
    ⟨(jump_le_one S (r, γ)).trans_lt ENNReal.one_lt_top⟩
  have hI : Integrable (fun g => d.rate E r γ g) (ref d) := by
    simpa using integrable_rate_mul S r γ (φ := fun _ => 1) measurable_const (M := 1)
      (by simp)
  have hIf : Integrable (fun g => d.rate E r γ g * f (Collection.insert γ g)) (ref d) :=
    integrable_rate_mul S r γ (hf.comp (measurable_insert_word γ)) fun g => hM _
  have h0 : 0 ≤ ∫ g, d.rate E r γ g ∂ref d := integral_nonneg fun g => rate_nonneg _ _ _
  have hc : (1 - jump d E (r, γ) Set.univ).toReal =
      1 - step d * ((members γ).card + ∫ g, d.rate E r γ g ∂ref d) := by
    rw [ENNReal.toReal_sub_of_le (jump_le_one S _) ENNReal.one_ne_top, jump_univ S,
      ENNReal.toReal_one, ENNReal.toReal_ofReal
        (mul_nonneg step_pos.le (add_nonneg (Nat.cast_nonneg _) h0))]
  have hsm : IsFiniteMeasure ((1 - jump d E (r, γ) Set.univ) • Measure.dirac γ) :=
    Measure.smul_finite _ (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
  have hjump : ∫ x, f x ∂jump d E (r, γ) =
      (∑ j ∈ members γ, step d * f (Collection.erase γ j)) +
        step d * ∫ g, d.rate E r γ g * f (Collection.insert γ g) ∂ref d := by
    have hsum := hint (jump d E (r, γ))
    unfold jump at hsum ⊢
    rw [integral_add_measure hsum.left_of_add_measure hsum.right_of_add_measure,
      integral_finsetSum_measure fun j _ =>
        (hint (Measure.dirac _)).smul_measure ENNReal.ofReal_ne_top]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_smul_measure, integral_dirac' _ _ hf.stronglyMeasurable,
        ENNReal.toReal_ofReal step_pos.le, smul_eq_mul]
    · rw [integral_map (measurable_insert_word γ).aemeasurable hf.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul
          (((measurable_rate_word S r γ).const_mul _).ennreal_ofReal)
          (Filter.Eventually.of_forall fun g => ENNReal.ofReal_lt_top),
        ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      simp only [smul_eq_mul]
      rw [ENNReal.toReal_ofReal (mul_nonneg step_pos.le (rate_nonneg _ _ _)), mul_assoc]
  rw [kernel_apply, base_active hγ, held,
    integral_add_measure (hint _) (hint _), integral_smul_measure,
    integral_dirac' _ _ hf.stronglyMeasurable, hc, hjump, smul_eq_mul]
  unfold gen
  have h1 : ∫ g, d.rate E r γ g * (f (Collection.insert γ g) - f γ) ∂ref d =
      (∫ g, d.rate E r γ g * f (Collection.insert γ g) ∂ref d) -
        (∫ g, d.rate E r γ g ∂ref d) * f γ := by
    simp_rw [mul_sub]
    rw [integral_sub hIf (hI.mul_const _), integral_mul_const]
  rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

end SigmaModel.HistoryInverseExists
