module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! # Finite cell coordinates with dense union of spans

For the approximation in the proof of Lemma 8.10, finite membership partitions
of a countable measure-dense family give the same increasing approximation as
the dyadic cells. The coordinates are normalized indicators of the cells with
positive finite measure.
-/

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace BigOperators

namespace KPZ

noncomputable section

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

private def label {n : ℕ} (S : Fin n → Set X) (x : X) (i : Fin n) : Bool := by
  classical
  exact if x ∈ S i then true else false

private theorem label_measurable {n : ℕ} {S : Fin n → Set X} (hS : ∀ i, MeasurableSet (S i)) :
    Measurable (label S) := by
  classical
  exact Measurable.of_eval fun i => Measurable.ite (hS i) measurable_const measurable_const

private def cell {n : ℕ} (S : Fin n → Set X) (a : Fin n → Bool) : Set X :=
  label S ⁻¹' {a}

private theorem cell_measurable {n : ℕ} {S : Fin n → Set X} (hS : ∀ i, MeasurableSet (S i))
    (a : Fin n → Bool) : MeasurableSet (cell S a) :=
  label_measurable hS (measurableSet_singleton a)

private abbrev CellIndex (μ : Measure X) {n : ℕ} (S : Fin n → Set X) :=
  {a : Fin n → Bool // μ (cell S a) ≠ 0 ∧ μ (cell S a) ≠ ∞}

private def cellIndexEquiv (μ : Measure X) {n : ℕ} (S : Fin n → Set X) :
    Fin (Nat.card (CellIndex μ S)) ≃ CellIndex μ S := (Finite.equivFin _).symm

private def cellIndicator {n : ℕ} {S : Fin n → Set X} (hS : ∀ i, MeasurableSet (S i))
    (a : CellIndex μ S) : Lp ℝ 2 μ :=
  indicatorConstLp 2 (cell_measurable hS a.1) a.2.2 1

private def cellVector {n : ℕ} {S : Fin n → Set X} (hS : ∀ i, MeasurableSet (S i))
    (a : CellIndex μ S) : Lp ℝ 2 μ :=
  ‖cellIndicator hS a‖⁻¹ • cellIndicator hS a

private theorem cellIndicator_norm_pos {n : ℕ} {S : Fin n → Set X}
    (hS : ∀ i, MeasurableSet (S i)) (a : CellIndex μ S) : 0 < ‖cellIndicator hS a‖ := by
  unfold cellIndicator
  rw [norm_indicatorConstLp' (by norm_num) a.2.1, norm_one, one_mul]
  exact Real.rpow_pos_of_pos (ENNReal.toReal_pos a.2.1 a.2.2) _

private theorem cellVector_orthonormal {n : ℕ} {S : Fin n → Set X}
    (hS : ∀ i, MeasurableSet (S i)) : Orthonormal ℝ (cellVector (μ := μ) hS) := by
  constructor
  · intro a
    rw [cellVector, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (cellIndicator_norm_pos hS a).ne'
  · intro a b hab
    have hdis : Disjoint (cell S a.1) (cell S b.1) := by
      refine Set.disjoint_left.mpr fun x ha hb => hab (Subtype.ext ?_)
      exact (show label S x = a.1 from ha).symm.trans (show label S x = b.1 from hb)
    simp only [cellVector, real_inner_smul_left, real_inner_smul_right, cellIndicator,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, hdis.inter_eq, measureReal_empty,
      mul_zero]

private theorem cellVector_nonnegative {n : ℕ} {S : Fin n → Set X}
    (hS : ∀ i, MeasurableSet (S i)) (a : CellIndex μ S) :
    0 ≤ᵐ[μ] cellVector hS a := by
  have hi : ⇑(cellIndicator hS a) =ᵐ[μ] (cell S a.1).indicator (1 : X → ℝ) :=
    indicatorConstLp_coeFn
  filter_upwards [Lp.coeFn_smul ‖cellIndicator hS a‖⁻¹ (cellIndicator hS a), hi] with x hx hx'
  change 0 ≤ cellVector hS a x
  rw [cellVector, show (‖cellIndicator hS a‖⁻¹ • cellIndicator hS a) x =
    ‖cellIndicator hS a‖⁻¹ * cellIndicator hS a x from hx, hx']
  exact mul_nonneg (by positivity) ((indicator_nonneg (s := cell S a.1) (fun _ _ => zero_le_one)) x)

private theorem indicator_eq_cell_sum {n : ℕ} {S : Fin n → Set X}
    (hS : ∀ i, MeasurableSet (S i)) {A : Set X} (hA : MeasurableSet A) (hAf : μ A ≠ ∞)
    (hlabel : ∀ x y, label S x = label S y → (x ∈ A ↔ y ∈ A)) (c : ℝ) :
    ∃ d : Fin (Nat.card (CellIndex μ S)) → ℝ,
      indicatorConstLp 2 hA hAf c = ∑ i, d i • cellVector hS (cellIndexEquiv μ S i) := by
  classical
  let e := cellIndexEquiv μ S
  let d (i : Fin (Nat.card (CellIndex μ S))) :=
    if cell S (e i).1 ⊆ A then c * ‖cellIndicator hS (e i)‖ else 0
  refine ⟨d, ?_⟩
  have hterm (i : Fin (Nat.card (CellIndex μ S))) :
      ⇑(d i • cellVector hS (e i)) =ᵐ[μ]
        fun x => if cell S (e i).1 ⊆ A then (cell S (e i).1).indicator (fun _ => c) x else 0 := by
    by_cases hsub : cell S (e i).1 ⊆ A
    · have hnorm := (cellIndicator_norm_pos hS (e i)).ne'
      have hi : ⇑(cellIndicator hS (e i)) =ᵐ[μ] (cell S (e i).1).indicator (1 : X → ℝ) :=
        indicatorConstLp_coeFn
      have hd : d i • cellVector hS (e i) = c • cellIndicator hS (e i) := by
        simp only [d, hsub, ite_true, cellVector, smul_smul, mul_assoc, mul_inv_cancel₀ hnorm, mul_one]
      rw [hd]
      filter_upwards [Lp.coeFn_smul c (cellIndicator hS (e i)), hi] with x hx hxi
      rw [show (c • cellIndicator hS (e i)) x = c * cellIndicator hS (e i) x from hx, hxi]
      simp only [hsub, ite_true, Set.indicator, Pi.one_apply]
      split <;> simp
    · have hd : d i • cellVector hS (e i) = 0 := by simp only [d, hsub, ite_false, zero_smul]
      simpa only [hd, hsub, ite_false, ← Pi.zero_def] using (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ))
  have hnull (b : Fin n → Bool) : ∀ᵐ x ∂μ, μ (cell S b) = 0 → x ∉ cell S b := by
    by_cases hb : μ (cell S b) = 0
    · exact (measure_eq_zero_iff_ae_notMem.mp hb).mono fun _ hx _ => hx
    · exact ae_of_all _ fun _ h => (hb h).elim
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hAf) (c := c),
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => d i • cellVector hS (e i)),
    ae_all_iff.2 hterm, ae_all_iff.2 hnull] with x hx hsum hterms hzero
  rw [hx, hsum]
  simp_rw [hterms]
  by_cases hxA : x ∈ A
  · have hsub : cell S (label S x) ⊆ A :=
      fun y hy => (hlabel y x hy).mpr hxA
    have hxcell : x ∈ cell S (label S x) := rfl
    let a : CellIndex μ S := ⟨label S x, fun h => hzero _ h hxcell,
      (measure_mono hsub |>.trans_lt hAf.lt_top).ne⟩
    let i := e.symm a
    have hi : (e i).1 = label S x := congrArg Subtype.val (e.apply_symm_apply a)
    rw [Finset.sum_eq_single i]
    · simp only [hi, hsub, ite_true, Set.indicator_of_mem hxA, Set.indicator_of_mem hxcell]
    · intro j _ hj
      have hxj : x ∉ cell S (e j).1 := fun h =>
        hj (e.injective (Subtype.ext ((show label S x = (e j).1 from h).symm.trans hi.symm)))
      rw [Set.indicator_of_notMem hxj]
      split <;> rfl
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [Set.indicator_of_notMem hxA]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    split
    · rename_i hsub
      exact Set.indicator_of_notMem (fun hx => hxA (hsub hx)) _
    · rfl

/-- Finite orthonormal nonnegative families with increasing spans and dense combined span. -/
public theorem exists_increasing_cell_coordinates (μ : Measure X) [IsSeparable μ] :
    ∃ (N : ℕ → ℕ) (e : ∀ n, Fin (N n) → Lp ℝ 2 μ),
      (∀ n, Orthonormal ℝ (e n)) ∧ (∀ n i, 0 ≤ᵐ[μ] e n i) ∧
      (∀ m n, m ≤ n → ∀ i, ∃ d : Fin (N n) → ℝ, e m i = ∑ j, d j • e n j) ∧
      Dense (Submodule.span ℝ (⋃ n, range (e n)) : Set (Lp ℝ 2 μ)) := by
  classical
  obtain ⟨𝒜, hcount, h𝒜⟩ := exists_countable_measureDense μ
  let 𝒜₀ := {A | A ∈ 𝒜 ∧ μ A ≠ ∞}
  have h𝒜₀ : μ.MeasureDense 𝒜₀ := h𝒜.fin_meas
  have hc : 𝒜₀.Countable := hcount.mono fun _ h => h.1
  let : Countable 𝒜₀ := hc.to_subtype
  let : Nonempty 𝒜₀ := h𝒜.nonempty'.to_subtype
  obtain ⟨s, hs⟩ := exists_surjective_nat 𝒜₀
  let S (n : ℕ) (i : Fin n) := (s i).1
  have hS (n : ℕ) (i : Fin n) : MeasurableSet (S n i) := h𝒜₀.measurable _ (s i).2
  let N (n : ℕ) := Nat.card (CellIndex μ (S n))
  let e (n : ℕ) (i : Fin (N n)) := cellVector (hS n) (cellIndexEquiv μ (S n) i)
  have he (n : ℕ) : Orthonormal ℝ (e n) :=
    (cellVector_orthonormal (μ := μ) (hS n)).comp _ (cellIndexEquiv μ (S n)).injective
  refine ⟨N, e, he, fun n i => cellVector_nonnegative _ _, ?_, ?_⟩
  · intro m n hmn i
    let a := cellIndexEquiv μ (S m) i
    have hlabel : ∀ x y, label (S n) x = label (S n) y →
        (x ∈ cell (S m) a.1 ↔ y ∈ cell (S m) a.1) := by
      intro x y hxy
      have hmxy : label (S m) x = label (S m) y := by
        funext j
        exact congrFun hxy (Fin.castLE hmn j)
      change label (S m) x = a.1 ↔ label (S m) y = a.1
      rw [hmxy]
    obtain ⟨d, hd⟩ := indicator_eq_cell_sum (hS n) (cell_measurable (hS m) a.1)
      a.2.2 hlabel 1
    refine ⟨fun j => ‖cellIndicator (hS m) a‖⁻¹ * d j, ?_⟩
    change ‖cellIndicator (hS m) a‖⁻¹ • cellIndicator (hS m) a =
      ∑ j, (‖cellIndicator (hS m) a‖⁻¹ * d j) • e n j
    rw [show cellIndicator (hS m) a = ∑ j, d j • e n j from hd, Finset.smul_sum]
    simp only [smul_smul]
  · let V := Submodule.span ℝ (⋃ n, range (e n))
    let W := V.topologicalClosure
    have hclosed : IsClosed (W : Set (Lp ℝ 2 μ)) := Submodule.isClosed_topologicalClosure V
    have hcA (A : Set X) (h : A ∈ 𝒜₀) (c : ℝ) :
        indicatorConstLp 2 (h𝒜₀.measurable A h) h.2 c ∈ V := by
      obtain ⟨k, hk⟩ := hs ⟨A, h⟩
      have hset : S (k + 1) (Fin.last k) = A := congrArg Subtype.val hk
      have hlab (x y : X) (heq : label (S (k + 1)) x = label (S (k + 1)) y) :
          x ∈ A ↔ y ∈ A := by
        have hxy := congrFun heq (Fin.last k)
        change (if x ∈ S (k+1) (Fin.last k) then true else false) =
          (if y ∈ S (k+1) (Fin.last k) then true else false) at hxy
        rw [hset] at hxy
        by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp_all only [ite_true, ite_false,
          Bool.true_eq_false, Bool.false_eq_true]
      obtain ⟨d, hd⟩ := indicator_eq_cell_sum (hS (k+1)) (h𝒜₀.measurable A h) h.2 hlab c
      rw [hd]
      exact V.sum_mem fun i _ => V.smul_mem _ (Submodule.subset_span (mem_iUnion_of_mem (k+1) (mem_range_self i)))
    let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
    have hAll (A : Set X) (hA : MeasurableSet A) (hf : μ A ≠ ∞) (c : ℝ) :
        indicatorConstLp 2 hA hf c ∈ W := by
      apply closure_minimal _ hclosed
        (h𝒜₀.indicatorConstLp_subset_closure 2 c ⟨A, hA, hf, rfl⟩)
      rintro _ ⟨B, hB, hBfin, rfl⟩
      exact V.le_topologicalClosure (hcA B hB c)
    have hSimple (f : Lp.simpleFunc ℝ 2 μ) : (f : Lp ℝ 2 μ) ∈ W := by
      induction f using Lp.simpleFunc.induction (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞) with
      | indicatorConst c hA hf => exact hAll _ hA hf.ne c
      | add hf hg _ ihf ihg => exact W.add_mem ihf ihg
    apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    apply top_unique
    intro f _
    have hsub : (Lp.simpleFunc ℝ 2 μ : Set (Lp ℝ 2 μ)) ⊆ W :=
      fun g hg => hSimple ⟨g, hg⟩
    exact closure_minimal hsub hclosed (Lp.simpleFunc.dense (by simp) f)

end

end KPZ
