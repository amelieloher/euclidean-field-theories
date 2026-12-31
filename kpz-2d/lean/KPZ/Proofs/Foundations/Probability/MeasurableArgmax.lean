module

public import KPZ.Statements.Foundations.GeneralProbability
import KPZ.Proofs.Foundations.Probability.ArgmaxStages

/-!
# Measurable choice of maximisers

`MeasurableArgmax.Stmt`. (i) Adapted from `measurable_lexMinimizer` in
`IsotropicVariance/Infra/Selection/Lexicographic.lean` of
https://github.com/nitromannitol/FPP-variance, simplified: instead of the
lexicographic order on `Fin k → ℝ` the successive minimisation is run directly in `E` with the
objectives `-F`, then the coordinates for a basis of `E`; the selected point has coordinates
equal to the (measurable) stage values, so it is measurable. (ii) The maximisers
form a measurable set for each index, and `{X = i}` says that `i` is a maximiser and no maximiser
has a smaller position `e j`.
-/

open Set MeasureTheory

namespace KPZ.Foundations

open ArgmaxAux ArgmaxAux.CompactFamily

private theorem exists_measurable_max {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : Set E)
    (hK : IsCompact K) (hne : K.Nonempty) (F : Ω → E → ℝ)
    (hm : ∀ x ∈ K, Measurable fun ω => F ω x) (hc : ∀ ω, ContinuousOn (F ω) K) :
    ∃ X : Ω → E, Measurable X ∧ ∀ ω, X ω ∈ K ∧ ∀ x ∈ K, F ω x ≤ F ω (X ω) := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Nonempty K := hne.to_subtype
  let k := Module.finrank ℝ E
  let b : Module.Basis (Fin k) ℝ E := Module.finBasis ℝ E
  let f : ℕ → Ω → K → ℝ := fun n ω x =>
    match n with
    | 0 => - F ω x
    | n + 1 => if hi : n < k then b.coord ⟨n, hi⟩ x.1 else 0
  have hfc : ∀ n ω, Continuous (f n ω) := by
    intro n ω
    cases n with
    | zero => exact (continuousOn_iff_continuous_domRestrict.1 (hc ω)).neg
    | succ n =>
      change Continuous (fun x : K => if hi : n < k then b.coord ⟨n, hi⟩ x.1 else 0)
      split_ifs with hi
      · exact ((b.coord ⟨n, hi⟩).continuous_of_finiteDimensional).comp continuous_subtype_val
      · exact continuous_const
  have hfm : ∀ n (x : K), Measurable fun ω => f n ω x := by
    intro n x
    cases n with
    | zero => exact (hm x.1 x.2).neg
    | succ n =>
      change Measurable (fun _ : Ω => if hi : n < k then b.coord ⟨n, hi⟩ x.1 else 0)
      exact measurable_const
  let x : Ω → K := fun ω => (stage f hfc (k + 1) ω).minPoint (fun _ => 0) continuous_const
  have hx : ∀ ω, ∀ j < k + 1, f j ω (x ω) = stageValue f hfc j ω := fun ω =>
    (mem_stage_iff f hfc (k + 1) ω (x ω)).1
      ((stage f hfc (k + 1) ω).minPoint_mem _ continuous_const)
  refine ⟨fun ω => (x ω).1, ?_, fun ω => ⟨(x ω).2, fun y hy => ?_⟩⟩
  · have hcoord : ∀ ω, (x ω).1 = ∑ i : Fin k, stageValue f hfc (i.1 + 1) ω • b i := by
      intro ω
      conv_lhs => rw [← b.sum_repr (x ω).1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hx ω (i.1 + 1) (by omega)
      simp only [f, i.2, ↓reduceDIte] at this
      rw [← this]
      simp
    have : (fun ω => (x ω).1) = fun ω => ∑ i : Fin k, stageValue f hfc (i.1 + 1) ω • b i :=
      funext hcoord
    rw [this]
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_stageValue f hfc hfm _).smul_const _
  · have h0 := hx ω 0 (by omega)
    have h1 := (whole K).minValue_le (f 0 ω) (hfc 0 ω) (mem_univ ⟨y, hy⟩)
    change stageValue f hfc 0 ω ≤ f 0 ω ⟨y, hy⟩ at h1
    rw [← h0] at h1
    change -F ω (x ω).1 ≤ -F ω y at h1
    linarith

private theorem exists_first_max {Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (e : ι ↪ ℕ) (F : Ω → ι → ℝ)
    (hm : ∀ i, Measurable fun ω => F ω i) (hmax : ∀ ω, ∃ i, ∀ j, F ω j ≤ F ω i) :
    ∃ X : Ω → ι, Measurable X ∧
      (∀ ω j, F ω j ≤ F ω (X ω)) ∧ ∀ ω j, F ω j = F ω (X ω) → e (X ω) ≤ e j := by
  classical
  have : Countable ι := e.injective.countable
  let M : Ω → Set ι := fun ω => {i | ∀ j, F ω j ≤ F ω i}
  have hMne : ∀ ω, (M ω).Nonempty := hmax
  let X : Ω → ι := fun ω => Function.argminOn e (M ω) (hMne ω)
  have hXM : ∀ ω, X ω ∈ M ω := fun ω => Function.argminOn_mem e (M ω) (hMne ω)
  have hXmin : ∀ ω, ∀ j ∈ M ω, e (X ω) ≤ e j := fun ω j hj =>
    not_lt.1 (Function.not_lt_argminOn e (M ω) hj)
  have hXi : ∀ ω i, X ω = i ↔ i ∈ M ω ∧ ∀ j ∈ M ω, e i ≤ e j := by
    intro ω i
    constructor
    · rintro rfl
      exact ⟨hXM ω, hXmin ω⟩
    · rintro ⟨hi, hmin⟩
      exact e.injective (le_antisymm (hXmin ω i hi) (hmin _ (hXM ω)))
  refine ⟨X, ?_, fun ω j => hXM ω j, fun ω j hj => hXmin ω j fun l => ?_⟩
  · refine measurable_to_countable' fun i => ?_
    have : X ⁻¹' {i} = (⋂ l, {ω | F ω l ≤ F ω i}) ∩ ⋂ j ∈ {j | e j < e i}, (⋂ l, {ω | F ω l ≤ F ω j})ᶜ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, hXi, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff, M]
      constructor
      · rintro ⟨hi, hmin⟩
        refine ⟨hi, fun j hj hall => ?_⟩
        exact absurd (hmin j hall) (not_le.2 hj)
      · rintro ⟨hi, h⟩
        refine ⟨hi, fun j hj => not_lt.1 fun hlt => h j hlt hj⟩
    rw [this]
    refine (MeasurableSet.iInter fun l => measurableSet_le (hm l) (hm i)).inter ?_
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    exact (MeasurableSet.iInter fun l => measurableSet_le (hm l) (hm j)).compl
  · calc F ω l ≤ F ω (X ω) := hXM ω l
      _ = F ω j := hj.symm
      _ ≤ F ω j := le_rfl

public theorem measurableArgmax : MeasurableArgmax.Stmt :=
  ⟨fun _ _ _ _ _ _ _ _ K hK hne F hm hc => exists_measurable_max K hK hne F hm hc,
    fun _ _ _ _ _ e F hm hmax => exists_first_max e F hm hmax⟩

end KPZ.Foundations
