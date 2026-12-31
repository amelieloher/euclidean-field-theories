module

public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# Backward Markov chains with records, for `TiltRecordedReference` (P2:L5534–5538, L5554–5563)

A chain of levels `X 0, …, X J` run backwards from the top level `J`. The step `i` draws a record
`z : Z i` with law `K i (x_{i+1})` and sets the level `x_i = u i z`. The state keeps all records and
levels, so the steps below `m` form a kernel `below m` on states. The main fact is `below_merge`:
below `m` the kernel reads only the level `m`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.TiltRecordedReference

variable {J : ℕ} {X : Fin (J+1) → Type*} {Z : Fin J → Type*}
  [∀ k, MeasurableSpace (X k)] [∀ i, MeasurableSpace (Z i)]

/-- All records and all levels. -/
abbrev ChainState (X : Fin (J+1) → Type*) (Z : Fin J → Type*) := (∀ i, Z i) × (∀ k, X k)

/-- Write the record of step `i` and the level which it determines. -/
def setStep (u : ∀ i : Fin J, Z i → X i.castSucc) (i : Fin J) (ω : ChainState X Z) (z : Z i) :
    ChainState X Z :=
  (Function.update ω.1 i z, Function.update ω.2 i.castSucc (u i z))

theorem measurable_setStep {u : ∀ i : Fin J, Z i → X i.castSucc} (hu : ∀ i, Measurable (u i))
    (i : Fin J) : Measurable fun p : ChainState X Z × Z i => setStep u i p.1 p.2 := by
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_update' (a := i)).comp (measurable_fst.fst.prodMk measurable_snd)
  · exact (measurable_update' (a := i.castSucc)).comp
      (measurable_fst.snd.prodMk ((hu i).comp measurable_snd))

/-- One backward step. -/
noncomputable def stepKernel (K : ∀ i : Fin J, Kernel (X i.succ) (Z i))
    (u : ∀ i : Fin J, Z i → X i.castSucc) (i : Fin J) :
    Kernel (ChainState X Z) (ChainState X Z) :=
  (Kernel.id ×ₖ (K i).comap (fun ω : ChainState X Z => ω.2 i.succ)
    ((measurable_pi_apply _).comp measurable_snd)).map (fun p => setStep u i p.1 p.2)

/-- The steps `m-1, m-2, …, 0`. -/
noncomputable def below (K : ∀ i : Fin J, Kernel (X i.succ) (Z i))
    (u : ∀ i : Fin J, Z i → X i.castSucc) : ℕ → Kernel (ChainState X Z) (ChainState X Z)
  | 0 => Kernel.id
  | m+1 => if h : m < J then below K u m ∘ₖ stepKernel K u ⟨m,h⟩ else below K u m

/-- Take the records and levels below `m` from `ω'` and the others from `ω`. -/
def merge (m : ℕ) (ω ω' : ChainState X Z) : ChainState X Z :=
  (fun l => if l.val < m then ω'.1 l else ω.1 l, fun k => if k.val < m then ω'.2 k else ω.2 k)

theorem measurable_merge (m : ℕ) (ω : ChainState X Z) : Measurable (merge m ω) := by
  refine Measurable.prodMk (Measurable.of_eval fun l => ?_) (Measurable.of_eval fun k => ?_)
  · split_ifs
    · exact (measurable_pi_apply l).comp measurable_fst
    · exact measurable_const
  · split_ifs
    · exact (measurable_pi_apply k).comp measurable_snd
    · exact measurable_const

variable {K : ∀ i : Fin J, Kernel (X i.succ) (Z i)} [∀ i, IsMarkovKernel (K i)]
  {u : ∀ i : Fin J, Z i → X i.castSucc}

theorem stepKernel_apply (hu : ∀ i, Measurable (u i)) (i : Fin J) (ω : ChainState X Z) :
    stepKernel K u i ω = (K i (ω.2 i.succ)).map (setStep u i ω) := by
  unfold stepKernel
  rw [Kernel.map_apply _ (measurable_setStep hu i), Kernel.prod_apply, Kernel.id_apply,
    Kernel.comap_apply, Measure.dirac_prod,
    Measure.map_map (measurable_setStep hu i) measurable_prodMk_left]
  rfl

theorem isMarkov_stepKernel (hu : ∀ i, Measurable (u i)) (i : Fin J) :
    IsMarkovKernel (stepKernel K u i) := by
  unfold stepKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_setStep hu i)

theorem isMarkov_below (hu : ∀ i, Measurable (u i)) (m : ℕ) : IsMarkovKernel (below K u m) := by
  induction m with
  | zero =>
    rw [below]
    infer_instance
  | succ m ih =>
    rw [below]
    split_ifs with h
    · have := isMarkov_stepKernel (K := K) hu ⟨m,h⟩
      infer_instance
    · exact ih

omit [∀ i, IsMarkovKernel (K i)] in
theorem below_succ {m : ℕ} (h : m < J) :
    below K u (m+1) = below K u m ∘ₖ stepKernel K u ⟨m,h⟩ := by
  rw [below, dite_eq_left h]

theorem lintegral_below_succ (hu : ∀ i, Measurable (u i)) {m : ℕ} (h : m < J)
    (ω : ChainState X Z) {f : ChainState X Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂below K u (m+1) ω =
      ∫⁻ z, ∫⁻ y, f y ∂below K u m (setStep u ⟨m,h⟩ ω z)
        ∂K ⟨m,h⟩ (ω.2 (⟨m,h⟩ : Fin J).succ) := by
  rw [below_succ h, Kernel.lintegral_comp _ _ _ hf, stepKernel_apply hu,
    lintegral_map (hf.lintegral_kernel)]
  exact (measurable_setStep hu _).comp measurable_prodMk_left

/-- **Markov property.** Below `m` the chain reads only the level `m`. -/
theorem below_merge (hu : ∀ i, Measurable (u i)) (m : ℕ) (hm : m ≤ J) (ω ω₀ : ChainState X Z)
    (h : ω.2 ⟨m, by omega⟩ = ω₀.2 ⟨m, by omega⟩) :
    below K u m ω = (below K u m ω₀).map (merge m ω) := by
  induction m generalizing ω ω₀ with
  | zero =>
    have h0 : merge 0 ω ω₀ = ω := by
      refine Prod.ext (funext fun l => ?_) (funext fun k => ?_) <;> simp [merge]
    rw [below, Kernel.id_apply, Kernel.id_apply,
      Measure.map_dirac' (measurable_merge 0 ω), h0]
  | succ m ih =>
    have hm' : m < J := by omega
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hfm := hf.comp (measurable_merge (m+1) ω)
    rw [lintegral_map hf (measurable_merge (m+1) ω), lintegral_below_succ hu hm' ω hf,
      lintegral_below_succ hu hm' ω₀ (f := fun y => f (merge (m+1) ω y)) hfm]
    have hv : ω.2 (⟨m,hm'⟩ : Fin J).succ = ω₀.2 (⟨m,hm'⟩ : Fin J).succ := h
    rw [hv]
    refine lintegral_congr fun z => ?_
    set a := setStep u ⟨m,hm'⟩ ω z with ha
    set a₀ := setStep u ⟨m,hm'⟩ ω₀ z with ha₀
    have hlev : a₀.2 ⟨m, by omega⟩ = a.2 ⟨m, by omega⟩ := by
      have e : (⟨m, by omega⟩ : Fin (J+1)) = (⟨m,hm'⟩ : Fin J).castSucc := rfl
      rw [ha, ha₀, e]
      simp [setStep]
    have h₁ := ih (by omega) a a rfl
    have h₂ := ih (by omega) a₀ a hlev
    have e : ∀ x, merge (m+1) ω (merge m a₀ x) = merge m a x := by
      intro x
      refine Prod.ext (funext fun l => ?_) (funext fun k => ?_)
      · simp only [merge, ha, ha₀, setStep]
        rcases lt_trichotomy l.val m with hl | hl | hl
        · simp [hl, Nat.lt_succ_of_lt hl]
        · obtain rfl : l = ⟨m,hm'⟩ := Fin.ext hl
          simp
        · have hne : l ≠ ⟨m,hm'⟩ := fun e => by simp [e] at hl
          simp [show ¬l.val < m+1 by omega, show ¬l.val < m by omega, hne]
      · simp only [merge, ha, ha₀, setStep]
        rcases lt_trichotomy k.val m with hk | hk | hk
        · simp [hk, Nat.lt_succ_of_lt hk]
        · obtain rfl : k = (⟨m,hm'⟩ : Fin J).castSucc := Fin.ext hk
          simp
        · have hne : k ≠ (⟨m,hm'⟩ : Fin J).castSucc := fun e => by simp [e] at hk
          simp only [show ¬k.val < m+1 by omega, show ¬k.val < m by omega, ↓reduceIte]
          exact (Function.update_of_ne hne _ _).symm
    conv_lhs => rw [h₁, lintegral_map hf (measurable_merge m a)]
    conv_rhs => rw [h₂, lintegral_map (f := fun y => f (merge (m+1) ω y)) hfm
      (measurable_merge m a₀)]
    exact lintegral_congr fun x => congrArg f (e x).symm

/-- A function of the records and levels from `m` on is not changed by the steps below `m`. -/
theorem lintegral_below_upper (hu : ∀ i, Measurable (u i)) {m : ℕ} (hm : m ≤ J)
    (ω : ChainState X Z) {f : ChainState X Z → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ x, f (merge m ω x) = f ω) : ∫⁻ y, f y ∂below K u m ω = f ω := by
  have := isMarkov_below (K := K) hu m
  rw [below_merge hu m hm ω ω rfl, lintegral_map hf (measurable_merge m ω)]
  simp [h]

theorem map_comp_upper (hu : ∀ i, Measurable (u i)) {m : ℕ} (hm : m ≤ J)
    (A : Measure (ChainState X Z)) {β : Type*} [MeasurableSpace β] {f : ChainState X Z → β}
    (hf : Measurable f) (h : ∀ ω x, f (merge m ω x) = f ω) :
    (below K u m ∘ₘ A).map f = A.map f := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hgf : Measurable fun y => g (f y) := hg.comp hf
  rw [lintegral_map hg hf, lintegral_map hg hf,
    Measure.lintegral_bind (below K u m).aemeasurable hgf.aemeasurable]
  exact lintegral_congr fun ω => lintegral_below_upper hu hm ω hgf fun x => by rw [h]

/-- The level `m` is kept by the steps below `m`. -/
theorem ae_below_level (hu : ∀ i, Measurable (u i)) (k : Fin (J+1)) (ω : ChainState X Z)
    [MeasurableSingletonClass (X k)] : ∀ᵐ y ∂below K u k.val ω, y.2 k = ω.2 k := by
  have hk : k.val ≤ J := Nat.le_of_lt_succ k.isLt
  have hs : MeasurableSet {y : ChainState X Z | y.2 k = ω.2 k} :=
    ((measurable_pi_apply k).comp measurable_snd) (measurableSet_singleton _)
  have h : ∀ x, merge k.val ω x ∈ {y : ChainState X Z | y.2 k = ω.2 k} := fun x => by
    simp [merge]
  rw [below_merge hu k.val hk ω ω rfl]
  exact (ae_map_iff (measurable_merge _ ω).aemeasurable hs).mpr (Filter.Eventually.of_forall h)

/-! ## One step after a law of states -/

theorem lintegral_step (hu : ∀ i, Measurable (u i)) (i : Fin J) (A : Measure (ChainState X Z))
    {f : ChainState X Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(stepKernel K u i ∘ₘ A) =
      ∫⁻ ω, ∫⁻ z, f (setStep u i ω z) ∂K i (ω.2 i.succ) ∂A := by
  rw [Measure.lintegral_bind (stepKernel K u i).aemeasurable hf.aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [stepKernel_apply hu, lintegral_map hf]
  exact (measurable_setStep hu i).comp measurable_prodMk_left

/-- The record of step `i` together with anything which the step does not change. -/
theorem map_step_record (hu : ∀ i, Measurable (u i)) (i : Fin J) (A : Measure (ChainState X Z))
    [SFinite A] {β : Type*} [MeasurableSpace β] {f : ChainState X Z → β} (hf : Measurable f)
    (g : β → X i.succ) (hg : Measurable g) (hfs : ∀ ω z, f (setStep u i ω z) = f ω)
    (hgf : ∀ ω, g (f ω) = ω.2 i.succ) :
    (stepKernel K u i ∘ₘ A).map (fun y => (f y, y.1 i)) = (A.map f) ⊗ₘ (K i).comap g hg := by
  have hm : Measurable fun y : ChainState X Z => (f y, y.1 i) :=
    hf.prodMk ((measurable_pi_apply i).comp measurable_fst)
  refine Measure.ext_of_lintegral _ fun s hs => ?_
  have hsm : Measurable fun y : ChainState X Z => s (f y, y.1 i) := hs.comp hm
  rw [lintegral_map hs hm, lintegral_step hu i A hsm, Measure.lintegral_compProd hs,
    lintegral_map _ hf]
  · refine lintegral_congr fun ω => ?_
    rw [Kernel.comap_apply, hgf]
    refine lintegral_congr fun z => ?_
    rw [hfs]
    simp [setStep]
  · exact hs.lintegral_kernel_prod_right'

/-- The record of step `i` and the level below it, from the law of the level above. -/
theorem map_step_level (hu : ∀ i, Measurable (u i)) (i : Fin J) (A : Measure (ChainState X Z)) :
    (stepKernel K u i ∘ₘ A).map (fun y => (y.2 i.castSucc, y.1 i)) =
      (K i ∘ₘ A.map (fun ω => ω.2 i.succ)).map (fun z => (u i z, z)) := by
  have hm : Measurable fun y : ChainState X Z => (y.2 i.castSucc, y.1 i) :=
    ((measurable_pi_apply _).comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp measurable_fst)
  have hl : Measurable fun ω : ChainState X Z => ω.2 i.succ :=
    (measurable_pi_apply _).comp measurable_snd
  have hz : Measurable fun z => (u i z, z) := (hu i).prodMk measurable_id
  refine Measure.ext_of_lintegral _ fun s hs => ?_
  have hsm : Measurable fun y : ChainState X Z => s (y.2 i.castSucc, y.1 i) := hs.comp hm
  have hsz : Measurable fun z => s (u i z, z) := hs.comp hz
  rw [lintegral_map hs hm, lintegral_step hu i A hsm, lintegral_map hs hz,
    Measure.lintegral_bind (K i).aemeasurable hsz.aemeasurable,
    lintegral_map hsz.lintegral_kernel hl]
  exact lintegral_congr fun ω => lintegral_congr fun z => by simp [setStep]

/-! ## The chain from the top level -/

variable [∀ k, Nonempty (X k)] [∀ i, Nonempty (Z i)]

/-- The state with level `k` equal to `v` and everything else arbitrary. -/
noncomputable def atLevel (k : Fin (J+1)) (v : X k) : ChainState X Z :=
  (fun _ => Classical.arbitrary _, Function.update (fun _ => Classical.arbitrary _) k v)

theorem measurable_atLevel (k : Fin (J+1)) :
    Measurable (atLevel (X := X) (Z := Z) k) :=
  measurable_const.prodMk (measurable_update _)

omit [∀ k, MeasurableSpace (X k)] [∀ i, MeasurableSpace (Z i)] in
@[simp] theorem atLevel_self (k : Fin (J+1)) (v : X k) : (atLevel (Z := Z) k v).2 k = v := by
  simp [atLevel]

/-- The law of the chain whose top level has law `μ (Fin.last J)`. -/
noncomputable def chainLaw (K : ∀ i : Fin J, Kernel (X i.succ) (Z i))
    (u : ∀ i : Fin J, Z i → X i.castSucc) (μ : ∀ k, Measure (X k)) : Measure (ChainState X Z) :=
  below K u J ∘ₘ (μ (Fin.last J)).map (atLevel (Fin.last J))

theorem isProbability_chainLaw (hu : ∀ i, Measurable (u i)) (μ : ∀ k, Measure (X k))
    [IsProbabilityMeasure (μ (Fin.last J))] : IsProbabilityMeasure (chainLaw K u μ) := by
  have := isMarkov_below (K := K) hu J
  have : IsProbabilityMeasure ((μ (Fin.last J)).map (atLevel (Z := Z) (Fin.last J))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_atLevel _).aemeasurable).mpr inferInstance
  unfold chainLaw
  infer_instance

/-- The chain may be cut at any level `m`, where the level has its marginal law `μ`. -/
theorem exists_cut (hu : ∀ i, Measurable (u i)) (μ : ∀ k, Measure (X k))
    [IsProbabilityMeasure (μ (Fin.last J))]
    (hμ : ∀ i : Fin J, (K i ∘ₘ μ i.succ).map (u i) = μ i.castSucc) (k : Fin (J+1)) :
    ∃ A : Measure (ChainState X Z), IsProbabilityMeasure A ∧
      chainLaw K u μ = below K u k.val ∘ₘ A ∧ A.map (fun ω => ω.2 k) = μ k := by
  suffices H : ∀ m (hm : m ≤ J), ∃ A : Measure (ChainState X Z), IsProbabilityMeasure A ∧
      chainLaw K u μ = below K u m ∘ₘ A ∧
      A.map (fun ω => ω.2 ⟨m, by omega⟩) = μ ⟨m, by omega⟩ from
    H k.val (Nat.le_of_lt_succ k.isLt)
  intro m hm
  induction hm using Nat.decreasingInduction with
  | self =>
    refine ⟨(μ (Fin.last J)).map (atLevel (Fin.last J)),
      (Measure.isProbabilityMeasure_map_iff (measurable_atLevel _).aemeasurable).mpr
        inferInstance, rfl, ?_⟩
    change ((μ (Fin.last J)).map (atLevel (Fin.last J))).map
      (fun ω : ChainState X Z => ω.2 (Fin.last J)) = μ (Fin.last J)
    have hl : Measurable fun ω : ChainState X Z => ω.2 (Fin.last J) :=
      (measurable_pi_apply _).comp measurable_snd
    rw [Measure.map_map hl (measurable_atLevel _)]
    have e : (fun ω : ChainState X Z => ω.2 (Fin.last J)) ∘ atLevel (Fin.last J) = id :=
      funext fun v => atLevel_self _ v
    rw [e, Measure.map_id]
  | of_succ m hm ih =>
    obtain ⟨A, hA, hc, hl⟩ := ih
    have := isMarkov_stepKernel (K := K) hu ⟨m,hm⟩
    refine ⟨stepKernel K u ⟨m,hm⟩ ∘ₘ A, inferInstance, ?_, ?_⟩
    · rw [hc, below_succ hm, Measure.comp_assoc]
    · have h := congrArg (Measure.map Prod.fst) (map_step_level (K := K) hu ⟨m,hm⟩ A)
      have h1 : Measurable fun y : ChainState X Z => (y.2 (⟨m,hm⟩ : Fin J).castSucc, y.1 ⟨m,hm⟩) :=
        ((measurable_pi_apply _).comp measurable_snd).prodMk
          ((measurable_pi_apply _).comp measurable_fst)
      have h2 : Measurable fun z => (u ⟨m,hm⟩ z, z) := (hu _).prodMk measurable_id
      rw [Measure.map_map measurable_fst h1, Measure.map_map measurable_fst h2] at h
      have hl' : A.map (fun ω => ω.2 (⟨m,hm⟩ : Fin J).succ) = μ (⟨m,hm⟩ : Fin J).succ := hl
      rw [hl'] at h
      exact h.trans (hμ ⟨m,hm⟩)

/-! ## The finer side of a step -/

variable {Q : Type*} [MeasurableSpace Q] (init : Kernel (X 0) Q) [IsMarkovKernel init]

/-- The chain below level `k`, started at `v`, followed by the draw `init` at level `0`. -/
noncomputable def tailKernel (K : ∀ i : Fin J, Kernel (X i.succ) (Z i))
    (u : ∀ i : Fin J, Z i → X i.castSucc) (init : Kernel (X 0) Q) (k : Fin (J+1)) :
    Kernel (X k) (ChainState X Z × Q) :=
  (below K u k.val).comap (atLevel k) (measurable_atLevel k) ⊗ₖ
    init.comap (fun p : X k × ChainState X Z => p.2.2 0)
      ((measurable_pi_apply _).comp measurable_snd.snd)

theorem isMarkov_tailKernel (hu : ∀ i, Measurable (u i)) (k : Fin (J+1)) :
    IsMarkovKernel (tailKernel K u init k) := by
  have := isMarkov_below (K := K) hu k.val
  unfold tailKernel
  infer_instance

theorem lintegral_tailKernel (hu : ∀ i, Measurable (u i)) (k : Fin (J+1)) (v : X k)
    {f : ChainState X Z × Q → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂tailKernel K u init k v =
      ∫⁻ x, ∫⁻ q, f (x,q) ∂init (x.2 0) ∂below K u k.val (atLevel k v) := by
  have := isMarkov_below (K := K) hu k.val
  unfold tailKernel
  rw [Kernel.lintegral_compProd _ _ _ hf]
  rfl

omit [∀ k, Nonempty (X k)] [∀ i, Nonempty (Z i)] in
theorem measurable_tail_integrand {f : ChainState X Z × Q → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun x : ChainState X Z => ∫⁻ q, f (x,q) ∂init (x.2 0) := by
  have h : Measurable fun x : ChainState X Z => x.2 0 :=
    (measurable_pi_apply _).comp measurable_snd
  have h' := hf.lintegral_kernel_prod_right' (κ := init.comap (fun x : ChainState X Z => x.2 0) h)
  exact h'

omit [∀ k, MeasurableSpace (X k)] [∀ i, MeasurableSpace (Z i)] [∀ k, Nonempty (X k)]
  [∀ i, Nonempty (Z i)] in
/-- Level `0` of a merged state, when both states agree at the level of the cut. -/
theorem merge_zero (k : Fin (J+1)) {ω x : ChainState X Z} (h : x.2 k = ω.2 k) :
    (merge k.val ω x).2 0 = x.2 0 := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
  · simpa [merge] using h.symm
  · simp [merge]

end SigmaModel.TiltRecordedReference
