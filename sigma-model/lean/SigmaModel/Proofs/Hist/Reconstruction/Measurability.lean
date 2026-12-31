module

public import SigmaModel.Proofs.Hist.Reconstruction.Erasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurability of schedules and forward densities (used for P2:L1781)

Functions on a dependent sum of measurable spaces, the marginal of a product of
probability measures on an injective set of coordinates, the schedule as a set of
priorities, and the state and density along attempts with measurable marks.
-/

@[expose] public section

open MeasureTheory

namespace SigmaModel.HistoryRestrictedRun

open Compact Hist HistorySupportedReconstruction MoveEndCounts

/-! ### Dependent sums -/

section Sigma

variable {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]

theorem measurable_sigmaMk' (i : ι) : Measurable (Sigma.mk i : β i → Sigma β) :=
  fun _ ht => (MeasurableSpace.measurableSet_iInf.1 ht) i

theorem measurableSet_sigma_of {t : Set (Sigma β)}
    (h : ∀ i, MeasurableSet (Sigma.mk i ⁻¹' t)) : MeasurableSet t :=
  MeasurableSpace.measurableSet_iInf.2 h

theorem measurable_of_sigma {γ : Type*} [MeasurableSpace γ] {f : Sigma β → γ}
    (h : ∀ i, Measurable fun x => f ⟨i, x⟩) : Measurable f :=
  fun _ ht => measurableSet_sigma_of fun i => h i ht

theorem measurableEmbedding_sigmaMk (i : ι) :
    MeasurableEmbedding (Sigma.mk i : β i → Sigma β) := by
  refine ⟨sigma_mk_injective, measurable_sigmaMk' i, fun s hs => ?_⟩
  refine measurableSet_sigma_of fun k => ?_
  by_cases hk : k = i
  · subst hk
    rwa [Set.preimage_image_eq _ sigma_mk_injective]
  · have : (Sigma.mk k : β k → Sigma β) ⁻¹' (Sigma.mk i '' s) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨y, -, hy⟩ := hx
      exact hk (Sigma.mk.inj_iff.1 hy).1.symm
    rw [this]
    exact MeasurableSet.empty

theorem measurable_prod_sigma [Countable ι] {α γ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] {f : α × Sigma β → γ}
    (h : ∀ i, Measurable fun x : α × β i => f (x.1, ⟨i, x.2⟩)) : Measurable f := by
  intro t ht
  have hcover : f ⁻¹' t = ⋃ i, Prod.map id (Sigma.mk i) ''
      ((fun x : α × β i => f (x.1, ⟨i, x.2⟩)) ⁻¹' t) := by
    ext ⟨a, i, b⟩
    rw [Set.mem_iUnion]
    constructor
    · exact fun hx => ⟨i, (a, b), hx, rfl⟩
    · rintro ⟨k, x, hx, he⟩
      rw [← he]
      exact hx
  rw [hcover]
  exact MeasurableSet.iUnion fun i =>
    (MeasurableEmbedding.id.prodMap (measurableEmbedding_sigmaMk i)).measurableSet_image.2
      (h i ht)

end Sigma

/-! ### Marginals -/

theorem map_pi_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (e : κ → ι) (he : Function.Injective e) :
    (Measure.pi μ).map (fun x k => x (e k)) = Measure.pi fun k => μ (e k) := by
  classical
  let p : ι → Prop := fun i => i ∈ Set.range e
  have h1 := measurePreserving_piEquivPiSubtypeProd μ p
  have h2 : MeasurePreserving Prod.fst
      ((Measure.pi fun i : Subtype p => μ i).prod (Measure.pi fun i : {i // ¬ p i} => μ i))
      (Measure.pi fun i : Subtype p => μ i) :=
    measurePreserving_fst
  have h3 := (measurePreserving_piCongrLeft (fun i : Subtype p => μ i)
    (Equiv.ofInjective e he)).symm
  rw [Subsingleton.elim (Subtype.fintype p) (Set.fintypeRange e)] at h1
  exact (h3.comp (h2.comp h1)).map_eq

/-! ### Schedules -/

theorem measurableSet_sched {J : Type*} [LinearOrder J] (nb : J → Finset J) (A : Finset J)
    (l : List (J × Bool)) : MeasurableSet {p : J → ℝ | Sched nb p A l} := by
  induction l generalizing A with
  | nil => exact MeasurableSet.const (A = ∅)
  | cons a l ih =>
    have hkey : ∀ k, MeasurableSet {p : J → ℝ | key p a.1 ≤ key p k} := by
      intro k
      simp only [key_le_iff]
      have h : ∀ j : J, Measurable fun p : J → ℝ => p j := fun j => measurable_pi_apply j
      exact (measurableSet_lt (h a.1) (h k)).union
        ((measurableSet_eq_fun (h a.1) (h k)).inter (MeasurableSet.const (a.1 ≤ k)))
    have heq : {p : J → ℝ | Sched nb p A (a :: l)} =
        {_p | a.1 ∈ A} ∩ ((⋂ k ∈ A, {p | key p a.1 ≤ key p k}) ∩
          {p | Sched nb p (HistorySupportedReconstruction.step nb A a) l}) := by
      ext p
      simp [Sched]
    rw [heq]
    exact (MeasurableSet.const _).inter
      ((A.measurableSet_biInter fun k _ => hkey k).inter (ih _))

/-! ### Attempts with measurable marks -/

section Attempts

variable {X Y B J : Type} [DecidableEq B] [LinearOrder J] {n : ℕ} {block : X → B}
  {obs : Y → B} {rules : J → MoveRule X Y B block obs n}

/-- A label with its mark as a function of a parameter. -/
abbrev Source (rules : J → MoveRule X Y B block obs n) (α : Type*) :=
  Σ j : J, α → Unit ⊕ (rules j).Mark

/-- The attempt read at a parameter. -/
def att {α : Type*} (x : α) (b : Source rules α) : Attempt rules := ⟨b.1, (b.2 x).getRight?⟩

variable {α : Type*} [MeasurableSpace α]

omit [LinearOrder J] in
theorem measurable_attemptMap {j : J} (hj : (rules j).Normalized)
    {o : α → Unit ⊕ (rules j).Mark} (ho : Measurable o) {z : α → State X Y n}
    (hz : Measurable z) :
    Measurable fun x => attemptMap (rules := rules) ⟨j, (o x).getRight?⟩ (z x) := by
  have hmap : Measurable fun y : (rules j).Mark × State X Y n => (rules j).map y.1 y.2 :=
    hj.2.2.2.2.1
  have h : Measurable fun y : (Unit ⊕ (rules j).Mark) × State X Y n =>
      attemptMap (rules := rules) ⟨j, y.1.getRight?⟩ y.2 := by
    have h1 := (Measurable.sumElim (measurable_snd (α := Unit) (β := State X Y n)) hmap).comp
      (MeasurableEquiv.sumProdDistrib Unit (rules j).Mark (State X Y n)).measurable
    convert h1 using 1
    funext y
    obtain ⟨u | m, s⟩ := y <;> rfl
  exact h.comp (ho.prodMk hz)

omit [LinearOrder J] in
theorem measurable_factor {j : J} (hj : (rules j).Normalized)
    {o : α → Unit ⊕ (rules j).Mark} (ho : Measurable o) {z : α → State X Y n}
    (hz : Measurable z) :
    Measurable fun x => Sum.elim (fun _ => (rules j).pass (z x))
      (fun mark => (rules j).fail (z x, mark)) (o x) := by
  have hpass : Measurable (rules j).pass := hj.2.2.1
  have hfail : Measurable (rules j).fail := hj.2.2.2.1
  have h : Measurable fun y : (Unit ⊕ (rules j).Mark) × State X Y n =>
      Sum.elim (fun _ => (rules j).pass y.2) (fun mark => (rules j).fail (y.2, mark)) y.1 := by
    have h1 := (Measurable.sumElim (hpass.comp (measurable_snd (α := Unit)))
      (hfail.comp (measurable_swap (α := (rules j).Mark) (β := State X Y n)))).comp
      (MeasurableEquiv.sumProdDistrib Unit (rules j).Mark (State X Y n)).measurable
    convert h1 using 1
    funext y
    obtain ⟨u | m, s⟩ := y <;> rfl
  exact h.comp (ho.prodMk hz)

omit [LinearOrder J] in
theorem measurable_runState (hn : ∀ j, (rules j).Normalized) (l : List (Source rules α))
    (hl : ∀ b ∈ l, Measurable b.2) {r : α → State X Y n} (hr : Measurable r) :
    Measurable fun x => runState (r x) (l.map (att x)) := by
  induction l generalizing r with
  | nil => exact hr
  | cons b l ih =>
    simp only [List.map_cons, runState_cons]
    exact ih (fun c hc => hl c (List.mem_cons_of_mem _ hc))
      (measurable_attemptMap (hn b.1) (hl b List.mem_cons_self) hr)

omit [MeasurableSpace α] in
theorem tries_att (x : α) (pre : List (Source rules α)) (j : J) :
    tries (pre.map (att x)) j = (pre.filter fun b => b.1 = j).length := by
  unfold tries
  rw [List.filter_map, List.length_map]
  rfl

theorem measurable_wt (hn : ∀ j, (rules j).Normalized) (F : Finset (J × ℕ))
    (pre l : List (Source rules α)) (hpre : ∀ b ∈ pre, Measurable b.2)
    (hl : ∀ b ∈ l, Measurable b.2) {r : α → State X Y n} (hr : Measurable r) :
    Measurable fun x => wt F (r x) (pre.map (att x)) (l.map (att x)) := by
  induction l generalizing pre with
  | nil => exact measurable_const
  | cons b l ih =>
    have hb := hl b List.mem_cons_self
    have hstate := measurable_runState hn pre hpre hr
    simp only [List.map_cons, wt]
    refine Measurable.mul ?_ ?_
    · have heq : (fun x => fac F (r x) (pre.map (att x)) (att x b)) = fun x =>
          if (b.1, (pre.filter fun c => c.1 = b.1).length + 1) ∈ F then
            Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) (b.2 x)
          else Sum.elim (fun _ => (rules b.1).pass (runState (r x) (pre.map (att x))))
            (fun mark => (rules b.1).fail (runState (r x) (pre.map (att x)), mark)) (b.2 x) := by
        funext x
        unfold fac
        rw [tries_att]
        change (if (b.1, (pre.filter fun c => c.1 = b.1).length + 1) ∈ F then _ else _) = _
        refine ite_congr rfl (fun _ => ?_) fun _ => ?_
        all_goals
          unfold att
          cases b.2 x <;> rfl
      rw [heq]
      by_cases hF : (b.1, (pre.filter fun c => c.1 = b.1).length + 1) ∈ F
      · simp only [hF, ite_true]
        have h1 : Measurable fun _ : Unit => (1 : ℝ) := measurable_const
        have h0 : Measurable fun _ : (rules b.1).Mark => (0 : ℝ) := measurable_const
        exact (h1.sumElim h0).comp hb
      · simp only [hF, ite_false]
        exact measurable_factor (hn b.1) hb hstate
    · have h := ih (pre ++ [b]) (fun c hc => ?_) fun c hc => hl c (List.mem_cons_of_mem _ hc)
      · simpa only [List.map_append, List.map_cons, List.map_nil] using h
      · rcases List.mem_append.1 hc with hc | hc
        · exact hpre c hc
        · exact List.mem_singleton.1 hc ▸ hb

end Attempts

end SigmaModel.HistoryRestrictedRun
