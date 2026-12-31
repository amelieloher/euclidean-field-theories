module

public import Mathlib.Probability.Kernel.Composition.Lemmas
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# The reverse chain run from every level, for `CalReferenceSpine` (P2:L4546–4552, L4654)

A generic form of the reverse run. There are levels `α 0, …, α J`, a kernel `K₀` from level `0`
to a further variable, and reverse kernels `K i` from level `i+1` to level `i`. The chain from a
value at level `i` fills the lower levels. No Markov property is used: the conditional law of a
run given a level is the chain below that level followed by the conditional law of the run given
its prefix.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalReferenceSpine

variable {J : ℕ} {β : Type*} {α : Fin (J+1) → Type*} [MeasurableSpace β]
  [∀ i, MeasurableSpace (α i)] [∀ i, Nonempty (α i)]

/-- The levels up to `i`, with the further variable. -/
abbrev Pre (β : Type*) (α : Fin (J+1) → Type*) (i : Fin (J+1)) :=
  β × ((k : {k : Fin (J+1) // k ≤ i}) → α k.val)

/-- The prefix of a full family of levels. -/
@[expose] def pre (i : Fin (J+1)) (c : β × ((k : Fin (J+1)) → α k)) : Pre β α i :=
  (c.1, fun k => c.2 k.val)

omit [∀ i, Nonempty (α i)] in
theorem measurable_pre (i : Fin (J+1)) : Measurable (pre (β := β) (α := α) i) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun k =>
    (measurable_pi_apply k.val).comp measurable_snd)

/-- The reverse chain from level `i`. Levels above `i` carry a fixed junk value. -/
@[expose] noncomputable def chain (K₀ : Kernel (α 0) β)
    (K : ∀ i : Fin J, Kernel (α i.succ) (α i.castSucc)) (i : Fin (J+1)) :
    Kernel (α i) (β × ((k : Fin (J+1)) → α k)) :=
  Fin.induction (motive := fun i => Kernel (α i) (β × ((k : Fin (J+1)) → α k)))
    ((K₀ ×ₖ Kernel.id).map fun p =>
      (p.1, Function.update (fun k => Classical.arbitrary (α k)) 0 p.2))
    (fun i Ψ => ((Ψ ∘ₖ K i) ×ₖ Kernel.id).map fun p =>
      (p.1.1, Function.update p.1.2 i.succ p.2)) i

variable {K₀ : Kernel (α 0) β} {K : ∀ i : Fin J, Kernel (α i.succ) (α i.castSucc)}
  [IsMarkovKernel K₀] [∀ i, IsMarkovKernel (K i)]

private theorem measurable_start :
    Measurable (fun p : β × α 0 =>
      (p.1, Function.update (fun k => Classical.arbitrary (α k)) 0 p.2)) :=
  measurable_fst.prodMk ((measurable_update _).comp measurable_snd)

omit [∀ i, Nonempty (α i)] in
private theorem measurable_extend (i : Fin (J+1)) :
    Measurable (fun p : (β × ((k : Fin (J+1)) → α k)) × α i =>
      (p.1.1, Function.update p.1.2 i p.2)) :=
  measurable_fst.fst.prodMk
    (measurable_update'.comp (measurable_fst.snd.prodMk measurable_snd))

instance chain_markov (i : Fin (J+1)) : IsMarkovKernel (chain K₀ K i) := by
  induction i using Fin.induction with
  | zero =>
    change IsMarkovKernel ((K₀ ×ₖ Kernel.id).map _)
    exact Kernel.IsMarkovKernel.map _ measurable_start
  | succ i ih =>
    rw [chain, Fin.induction_succ]
    change IsMarkovKernel (((chain K₀ K i.castSucc ∘ₖ K i) ×ₖ Kernel.id).map _)
    exact Kernel.IsMarkovKernel.map _ (measurable_extend _)

omit [∀ i, IsMarkovKernel (K i)] in
theorem chain_zero (V : α 0) :
    chain K₀ K 0 V =
      (K₀ V).map (fun b => (b, Function.update (fun k => Classical.arbitrary (α k)) 0 V)) := by
  change ((K₀ ×ₖ Kernel.id).map _) V = _
  rw [Kernel.map_apply _ measurable_start, Kernel.prod_apply,
    Kernel.id_apply, Measure.prod_dirac,
    Measure.map_map measurable_start measurable_prodMk_right]
  rfl

theorem chain_succ (i : Fin J) (V : α i.succ) :
    chain K₀ K i.succ V =
      (chain K₀ K i.castSucc ∘ₘ K i V).map
        (fun c => (c.1, Function.update c.2 i.succ V)) := by
  conv_lhs => rw [chain, Fin.induction_succ]
  change (((chain K₀ K i.castSucc ∘ₖ K i) ×ₖ Kernel.id).map _) V = _
  rw [Kernel.map_apply _ (measurable_extend _), Kernel.prod_apply, Kernel.id_apply,
    Kernel.comp_apply, Measure.prod_dirac,
    Measure.map_map (measurable_extend _) measurable_prodMk_right]
  rfl

omit [∀ i, Nonempty (α i)] in
private theorem measurable_put (i : Fin (J+1)) (V : α i) :
    Measurable (fun c : β × ((k : Fin (J+1)) → α k) => (c.1, Function.update c.2 i V)) :=
  (measurable_extend i).comp measurable_prodMk_right

/-- The chain from `V` at level `i` has the value `V` there. -/
theorem chain_top [∀ i, MeasurableSingletonClass (α i)] (i : Fin (J+1)) (V : α i) :
    ∀ᵐ c ∂chain K₀ K i V, c.2 i = V := by
  have hm : MeasurableSet {c : β × ((k : Fin (J+1)) → α k) | c.2 i = V} :=
    ((measurable_pi_apply i).comp measurable_snd) (measurableSet_singleton V)
  induction i using Fin.cases with
  | zero =>
    have h : Measurable (fun b : β =>
        (b, Function.update (fun k => Classical.arbitrary (α k)) 0 V)) :=
      measurable_prodMk_right
    rw [chain_zero, ae_map_iff h.aemeasurable hm]
    exact Filter.Eventually.of_forall fun _ => by simp
  | succ i =>
    rw [chain_succ, ae_map_iff (measurable_put _ _).aemeasurable hm]
    exact Filter.Eventually.of_forall fun _ => by simp

/-- If the reverse kernels keep the sets `S`, then so does the chain. -/
theorem chain_mem {S : ∀ i, Set (α i)} (hS : ∀ i, MeasurableSet (S i))
    (hK : ∀ i : Fin J, ∀ V ∈ S i.succ, ∀ᵐ x ∂K i V, x ∈ S i.castSucc)
    (i : Fin (J+1)) : ∀ V ∈ S i, ∀ᵐ c ∂chain K₀ K i V, ∀ k ≤ i, c.2 k ∈ S k := by
  have hm (i : Fin (J+1)) :
      MeasurableSet {c : β × ((k : Fin (J+1)) → α k) | ∀ k ≤ i, c.2 k ∈ S k} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      ((measurable_pi_apply k).comp measurable_snd) (hS k)
  induction i using Fin.induction with
  | zero =>
    intro V hV
    have h : Measurable (fun b : β =>
        (b, Function.update (fun k => Classical.arbitrary (α k)) 0 V)) :=
      measurable_prodMk_right
    rw [chain_zero, ae_map_iff h.aemeasurable (hm 0)]
    refine Filter.Eventually.of_forall fun _ k hk => ?_
    obtain rfl : k = 0 := Fin.le_zero_iff.mp hk
    simpa using hV
  | succ i ih =>
    intro V hV
    rw [chain_succ, ae_map_iff (measurable_put _ _).aemeasurable (hm _)]
    refine Measure.ae_comp_of_ae_ae (measurable_put _ _ (hm _))
      ((hK i V hV).mono fun x hx => (ih x hx).mono fun c hc k hk => ?_)
    change Function.update c.2 i.succ V k ∈ S k
    by_cases h : k = i.succ
    · subst h
      simpa using hV
    · rw [Function.update_of_ne h]
      exact hc k (Fin.le_castSucc_iff.mpr (lt_of_le_of_ne hk h))

/-- One reverse step does not change the levels below. -/
theorem chain_pre_succ (i : Fin J) (V : α i.succ) :
    (chain K₀ K i.succ V).map (pre i.castSucc) =
      (chain K₀ K i.castSucc ∘ₘ K i V).map (pre i.castSucc) := by
  rw [chain_succ, Measure.map_map (measurable_pre _) (measurable_put _ _)]
  refine congrArg (Measure.map · _) (funext fun c => Prod.ext rfl (funext fun k => ?_))
  exact Function.update_of_ne (k.2.trans_lt i.castSucc_lt_succ).ne _ _

/-- With invariant level laws, the run from the top has the same prefix law at level `i` as
the run restarted at `i` from the level law. -/
theorem chain_prefix_law (μ : ∀ i, Measure (α i))
    (hμ : ∀ i : Fin J, K i ∘ₘ μ i.succ = μ i.castSucc) (i : Fin (J+1)) :
    (chain K₀ K (Fin.last J) ∘ₘ μ (Fin.last J)).map (pre i) =
      (chain K₀ K i ∘ₘ μ i).map (pre i) := by
  induction i using Fin.reverseInduction with
  | last => rfl
  | cast i ih =>
    let res : Pre β α i.succ → Pre β α i.castSucc :=
      fun p => (p.1, fun k => p.2 ⟨k.val, k.2.trans i.castSucc_lt_succ.le⟩)
    have hres : Measurable res :=
      measurable_fst.prodMk (measurable_pi_iff.mpr fun k =>
        (measurable_pi_apply (X := fun j : {j : Fin (J+1) // j ≤ i.succ} => α j.val)
          ⟨k.val, k.2.trans i.castSucc_lt_succ.le⟩).comp measurable_snd)
    have he : pre (β := β) (α := α) i.castSucc = res ∘ pre i.succ := rfl
    have h1 := congrArg (Measure.map res) ih
    rw [Measure.map_map hres (measurable_pre _), Measure.map_map hres (measurable_pre _),
      ← he] at h1
    rw [h1, ← hμ i, Measure.comp_assoc, Measure.map_comp _ _ (measurable_pre _),
      Measure.map_comp _ _ (measurable_pre _)]
    refine Measure.bind_congr_right (Filter.Eventually.of_forall fun V => ?_)
    rw [Kernel.map_apply _ (measurable_pre _), Kernel.map_apply _ (measurable_pre _),
      chain_pre_succ, Kernel.comp_apply]

end SigmaModel.CalReferenceSpine
