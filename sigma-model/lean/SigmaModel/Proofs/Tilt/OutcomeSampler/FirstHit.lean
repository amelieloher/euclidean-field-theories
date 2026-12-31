module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Rejection in a sequence of independent proposals
General facts used by `TiltOutcomeSampler` (P2:L5671–5675): the law of the first proposal of an
independent sequence which lies in a set, the law of the outcome of this proposal, and the
comparison of the outcomes of two acceptance sets which read the same proposals.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.TiltOutcomeSampler

variable {E O P : Type*}

/-- The sequences whose first entry in `B` exists and lies in `T`, provided `T ⊆ B`. -/
def firstHit (B T : Set E) : Set (ℕ → E) :=
  {ω | ∃ k, (∀ m < k, ω m ∉ B) ∧ ω k ∈ T}

open Classical in
/-- The outcome `g` of the first entry which lies in `A`, and `o` if there is none. -/
noncomputable def firstOutcome (A : Set E) (g : E → O) (o : O) (ω : ℕ → E) : O :=
  if h : ∃ k, ω k ∈ A then g (ω (Nat.find h)) else o

theorem firstOutcome_of_hit {A : Set E} {g : E → O} {o : O} {ω : ℕ → E} {k : ℕ}
    (hlt : ∀ m < k, ω m ∉ A) (hk : ω k ∈ A) : firstOutcome A g o ω = g (ω k) := by
  classical
  have h : ∃ k, ω k ∈ A := ⟨k, hk⟩
  have hfind : Nat.find h = k := (Nat.find_eq_iff h).2 ⟨hk, hlt⟩
  unfold firstOutcome
  rw [dite_eq_left h, hfind]

theorem firstOutcome_of_never {A : Set E} {g : E → O} {o : O} {ω : ℕ → E}
    (h : ∀ k, ω k ∉ A) : firstOutcome A g o ω = o := by
  unfold firstOutcome
  exact dite_eq_right (not_exists.2 h)

/-- An outcome different from the default one comes from an accepted proposal. -/
theorem exists_mem_of_firstOutcome_ne {A : Set E} {g : E → O} {o : O} {ω : ℕ → E}
    (h : firstOutcome A g o ω ≠ o) : ∃ e ∈ A, g e = firstOutcome A g o ω := by
  classical
  by_cases hex : ∃ k, ω k ∈ A
  · refine ⟨ω (Nat.find hex), Nat.find_spec hex, ?_⟩
    unfold firstOutcome
    rw [dite_eq_left hex]
  · exact absurd (firstOutcome_of_never (not_exists.1 hex)) h

/-- Two acceptance sets give the same outcome unless the first proposal which is accepted by
one of them is accepted by exactly one. -/
theorem firstOutcome_eq_of_notMem {A A' : Set E} {g : E → O} {o : O} {ω : ℕ → E}
    (h : ω ∉ firstHit (A ∪ A') (symmDiff A A')) :
    firstOutcome A g o ω = firstOutcome A' g o ω := by
  classical
  by_cases hex : ∃ k, ω k ∈ A ∪ A'
  · have hlt : ∀ m < Nat.find hex, ω m ∉ A ∪ A' := fun m hm => Nat.find_min hex hm
    have hboth : ω (Nat.find hex) ∈ A ∧ ω (Nat.find hex) ∈ A' := by
      have hn : ω (Nat.find hex) ∉ symmDiff A A' := fun hs => h ⟨_, hlt, hs⟩
      rw [mem_symmDiff] at hn
      rcases Nat.find_spec hex with h1 | h1
      · exact ⟨h1, by_contra fun h2 => hn (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨by_contra fun h2 => hn (Or.inr ⟨h1, h2⟩), h1⟩
    rw [firstOutcome_of_hit (fun m hm h1 => hlt m hm (Or.inl h1)) hboth.1,
      firstOutcome_of_hit (fun m hm h1 => hlt m hm (Or.inr h1)) hboth.2]
  · rw [firstOutcome_of_never fun k hk => hex ⟨k, Or.inl hk⟩,
      firstOutcome_of_never fun k hk => hex ⟨k, Or.inr hk⟩]

section measurable

variable [MeasurableSpace E] [MeasurableSpace O] [MeasurableSpace P]

/-- Joint measurability of a first hit whose sets depend measurably on a parameter. -/
theorem measurableSet_firstHit_param {B T : Set (P × E)} (hB : MeasurableSet B)
    (hT : MeasurableSet T) :
    MeasurableSet {z : P × (ℕ → E) |
      z.2 ∈ firstHit (Prod.mk z.1 ⁻¹' B) (Prod.mk z.1 ⁻¹' T)} := by
  have hm : ∀ k : ℕ, Measurable fun z : P × (ℕ → E) => (z.1, z.2 k) := fun k =>
    measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
  have h : {z : P × (ℕ → E) | z.2 ∈ firstHit (Prod.mk z.1 ⁻¹' B) (Prod.mk z.1 ⁻¹' T)} =
      ⋃ k, (⋂ m, ⋂ (_ : m < k), (fun z : P × (ℕ → E) => (z.1, z.2 m)) ⁻¹' Bᶜ) ∩
        (fun z : P × (ℕ → E) => (z.1, z.2 k)) ⁻¹' T := by
    ext z
    simp [firstHit]
  rw [h]
  exact MeasurableSet.iUnion fun k =>
    (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => hm m hB.compl).inter (hm k hT)

theorem measurableSet_firstHit {B T : Set E} (hB : MeasurableSet B) (hT : MeasurableSet T) :
    MeasurableSet (firstHit B T) := by
  have h := measurableSet_firstHit_param (P := Unit) (B := Prod.snd ⁻¹' B)
    (T := Prod.snd ⁻¹' T) (measurable_snd hB) (measurable_snd hT)
  exact measurable_prodMk_left (x := ()) h

/-- Joint measurability of the outcome. -/
theorem measurable_firstOutcome_param {A : Set (P × E)} (hA : MeasurableSet A) {g : E → O}
    (hg : Measurable g) (o : O) :
    Measurable fun z : P × (ℕ → E) => firstOutcome (Prod.mk z.1 ⁻¹' A) g o z.2 := by
  intro S hS
  have hhit := measurableSet_firstHit_param hA (hA.inter (measurable_snd (hg hS)))
  have hany := measurableSet_firstHit_param hA hA
  have h : (fun z : P × (ℕ → E) => firstOutcome (Prod.mk z.1 ⁻¹' A) g o z.2) ⁻¹' S =
      {z : P × (ℕ → E) | z.2 ∈ firstHit (Prod.mk z.1 ⁻¹' A)
          (Prod.mk z.1 ⁻¹' (A ∩ Prod.snd ⁻¹' (g ⁻¹' S)))} ∪
        ({z : P × (ℕ → E) | z.2 ∈ firstHit (Prod.mk z.1 ⁻¹' A) (Prod.mk z.1 ⁻¹' A)}ᶜ ∩
          {_z | o ∈ S}) := by
    ext z
    classical
    by_cases hex : ∃ k, z.2 k ∈ Prod.mk z.1 ⁻¹' A
    · have hk := Nat.find_spec hex
      have hlt : ∀ m < Nat.find hex, z.2 m ∉ Prod.mk z.1 ⁻¹' A := fun m hm =>
        Nat.find_min hex hm
      have hany' : z.2 ∈ firstHit (Prod.mk z.1 ⁻¹' A) (Prod.mk z.1 ⁻¹' A) := ⟨_, hlt, hk⟩
      have hval : firstOutcome (Prod.mk z.1 ⁻¹' A) g o z.2 = g (z.2 (Nat.find hex)) :=
        firstOutcome_of_hit hlt hk
      simp only [mem_preimage, hval, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq,
        hany', not_true_eq_false, false_and, or_false]
      constructor
      · exact fun hS' => ⟨_, hlt, hk, hS'⟩
      · rintro ⟨k, hk1, hk2, hk3⟩
        have : Nat.find hex = k := (Nat.find_eq_iff hex).2 ⟨hk2, hk1⟩
        rwa [this]
    · have hn := not_exists.1 hex
      have hany' : z.2 ∉ firstHit (Prod.mk z.1 ⁻¹' A) (Prod.mk z.1 ⁻¹' A) :=
        fun ⟨k, _, hk⟩ => hn k hk
      have hhit' : z.2 ∉ firstHit (Prod.mk z.1 ⁻¹' A)
          (Prod.mk z.1 ⁻¹' (A ∩ Prod.snd ⁻¹' (g ⁻¹' S))) := fun ⟨k, _, hk⟩ => hn k hk.1
      simp only [mem_preimage, firstOutcome_of_never hn, mem_union, mem_inter_iff, mem_compl_iff,
        mem_ofPred_eq, hany', hhit', not_false_eq_true, true_and, false_or]
  rw [h]
  exact hhit.union (hany.compl.inter (MeasurableSet.const _))

end measurable

section law

variable [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]

/-- The first proposal in `B` has the law of a proposal conditioned on `B`. -/
theorem infinitePi_firstHit {B T : Set E} (hB : MeasurableSet B) (hT : MeasurableSet T)
    (hTB : T ⊆ B) :
    Measure.infinitePi (fun _ : ℕ => μ) (firstHit B T) = μ T * (μ B)⁻¹ := by
  set t : ℕ → ℕ → Set E := fun k m => if m < k then Bᶜ else T with ht
  have htm : ∀ k m, MeasurableSet (t k m) := fun k m => by
    simp only [ht]; split_ifs; exacts [hB.compl, hT]
  have hcyl : ∀ k, (Finset.range (k+1) : Set ℕ).pi (t k) =
      {ω : ℕ → E | (∀ m < k, ω m ∉ B) ∧ ω k ∈ T} := by
    intro k
    ext ω
    simp only [mem_pi, Finset.coe_range, mem_Iio, mem_ofPred_eq, ht]
    constructor
    · intro h
      refine ⟨fun m hm => ?_, ?_⟩
      · simpa [hm] using h m (by omega)
      · simpa using h k (by omega)
    · intro h m hm
      split_ifs with hmk
      · exact h.1 m hmk
      · have : m = k := by omega
        exact this ▸ h.2
  have hunion : firstHit B T = ⋃ k, (Finset.range (k+1) : Set ℕ).pi (t k) := by
    simp only [hcyl]
    ext ω
    simp [firstHit]
  have hdisj : Pairwise (Function.onFun Disjoint fun k =>
      (Finset.range (k+1) : Set ℕ).pi (t k)) := by
    refine (pairwise_disjoint_on _).2 fun a b hab => Set.disjoint_left.2 fun ω ha hb => ?_
    rw [hcyl] at ha hb
    exact hb.1 a hab (hTB ha.2)
  have hval : ∀ k, Measure.infinitePi (fun _ : ℕ => μ) ((Finset.range (k+1) : Set ℕ).pi (t k)) =
      μ Bᶜ ^ k * μ T := by
    intro k
    rw [Measure.infinitePi_pi _ fun m _ => htm k m, Finset.prod_range_succ]
    congr 1
    · rw [Finset.prod_congr rfl (g := fun _ => μ Bᶜ) fun m hm => ?_, Finset.prod_const,
        Finset.card_range]
      simp only [ht, ite_eq_left (Finset.mem_range.1 hm)]
    · simp only [ht, lt_irrefl, ite_false]
  rw [hunion, measure_iUnion hdisj fun k =>
    MeasurableSet.pi (Finset.countable_toSet _) fun m _ => htm k m]
  simp only [hval]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, prob_compl_eq_one_sub hB,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one, mul_comm]

/-- The law of the outcome of rejection: the outcome of a proposal conditioned on acceptance. -/
theorem map_firstOutcome_apply [MeasurableSpace O] {A : Set E} (hA : MeasurableSet A)
    (hA0 : μ A ≠ 0) {g : E → O} (hg : Measurable g) (o : O) {S : Set O} (hS : MeasurableSet S) :
    (Measure.infinitePi fun _ : ℕ => μ).map (firstOutcome A g o) S =
      μ (A ∩ g ⁻¹' S) * (μ A)⁻¹ := by
  have hm : Measurable (firstOutcome A g o) := by
    have h := measurable_firstOutcome_param (P := Unit) (A := Prod.snd ⁻¹' A)
      (measurable_snd hA) hg o
    exact h.comp (measurable_prodMk_left (x := ()))
  have hae : ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => μ, ω ∈ firstHit A A := by
    refine (mem_ae_iff_prob_eq_one (measurableSet_firstHit hA hA)).2 ?_
    rw [infinitePi_firstHit μ hA hA subset_rfl, ENNReal.mul_inv_cancel hA0 (measure_ne_top _ _)]
  rw [Measure.map_apply hm hS,
    ← infinitePi_firstHit μ hA (hA.inter (hg hS)) inter_subset_left]
  refine measure_congr ?_
  filter_upwards [hae] with ω hω
  obtain ⟨k, hlt, hk⟩ := hω
  have hval : firstOutcome A g o ω = g (ω k) := firstOutcome_of_hit hlt hk
  refine propext ⟨fun h => ⟨k, hlt, hk, ?_⟩, ?_⟩
  · change g (ω k) ∈ S
    rw [← hval]; exact h
  · rintro ⟨k', hlt', hk', hS'⟩
    change firstOutcome A g o ω ∈ S
    rw [firstOutcome_of_hit hlt' hk']
    exact hS'

end law

end SigmaModel.TiltOutcomeSampler
