module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Real.Basic

/-!
# Pairings of slots (Wick's rule, B:43)

A pairing of `Fin m` is a fixed-point-free involution; `linesProd C p x` is the product of `C(x_s, x_{p s})` over the
pairs `{s, p s}` (each once, at its smaller slot), and `pairSum C x` the sum over the pairings. For a symmetric `C`:
the product does not depend on which slot of each pair is used (`prod_orient`), so `pairSum` is invariant under a
relabelling of the slots (`sum_pair_relabel`); the pairings of `Fin (a + b)` which preserve the two blocks give the
product of the sums of the blocks (`sum_pair_blocks`); there is no pairing of an odd number of slots.
-/

@[expose] public section

noncomputable section

open Finset

namespace YMFlow.M3.Proofs.VacuumGraphs

variable {ι : Type}

/-- A pairing of the slots: a fixed-point-free involution. -/
def IsPair {m : ℕ} (p : Fin m → Fin m) : Prop := (∀ s, p (p s) = s) ∧ ∀ s, p s ≠ s

instance {m : ℕ} (p : Fin m → Fin m) : Decidable (IsPair p) := by unfold IsPair; infer_instance

/-- The product of the lines of a pairing, each once at its smaller slot. -/
def linesProd (C : ι → ι → ℝ) {m : ℕ} (p : Fin m → Fin m) (x : Fin m → ι) : ℝ :=
  ∏ s, if s < p s then C (x s) (x (p s)) else 1

/-- The sum over the pairings of the products of the lines (Wick's rule). -/
def pairSum (C : ι → ι → ℝ) {m : ℕ} (x : Fin m → ι) : ℝ :=
  ∑ p : Fin m → Fin m, if IsPair p then linesProd C p x else 0

/-- The product over the pairs of a pairing does not depend on the slot chosen in each pair. -/
theorem prod_orient {m : ℕ} {p : Fin m → Fin m} (hp : IsPair p) (F : Fin m → Fin m → ℝ)
    (hF : ∀ s, F (p s) (p (p s)) = F s (p s)) (r : Fin m → Fin m → Prop) [DecidableRel r]
    (hr : ∀ s, r s (p s) ↔ ¬ r (p s) s) :
    ∏ s, (if s < p s then F s (p s) else 1) = ∏ s, (if r s (p s) then F s (p s) else 1) := by
  have hlt : ∀ s, s < p s ↔ ¬ p s < s := fun s => by
    constructor
    · intro h h'; exact absurd (h.trans h') (lt_irrefl _)
    · intro h; exact lt_of_le_of_ne (not_lt.1 h) (hp.2 s).symm
  rw [← prod_filter, ← prod_filter]
  refine prod_nbij' (fun s => if r s (p s) then s else p s) (fun t => if t < p t then t else p t)
    ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    by_cases h : r s (p s)
    · rw [if_pos h]; exact h
    · rw [if_neg h, hp.1 s]; exact not_not.1 (mt (hr s).2 h)
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    by_cases h : t < p t
    · rw [if_pos h]; exact h
    · rw [if_neg h, hp.1 t]; exact lt_of_le_of_ne (not_lt.1 h) (hp.2 t)
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    by_cases h : r s (p s)
    · simp only [if_pos h, if_pos hs]
    · simp only [if_neg h, hp.1 s, if_neg ((hlt s).1 hs)]
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    by_cases h : t < p t
    · simp only [if_pos h, if_pos ht]
    · have h' : ¬ r (p t) t := (hr t).1 ht
      simp only [if_neg h, hp.1 t, if_neg h']
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    by_cases h : r s (p s)
    · simp only [if_pos h]
    · simp only [if_neg h]; exact (hF s).symm

/-- A pairing conjugated by a bijection of the slots is a pairing. -/
theorem isPair_conj_iff {m m' : ℕ} (σ : Fin m ≃ Fin m') (p : Fin m → Fin m) :
    IsPair (σ ∘ p ∘ σ.symm) ↔ IsPair p := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s => σ.injective ?_, fun s h => h2 (σ s) ?_⟩
    · simpa using h1 (σ s)
    · simp [h]
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => ?_, fun t h => h2 (σ.symm t) ?_⟩
    · simp [h1]
    · simpa using congrArg σ.symm h

/-- The lines of a conjugated pairing (`C` symmetric). -/
theorem linesProd_conj {m m' : ℕ} {C : ι → ι → ℝ} (hC : ∀ i j, C i j = C j i) (σ : Fin m ≃ Fin m')
    {p : Fin m → Fin m} (hp : IsPair p) (y : Fin m' → ι) :
    linesProd C (σ ∘ p ∘ σ.symm) y = linesProd C p (y ∘ σ) := by
  unfold linesProd
  rw [← σ.prod_comp]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  symm
  refine prod_orient hp (fun s t => C (y (σ s)) (y (σ t))) (fun s => by simp [hp.1 s, hC])
    (fun s t => σ s < σ t) (fun s => ?_)
  have hne : σ s ≠ σ (p s) := fun h => hp.2 s (σ.injective h).symm
  constructor
  · intro h h'; exact absurd (h.trans h') (lt_irrefl _)
  · intro h; exact lt_of_le_of_ne (not_lt.1 h) hne

/-- Relabelling the slots in a sum over pairings with a constraint `Q` (`C` symmetric). -/
theorem sum_pair_relabel {m m' : ℕ} {C : ι → ι → ℝ} (hC : ∀ i j, C i j = C j i) (σ : Fin m ≃ Fin m')
    (y : Fin m' → ι) (Q : (Fin m' → Fin m') → Prop) [DecidablePred Q] :
    (∑ p : Fin m → Fin m, if IsPair p ∧ Q (σ ∘ p ∘ σ.symm) then linesProd C p (y ∘ σ) else 0) =
      ∑ q : Fin m' → Fin m', if IsPair q ∧ Q q then linesProd C q y else 0 := by
  refine Fintype.sum_equiv (σ.arrowCongr σ) _ _ fun p => ?_
  have he : (σ.arrowCongr σ) p = σ ∘ p ∘ σ.symm := by
    funext t; simp [Equiv.arrowCongr_apply]
  rw [he]
  by_cases hp : IsPair p
  · by_cases hq : Q (σ ∘ p ∘ σ.symm)
    · rw [if_pos ⟨hp, hq⟩, if_pos ⟨(isPair_conj_iff σ p).2 hp, hq⟩, linesProd_conj hC σ hp]
    · rw [if_neg (fun h => hq h.2), if_neg (fun h => hq h.2)]
  · rw [if_neg (fun h => hp h.1), if_neg (fun h => hp ((isPair_conj_iff σ p).1 h.1))]

/-- `pairSum` is invariant under a relabelling of the slots (`C` symmetric). -/
theorem pairSum_relabel {m m' : ℕ} {C : ι → ι → ℝ} (hC : ∀ i j, C i j = C j i) (σ : Fin m ≃ Fin m')
    (y : Fin m' → ι) : pairSum C (y ∘ σ) = pairSum C y := by
  have h := sum_pair_relabel hC σ y (fun _ => True)
  simp only [and_true] at h
  exact h

/-- The pairing of `Fin (a + b)` made of a pairing of each block. -/
def glue {a b : ℕ} (p₁ : Fin a → Fin a) (p₂ : Fin b → Fin b) : Fin (a + b) → Fin (a + b) :=
  Fin.addCases (fun i => Fin.castAdd b (p₁ i)) (fun j => Fin.natAdd a (p₂ j))

/-- The restriction of a map of `Fin (a + b)` to the first block. -/
def split₁ {a b : ℕ} (q : Fin (a + b) → Fin (a + b)) (i : Fin a) : Fin a :=
  if h : (q (Fin.castAdd b i) : ℕ) < a then ⟨_, h⟩ else i

/-- The restriction of a map of `Fin (a + b)` to the second block. -/
def split₂ {a b : ℕ} (q : Fin (a + b) → Fin (a + b)) (j : Fin b) : Fin b :=
  if h : a ≤ (q (Fin.natAdd a j) : ℕ) then ⟨(q (Fin.natAdd a j) : ℕ) - a, by omega⟩ else j

theorem linesProd_glue {a b : ℕ} (C : ι → ι → ℝ) (p₁ : Fin a → Fin a) (p₂ : Fin b → Fin b)
    (y : Fin (a + b) → ι) :
    linesProd C (glue p₁ p₂) y =
      linesProd C p₁ (fun i => y (Fin.castAdd b i)) * linesProd C p₂ (fun j => y (Fin.natAdd a j)) := by
  unfold linesProd
  rw [Fin.prod_univ_add]
  congr 1
  · refine prod_congr rfl fun i _ => ?_
    simp only [glue, Fin.addCases_left]
    have e : Fin.castAdd b i < Fin.castAdd b (p₁ i) ↔ i < p₁ i := by
      simp only [Fin.lt_def, Fin.val_castAdd]
    by_cases h : i < p₁ i
    · rw [if_pos h, if_pos (e.2 h)]
    · rw [if_neg h, if_neg (e.not.2 h)]
  · refine prod_congr rfl fun j _ => ?_
    simp only [glue, Fin.addCases_right]
    have e := Fin.natAdd_lt_natAdd_iff a (i := j) (j := p₂ j)
    by_cases h : j < p₂ j
    · rw [if_pos h, if_pos (e.2 h)]
    · rw [if_neg h, if_neg (e.not.2 h)]

theorem isPair_glue {a b : ℕ} {p₁ : Fin a → Fin a} {p₂ : Fin b → Fin b} (h₁ : IsPair p₁) (h₂ : IsPair p₂) :
    IsPair (glue p₁ p₂) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) s
    · simp [glue, h₁.1 i]
    · simp [glue, h₂.1 j]
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) s
    · simpa [glue, Fin.ext_iff] using fun h => h₁.2 i (Fin.ext h)
    · simpa [glue, Fin.ext_iff] using fun h => h₂.2 j (Fin.ext h)

theorem glue_mem {a b : ℕ} (p₁ : Fin a → Fin a) (p₂ : Fin b → Fin b) (s : Fin (a + b)) :
    ((glue p₁ p₂ s : ℕ) < a ↔ (s : ℕ) < a) := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) s
  · simp [glue]
  · simp [glue]

theorem split_glue {a b : ℕ} (p₁ : Fin a → Fin a) (p₂ : Fin b → Fin b) :
    split₁ (glue p₁ p₂) = p₁ ∧ split₂ (glue p₁ p₂) = p₂ := by
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · simp [split₁, glue]
  · simp [split₂, glue]

theorem glue_split {a b : ℕ} {q : Fin (a + b) → Fin (a + b)} (hq : ∀ s, ((q s : ℕ) < a ↔ (s : ℕ) < a)) :
    glue (split₁ q) (split₂ q) = q := by
  funext s
  refine Fin.addCases (fun i => ?_) (fun j => ?_) s
  · have h := (hq (Fin.castAdd b i)).2 (by simp)
    simp [glue, split₁, h]
  · have h : a ≤ (q (Fin.natAdd a j) : ℕ) := by
      have := (hq (Fin.natAdd a j)).1.mt (by simp); omega
    simp only [glue, Fin.addCases_right, split₂, dif_pos h, Fin.ext_iff, Fin.natAdd_mk]
    omega

theorem isPair_split {a b : ℕ} {q : Fin (a + b) → Fin (a + b)} (hp : IsPair q)
    (hq : ∀ s, ((q s : ℕ) < a ↔ (s : ℕ) < a)) : IsPair (split₁ q) ∧ IsPair (split₂ q) := by
  have hg := glue_split hq
  rw [← hg] at hp
  refine ⟨⟨fun i => ?_, fun i h => ?_⟩, ⟨fun j => ?_, fun j h => ?_⟩⟩
  · have := hp.1 (Fin.castAdd b i)
    simpa [glue, Fin.ext_iff] using this
  · exact hp.2 (Fin.castAdd b i) (by simp [glue, h])
  · have := hp.1 (Fin.natAdd a j)
    simpa [glue, Fin.ext_iff] using this
  · exact hp.2 (Fin.natAdd a j) (by simp [glue, h])

/-- The pairings of `Fin (a + b)` which preserve the two blocks give the product of the sums of the blocks. -/
theorem sum_pair_blocks {a b : ℕ} (C : ι → ι → ℝ) (y : Fin (a + b) → ι) :
    (∑ q : Fin (a + b) → Fin (a + b), if IsPair q ∧ (∀ s, ((q s : ℕ) < a ↔ (s : ℕ) < a)) then
        linesProd C q y else 0) =
      pairSum C (fun i => y (Fin.castAdd b i)) * pairSum C (fun j => y (Fin.natAdd a j)) := by
  unfold pairSum
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  have hr : ∀ x : (Fin a → Fin a) × (Fin b → Fin b),
      ((if IsPair x.1 then linesProd C x.1 (fun i => y (Fin.castAdd b i)) else 0) *
        if IsPair x.2 then linesProd C x.2 (fun j => y (Fin.natAdd a j)) else 0) =
      if IsPair x.1 ∧ IsPair x.2 then
        linesProd C x.1 (fun i => y (Fin.castAdd b i)) * linesProd C x.2 (fun j => y (Fin.natAdd a j))
      else 0 := fun x => by
    by_cases h1 : IsPair x.1 <;> by_cases h2 : IsPair x.2 <;> simp [h1, h2]
  simp only [hr]
  rw [← sum_filter, ← sum_filter]
  symm
  refine sum_nbij' (fun x => glue x.1 x.2) (fun q => (split₁ q, split₂ q)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact ⟨isPair_glue hx.1 hx.2, glue_mem x.1 x.2⟩
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    exact isPair_split hq.1 hq.2
  · intro x _
    have := split_glue x.1 x.2
    simp [this.1, this.2]
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    exact glue_split hq.2
  · intro x _
    rw [linesProd_glue]

/-- A pairing exists only on an even number of slots. -/
theorem even_of_isPair {m : ℕ} {p : Fin m → Fin m} (hp : IsPair p) : Even m := by
  have h1 : (univ.filter fun s : Fin m => p s < s).card = (univ.filter fun s : Fin m => s < p s).card := by
    refine card_nbij' p p ?_ ?_ ?_ ?_
    · intro s hs; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs ⊢; rwa [hp.1 s]
    · intro s hs; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs ⊢; rwa [hp.1 s]
    · intro s _; exact hp.1 s
    · intro s _; exact hp.1 s
  have h2 : (univ.filter fun s : Fin m => ¬ s < p s) = univ.filter fun s : Fin m => p s < s := by
    ext s; simp only [mem_filter, mem_univ, true_and, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (hp.2 s), fun h => h.le⟩
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) fun s => s < p s
  rw [h2, h1, card_univ, Fintype.card_fin] at h3
  exact ⟨_, h3.symm⟩

/-- There is no pairing of an odd number of slots. -/
theorem pairSum_odd {m : ℕ} (hm : ¬ Even m) (C : ι → ι → ℝ) (x : Fin m → ι) : pairSum C x = 0 :=
  sum_eq_zero fun _ _ => if_neg fun hp => hm (even_of_isPair hp)

end YMFlow.M3.Proofs.VacuumGraphs
