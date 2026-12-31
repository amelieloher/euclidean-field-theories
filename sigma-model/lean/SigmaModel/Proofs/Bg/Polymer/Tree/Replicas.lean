module

public import SigmaModel.Proofs.Bg.Polymer.Tree.SetBound
public import Mathlib.Data.Fintype.CardEmbedding

/-!
The finite colour construction for the ordered-tuple bound in `TreeJoining` (L1703–1710).
Copies of one label share its activity, and a tuple uses distinct colours at all positions.
-/

public section

noncomputable section

open scoped Classical

namespace SigmaModel.Bg.Polymer.Joining

open Finset SimpleGraph

variable {P : Type*}

/-- The allowed graph on tuple positions. -/
@[expose] def tupleAdj (compatible : P → P → Prop) (c : Tuple P) :
    SimpleGraph (Fin (c.1 + 1)) :=
  fromRel (fun i j => ¬ compatible (c.2 i) (c.2 j))

/-- The weight of a focused tuple, with its factorial divisor. -/
@[expose] def tupleWeight (compatible : P → P → Prop) (κ : P → ℝ)
    (focus : P → Prop) (c : Tuple P) : ℝ :=
  if ∃ i, focus (c.2 i) then
    factorialWeight c * spanningTreeCount (tupleAdj compatible c) * tupleProduct κ c
  else 0

theorem tupleWeight_nonneg (compatible : P → P → Prop) {κ : P → ℝ}
    (hκ : ∀ p, 0 ≤ κ p) (focus : P → Prop) (c : Tuple P) :
    0 ≤ tupleWeight compatible κ focus c := by
  unfold tupleWeight
  split
  · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      (prod_nonneg fun _ _ => hκ _)
  · rfl

private theorem fromRel_compl_adj {Q : Type*} {r : Q → Q → Prop}
    (hs : ∀ x y, r x y ↔ r y x) (x y : Q) :
    (fromRel (fun x y => ¬ r x y)).Adj x y ↔ x ≠ y ∧ ¬ r x y := by
  rw [fromRel_adj]
  exact and_congr_right (fun _ => or_iff_left_of_imp (fun h => mt (hs x y).mp h))

private theorem sum_copies_le {N : ℕ} (hN : 0 < N) (w : P → ℝ) (hw : ∀ p, 0 ≤ w p)
    (S : Finset (P × Fin N)) : (∑ q ∈ S, w q.1 / N) ≤ ∑ p ∈ S.image Prod.fst, w p := by
  rw [← sum_fiberwise_of_maps_to (t := S.image Prod.fst) (g := Prod.fst)
    (fun _ h => mem_image_of_mem _ h)]
  refine sum_le_sum (fun p _ => ?_)
  let F := S.filter (fun q => q.1 = p)
  have hcard : F.card ≤ N := by
    have hi : Function.Injective (fun q : F => q.val.2) := by
      intro q r h
      exact Subtype.ext (Prod.ext ((mem_filter.mp q.property).2.trans
        (mem_filter.mp r.property).2.symm) h)
    simpa using Fintype.card_le_of_injective _ hi
  trans ∑ _q ∈ F, w p / N
  · exact le_of_eq (sum_congr rfl (fun q hq => by rw [(mem_filter.mp hq).2]))
  · rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hN)]
    calc
      _ ≤ (N : ℝ) * w p := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hw p)
      _ = _ := mul_comm _ _

variable {compatible : P → P → Prop} {κ a : P → ℝ}

theorem finiteTest_copies {N : ℕ} (hN : 0 < N)
    (hs : ∀ x y, compatible x y ↔ compatible y x) (hκ : ∀ p, 0 ≤ κ p)
    (hKP : ∀ p (S : Finset P), (∀ q ∈ S, ¬ compatible p q) →
      ∑ q ∈ S, κ q * Real.exp (a q) ≤ a p) :
    FiniteTest (fromRel (fun p q : P × Fin N => ¬ compatible p.1 q.1))
      (fun p => κ p.1 / N) (a ∘ Prod.fst) := by
  intro p S hS
  calc
    _ = ∑ q ∈ S, (κ q.1 * Real.exp (a q.1)) / N :=
      sum_congr rfl (fun q _ => by dsimp; ring)
    _ ≤ ∑ q ∈ S.image Prod.fst, κ q * Real.exp (a q) :=
      sum_copies_le hN _ (fun q => mul_nonneg (hκ q) (Real.exp_pos _).le) S
    _ ≤ _ := hKP _ _ (fun q hq => by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
      exact ((fromRel_compl_adj (fun x y : P × Fin N => hs x.1 y.1) p r).mp
        (hS r hr)).2)

theorem focus_bound_copies {N : ℕ} (hN : 0 < N) (hκ : ∀ p, 0 ≤ κ p)
    (focus : P → Prop) {C : ℝ}
    (hC : ∀ S : Finset P, ∑ p ∈ S, (if focus p then κ p * Real.exp (a p) else 0) ≤ C)
    (S : Finset (P × Fin N)) :
    (∑ q ∈ S, if focus q.1 then κ q.1 / N * Real.exp (a q.1) else 0) ≤ C := by
  let w := fun p => if focus p then κ p * Real.exp (a p) else 0
  have hw (p : P) : 0 ≤ w p := by
    unfold w
    split
    · exact mul_nonneg (hκ p) (Real.exp_pos _).le
    · rfl
  calc
    _ = ∑ q ∈ S, w q.1 / N := sum_congr rfl (fun q _ => by
      unfold w
      split <;> ring)
    _ ≤ ∑ p ∈ S.image Prod.fst, w p := sum_copies_le hN w hw S
    _ ≤ C := hC _

private def coloured {N : ℕ} (c : Tuple P) (f : Fin (c.1 + 1) ↪ Fin N) :
    Fin (c.1 + 1) ↪ P × Fin N :=
  ⟨fun i => (c.2 i, f i), fun _ _ h => f.injective (congrArg Prod.snd h)⟩

private def labelSet {N : ℕ} (c : Tuple P) (f : Fin (c.1 + 1) ↪ Fin N) :
    Finset (P × Fin N) := univ.map (coloured c f)

private theorem labelSet_card {N : ℕ} (c : Tuple P) (f : Fin (c.1 + 1) ↪ Fin N) :
    (labelSet c f).card = c.1 + 1 := by simp [labelSet]

private def labelEquiv {N : ℕ} (c : Tuple P) (f : Fin (c.1 + 1) ↪ Fin N) :
    Fin (c.1 + 1) ≃ (labelSet c f : Set (P × Fin N)) :=
  Equiv.ofBijective
    (fun i => ⟨coloured c f i, mem_map_of_mem _ (mem_univ _)⟩)
    ⟨fun _ _ h => (coloured c f).injective (congrArg Subtype.val h), fun q => by
      obtain ⟨i, _, hi⟩ := mem_map.mp q.property
      exact ⟨i, Subtype.ext hi⟩⟩

private theorem labelEquiv_apply {N : ℕ} (c : Tuple P) (f : Fin (c.1 + 1) ↪ Fin N)
    (i : Fin (c.1 + 1)) : (labelEquiv c f i).val = (c.2 i, f i) := rfl

private theorem count_labelSet {N : ℕ}
    (hs : ∀ x y, compatible x y ↔ compatible y x)
    (c : Tuple P) (f : Fin (c.1 + 1) ↪ Fin N) :
    spanningTreeCount ((fromRel (fun p q : P × Fin N => ¬ compatible p.1 q.1)).induce
      (labelSet c f : Set (P × Fin N))) = spanningTreeCount (tupleAdj compatible c) := by
  let G := fromRel (fun p q : P × Fin N => ¬ compatible p.1 q.1)
  let e := labelEquiv c f
  let φ : tupleAdj compatible c ≃g G.induce (labelSet c f : Set (P × Fin N)) :=
    ⟨e, fun {i j} => by
      change G.Adj (e i).val (e j).val ↔ (tupleAdj compatible c).Adj i j
      rw [fromRel_compl_adj (fun (x y : P × Fin N) => hs x.1 y.1)]
      rw [tupleAdj, fromRel_compl_adj (fun i j => hs (c.2 i) (c.2 j))]
      simp only [e, labelEquiv_apply]
      exact and_congr_left (fun _ => ⟨fun hn h => hn (congrArg (fun i => (c.2 i, f i)) h),
        fun hn h => hn (f.injective (congrArg Prod.snd h))⟩)⟩
  exact (spanningTreeCount_iso φ).symm

private theorem colour_weight {N : ℕ}
    (hs : ∀ x y, compatible x y ↔ compatible y x)
    (focus : P → Prop) (c : Tuple P) (f : Fin (c.1 + 1) ↪ Fin N) :
    setWeight (fromRel (fun p q : P × Fin N => ¬ compatible p.1 q.1))
      (fun p => κ p.1 / N) (focus ∘ Prod.fst) (labelSet c f) /
      ((labelSet c f).card.factorial : ℝ) =
      tupleWeight compatible κ focus c / (N : ℝ) ^ (c.1 + 1) := by
  have hfocus : (∃ q ∈ labelSet c f, (focus ∘ Prod.fst) q) ↔ ∃ i, focus (c.2 i) := by
    constructor
    · rintro ⟨q, hq, hf⟩
      obtain ⟨i, _, rfl⟩ := mem_map.mp hq
      exact ⟨i, hf⟩
    · rintro ⟨i, hi⟩
      exact ⟨coloured c f i, mem_map_of_mem _ (mem_univ _), hi⟩
  unfold setWeight tupleWeight
  rw [labelSet_card, count_labelSet hs]
  by_cases h : ∃ i, focus (c.2 i)
  · rw [ite_eq_left (hfocus.mpr h), ite_eq_left h]
    rw [labelSet, prod_map]
    change ((spanningTreeCount (tupleAdj compatible c) : ℝ) *
      ∏ i : Fin (c.1 + 1), κ (c.2 i) / N) / ((c.1 + 1).factorial : ℝ) = _
    rw [prod_div_distrib]
    simp only [prod_const, card_univ, Fintype.card_fin]
    unfold factorialWeight tupleProduct
    ring
  · rw [ite_eq_right (fun h' => h (hfocus.mp h')), ite_eq_right h, zero_div, zero_div]

private abbrev Colourings (S : Finset (Tuple P)) (N : ℕ) :=
  Σ c : S, Fin (c.val.1 + 1) ↪ Fin N

private def colourSet {S : Finset (Tuple P)} {N : ℕ} (i : Colourings S N) :
    Finset (P × Fin N) := labelSet i.1.val i.2

private theorem colourSet_card {S : Finset (Tuple P)} {N : ℕ} (i : Colourings S N) :
    (colourSet i).card = i.1.val.1 + 1 := labelSet_card _ _

private theorem colour_fiber_card (S : Finset (Tuple P)) (N : ℕ) (D : Finset (P × Fin N)) :
    ((univ : Finset (Colourings S N)).filter (fun i => colourSet i = D)).card ≤
      D.card.factorial := by
  let F := (univ : Finset (Colourings S N)).filter (fun i => colourSet i = D)
  have hset (i : F) : colourSet i.val = D := (mem_filter.mp i.property).2
  have hsize (i : F) : D.card = i.val.1.val.1 + 1 := (hset i).symm ▸
    (show (colourSet i.val).card = i.val.1.val.1 + 1 from colourSet_card _)
  let enc (i : F) : Fin D.card ↪ (D : Set (P × Fin N)) :=
    ⟨fun j => ⟨coloured i.val.1.val i.val.2 (Fin.cast (hsize i) j), by
      have hm : coloured i.val.1.val i.val.2 (Fin.cast (hsize i) j) ∈ colourSet i.val :=
        mem_map_of_mem _ (mem_univ _)
      exact Eq.mp (congrArg (fun s : Finset (P × Fin N) =>
        coloured i.val.1.val i.val.2 (Fin.cast (hsize i) j) ∈ s) (hset i)) hm⟩,
      fun _ _ h => Fin.cast_injective _ ((coloured i.val.1.val i.val.2).injective
        (congrArg Subtype.val h))⟩
  have hinj : Function.Injective enc := by
    rintro ⟨⟨⟨⟨n, x⟩, hx⟩, f⟩, hf⟩ ⟨⟨⟨⟨m, y⟩, hy⟩, g⟩, hg⟩ he
    have hn : n = m := Nat.succ.inj ((hsize ⟨⟨⟨⟨n, x⟩, hx⟩, f⟩, hf⟩).symm.trans
      (hsize ⟨⟨⟨⟨m, y⟩, hy⟩, g⟩, hg⟩))
    subst m
    have hxy (j : Fin (n + 1)) : (x j, f j) = (y j, g j) := by
      let j' := Fin.cast (hsize ⟨⟨⟨⟨n, x⟩, hx⟩, f⟩, hf⟩).symm j
      exact congrArg (fun (e : Fin D.card ↪ (D : Set (P × Fin N))) => (e j').val) he
    have hfg : f = g := Function.Embedding.ext (fun j => congrArg Prod.snd (hxy j))
    have hxy' : x = y := funext (fun j => congrArg Prod.fst (hxy j))
    subst y
    subst g
    rfl
  have hc := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_fin] at hc
  have hD : Fintype.card (D : Set (P × Fin N)) = D.card := Fintype.card_coe D
  rw [hD, Nat.descFactorial_self] at hc
  exact hc

private theorem sum_colourings_le {S : Finset (Tuple P)} {N : ℕ}
    (w : Finset (P × Fin N) → ℝ) (hw : ∀ D, 0 ≤ w D) :
    (∑ i : Colourings S N, w (colourSet i) / ((colourSet i).card.factorial : ℝ)) ≤
      ∑ D ∈ (univ : Finset (Colourings S N)).image colourSet, w D := by
  rw [← sum_fiberwise_of_maps_to
    (fun _ h => mem_image_of_mem colourSet h)]
  refine sum_le_sum (fun D _ => ?_)
  let F := (univ : Finset (Colourings S N)).filter (fun i => colourSet i = D)
  trans ∑ _i ∈ F, w D / (D.card.factorial : ℝ)
  · exact le_of_eq (sum_congr rfl (fun _ hi => by rw [(mem_filter.mp hi).2]))
  · rw [sum_const, nsmul_eq_mul, ← mul_div_assoc,
      div_le_iff₀ (Nat.cast_pos.mpr D.card.factorial_pos)]
    calc
      _ ≤ (D.card.factorial : ℝ) * w D :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (colour_fiber_card S N D)) (hw D)
      _ = _ := mul_comm _ _

theorem colour_sum_bound {N : ℕ} (hN : 0 < N)
    (hs : ∀ x y, compatible x y ↔ compatible y x) (hκ : ∀ p, 0 ≤ κ p)
    (hKP : ∀ p (S : Finset P), (∀ q ∈ S, ¬ compatible p q) →
      ∑ q ∈ S, κ q * Real.exp (a q) ≤ a p)
    (focus : P → Prop) {C : ℝ}
    (hC : ∀ S : Finset P, ∑ p ∈ S, (if focus p then κ p * Real.exp (a p) else 0) ≤ C)
    (S : Finset (Tuple P)) :
    (∑ c ∈ S, tupleWeight compatible κ focus c *
      ((N.descFactorial (c.1 + 1) : ℝ) / (N : ℝ) ^ (c.1 + 1))) ≤ C := by
  let G := fromRel (fun p q : P × Fin N => ¬ compatible p.1 q.1)
  let w := setWeight G (fun p => κ p.1 / N) (focus ∘ Prod.fst)
  have hκ' (p : P × Fin N) : 0 ≤ κ p.1 / (N : ℝ) :=
    div_nonneg (hκ p.1) (Nat.cast_nonneg _)
  have hsum : (∑ i : Colourings S N, w (colourSet i) / ((colourSet i).card.factorial : ℝ)) =
      ∑ c ∈ S, tupleWeight compatible κ focus c *
        ((N.descFactorial (c.1 + 1) : ℝ) / (N : ℝ) ^ (c.1 + 1)) := by
    rw [Fintype.sum_sigma]
    simp_rw [show ∀ (c : S) (f : Fin (c.val.1 + 1) ↪ Fin N),
      w (colourSet ⟨c, f⟩) / ((colourSet ⟨c, f⟩).card.factorial : ℝ) =
      tupleWeight compatible κ focus c.val / (N : ℝ) ^ (c.val.1 + 1) from
      fun c f => colour_weight hs focus c.val f]
    simp only [sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul]
    rw [univ_eq_attach, ← sum_attach S]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [← hsum]
  exact (sum_colourings_le w (setWeight_nonneg G hκ' _)).trans
    (set_sum_bound hκ' (finiteTest_copies hN hs hκ hKP) (focus ∘ Prod.fst) C
      (focus_bound_copies hN hκ focus hC) _)

end SigmaModel.Bg.Polymer.Joining
