module

public import Phi44Eps.Statements.S6.ColourStatements
import Phi44Eps.Proofs.S6.Switching.SwitchingLemma
import Phi44Eps.Proofs.S6.Squares.Proof
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Four colours

In Step 1 of Lemma 6.5 (paper, lines 1270–1274), merge the two active
colours and apply the switching lemma within each resulting fibre.
Cluster parity counts the four marked indices, including repetitions.
-/

open Finset
open scoped symmDiff

namespace Phi44Eps.Proofs
namespace FourColourCount

variable {V : Type} [Fintype V]

private theorem mem_cluster {m : Current V} {u v : V} : v ∈ m.cluster u ↔ m.graph.Reachable u v := by
  simp [Current.cluster]

private theorem mem_cluster_comm {m : Current V} {u v : V} : v ∈ m.cluster u ↔ u ∈ m.cluster v := by
  rw [mem_cluster, mem_cluster, SimpleGraph.reachable_comm]

private theorem mem_cluster_trans {m : Current V} {u v w : V} (h : v ∈ m.cluster u) (h' : w ∈ m.cluster v) : w ∈ m.cluster u :=
  mem_cluster.2 ((mem_cluster.1 h).trans (mem_cluster.1 h'))

variable [DecidableEq V]

private theorem mem_sources_iff (k : Current V) (x : V) : x ∈ k.sources ↔ (k.degree x : ZMod 2) = 1 := by
  rw [Current.sources, mem_filter, ZMod.natCast_eq_one_iff_odd]
  simp only [mem_univ, true_and]

private theorem cast_degree (k : Current V) (x : V) : (k.degree x : ZMod 2) = if x ∈ k.sources then 1 else 0 := by
  simp only [mem_sources_iff]
  generalize (k.degree x : ZMod 2) = p
  revert p
  decide

private theorem degree_add (k k' : Current V) (x : V) : (k + k').degree x = k.degree x + k'.degree x := by
  simp only [Current.degree, ← sum_add_distrib, Pi.add_apply]
  exact sum_congr rfl fun e _ => by split_ifs <;> rfl

private theorem sources_add (k k' : Current V) : (k + k').sources = k.sources ∆ k'.sources := by
  ext x
  rw [mem_symmDiff, mem_sources_iff, mem_sources_iff, mem_sources_iff, degree_add, Nat.cast_add]
  generalize (k.degree x : ZMod 2) = p
  generalize (k'.degree x : ZMod 2) = q
  revert p q
  decide

/-- The handshake lemma on a set of sites that no edge leaves. -/
private theorem sum_degree_eq_zero (m : Current V) (C : Finset V) (hC : ∀ a b, m.graph.Adj a b → a ∈ C → b ∈ C) :
    ∑ x ∈ C, (m.degree x : ZMod 2) = 0 := by
  simp only [Current.degree, Nat.cast_sum]
  rw [sum_comm]
  refine sum_eq_zero fun ⟨e, he⟩ _ => ?_
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => he (Sym2.mk_isDiag_iff.2 h)
    obtain h0 | hpos := Nat.eq_zero_or_pos (m ⟨s(a, b), he⟩)
    · simp [h0]
    have h1 : m.graph.Adj a b := ⟨he, hpos⟩
    have hiff : a ∈ C ↔ b ∈ C := ⟨hC a b h1, hC b a h1.symm⟩
    simp only [Sym2.mem_iff, Nat.cast_ite, Nat.cast_zero, ← sum_filter, sum_const]
    by_cases ha : a ∈ C
    · have hf : ({x ∈ C | x = a ∨ x = b} : Finset V) = {a, b} := by
        ext x
        simp only [mem_filter, mem_insert, mem_singleton]
        exact ⟨And.right, fun h => ⟨h.elim (fun h => h ▸ ha) (fun h => h ▸ hiff.1 ha), h⟩⟩
      rw [hf, card_pair hab, two_nsmul]
      exact CharTwo.add_self_eq_zero _
    · have hf : ({x ∈ C | x = a ∨ x = b} : Finset V) = ∅ := by
        refine filter_eq_empty_iff.2 fun x hx h => ?_
        exact h.elim (fun h => ha (h ▸ hx)) fun h => ha (hiff.2 (h ▸ hx))
      rw [hf, card_empty, zero_nsmul]

private theorem cast_oddSites {ι : Type*} [Fintype ι] (x : ι → V) (v : V) :
    (if v ∈ oddSites x then (1 : ZMod 2) else 0) = ∑ i, if x i = v then 1 else 0 := by
  have h : v ∈ oddSites x ↔ ((#{i | x i = v} : ℕ) : ZMod 2) = 1 := by
    rw [oddSites, mem_filter, ZMod.natCast_eq_one_iff_odd]
    simp only [mem_univ, true_and]
  rw [← natCast_card_filter]
  simp only [h]
  generalize ((#{i | x i = v} : ℕ) : ZMod 2) = p
  revert p
  decide

/-- **Every cluster contains an even number of the sources.** -/
private theorem sum_mem_cluster (m : Current V) {ι : Type*} [Fintype ι] {x : ι → V} (h : m.sources = oddSites x) (y : V) :
    ∑ i, (if x i ∈ m.cluster y then (1 : ZMod 2) else 0) = 0 := by
  refine Eq.trans ?_ (sum_degree_eq_zero m (m.cluster y) fun a b hab ha => mem_cluster.2 ((mem_cluster.1 ha).trans hab.reachable))
  simp only [cast_degree, h, cast_oddSites]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) sum_comm
  rw [sum_ite_eq]

private theorem mem_cluster_of_sources {m : Current V} {u v : V} (h : m.sources = oddSites ![u, v]) : v ∈ m.cluster u := by
  have h' := sum_mem_cluster m h u
  by_contra hv
  simp only [Fin.sum_univ_two, Matrix.cons_val, m.self_mem_cluster, hv, ite_true, ite_false] at h'
  revert h'
  decide

private theorem four_identity (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] (h : (1 : ZMod 2) + (if p then 1 else 0) + (if q then 1 else 0) +
    (if r then 1 else 0) = 0) : (p ∧ q ∧ r) ∨ (p ∧ ¬ q ∧ ¬ r) ∨ (¬ p ∧ q ∧ ¬ r) ∨ (¬ p ∧ ¬ q ∧ r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp only [hp, hq, hr, ite_true, ite_false] at h ⊢ <;> revert h <;> decide

/-- Four sources are in one cluster, or in two clusters with two of them in each. -/
private theorem four_sources {m : Current V} {u v w z : V} (h : m.sources = oddSites ![u, v, w, z]) :
    (v ∈ m.cluster u ∧ w ∈ m.cluster u ∧ z ∈ m.cluster u) ∨ (v ∈ m.cluster u ∧ w ∉ m.cluster u ∧ z ∉ m.cluster u ∧ z ∈ m.cluster w) ∨
      (v ∉ m.cluster u ∧ w ∈ m.cluster u ∧ z ∉ m.cluster u ∧ z ∈ m.cluster v) ∨
      (v ∉ m.cluster u ∧ w ∉ m.cluster u ∧ z ∈ m.cluster u ∧ w ∈ m.cluster v) := by
  have hu := sum_mem_cluster m h u
  have hv := sum_mem_cluster m h v
  have hw := sum_mem_cluster m h w
  simp only [Fin.sum_univ_four, Matrix.cons_val, m.self_mem_cluster, ite_true] at hu hv hw
  rcases four_identity _ _ _ hu with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · exact .inl ⟨h₁, h₂, h₃⟩
  · refine .inr (.inl ⟨h₁, h₂, h₃, ?_⟩)
    have a : u ∉ m.cluster w := fun h => h₂ (mem_cluster_comm.1 h)
    have b : v ∉ m.cluster w := fun h => h₂ (mem_cluster_trans h₁ (mem_cluster_comm.1 h))
    by_contra hc
    simp [a, b, hc] at hw
  · refine .inr (.inr (.inl ⟨h₁, h₂, h₃, ?_⟩))
    have a : u ∉ m.cluster v := fun h => h₁ (mem_cluster_comm.1 h)
    have b : w ∉ m.cluster v := fun h => h₁ (mem_cluster_trans h₂ (mem_cluster_comm.1 h))
    by_contra hc
    simp [a, b, hc] at hv
  · refine .inr (.inr (.inr ⟨h₁, h₂, h₃, ?_⟩))
    have a : u ∉ m.cluster v := fun h => h₁ (mem_cluster_comm.1 h)
    have b : z ∉ m.cluster v := fun h => h₁ (mem_cluster_trans h₃ (mem_cluster_comm.1 h))
    by_contra hc
    simp [a, b, hc] at hv

/-- The parity of marked indices in a cluster equals the parity of the odd sites there. -/
private theorem cast_inter_oddSites {ι : Type*} [Fintype ι] (v : ι → V) (C : Finset V) :
    (#(C ∩ oddSites v) : ZMod 2) = ∑ i, if v i ∈ C then 1 else 0 := by
  rw [← filter_mem_eq_inter, natCast_card_filter]
  simp only [cast_oddSites, sum_comm (s := C), sum_ite_eq]

/-- The sites `w` and `w'` of one cluster may be added to the sources by the switching lemma. -/
private theorem evenOnClusters_pair {m : Current V} {w w' : V} (h : w' ∈ m.cluster w) :
    m.EvenOnClusters (oddSites ![w, w']) := fun x => by
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [cast_inter_oddSites, Fin.sum_univ_two]
  have hmem : w ∈ m.cluster x ↔ w' ∈ m.cluster x :=
    ⟨fun hw => mem_cluster_trans hw h, fun hw' => mem_cluster_trans hw' (mem_cluster_comm.mp h)⟩
  simp only [Matrix.cons_val, ← hmem]
  by_cases hx : w ∈ m.cluster x
  · simpa only [hx, ite_true] using CharTwo.add_self_eq_zero (1 : ZMod 2)
  · simp [hx]

private theorem oddSites_symmDiff {a b c d : V} : oddSites ![a, b] ∆ oddSites ![c, d] = oddSites ![a, b, c, d] := by
  ext v
  have h₁ : _ = (if a = v then (1 : ZMod 2) else 0) + if b = v then 1 else 0 := (cast_oddSites ![a, b] v).trans (Fin.sum_univ_two _)
  have h₂ : _ = (if c = v then (1 : ZMod 2) else 0) + if d = v then 1 else 0 := (cast_oddSites ![c, d] v).trans (Fin.sum_univ_two _)
  have h₃ : _ = (if a = v then (1 : ZMod 2) else 0) + (if b = v then 1 else 0) + (if c = v then 1 else 0) + if d = v then 1 else 0 :=
    (cast_oddSites ![a, b, c, d] v).trans (Fin.sum_univ_four _)
  rw [add_assoc, ← h₁, ← h₂] at h₃
  rw [mem_symmDiff]
  by_cases h : v ∈ oddSites ![a, b] <;> by_cases h' : v ∈ oddSites ![c, d] <;> by_cases h'' : v ∈ oddSites ![a, b, c, d] <;>
    simp only [h, h', h'', ite_true, ite_false] at h₃ ⊢ <;> revert h₃ <;> decide

section Fibres

variable {k : Current V} {r s : Fin 4}

private abbrev Mask (k : Current V) (s : Fin 4) :=
  {d : Colouring k (Fin 4) // ∀ e i, d e i ≠ s}

private def merge (hrs : r ≠ s) (c : Colouring k (Fin 4)) : Mask k s :=
  ⟨fun e i => if c e i = s then r else c e i, fun e i => by
    change (if c e i = s then r else c e i) ≠ s
    split_ifs <;> assumption⟩

private noncomputable def activeIndex (d : Mask k s) (e : Bond V) :
    {i : Fin (k e) // d.val e i = r} ≃ Fin (d.val.current r e) :=
  Fintype.equivFinOfCardEq (Fintype.card_subtype _)

private noncomputable def fill (d : Mask k s) (b : Colouring (d.val.current r) (Fin 2)) :
    Colouring k (Fin 4) := fun e i =>
  if hi : d.val e i = r then
    if b e (activeIndex d e ⟨i, hi⟩) = 0 then r else s
  else d.val e i

omit [Fintype V] [DecidableEq V] in
private theorem merge_fill (hrs : r ≠ s) (d : Mask k s) (b : Colouring (d.val.current r) (Fin 2)) :
    merge hrs (fill d b) = d := by
  apply Subtype.ext
  funext e i
  by_cases hi : d.val e i = r
  · by_cases hb : b e (activeIndex d e ⟨i, hi⟩) = 0 <;> simp [merge, fill, hi, hb, hrs]
  · simp [merge, fill, hi, d.property e i]

private noncomputable def restrict (hrs : r ≠ s) (c : Colouring k (Fin 4)) :
    Colouring ((merge hrs c).val.current r) (Fin 2) := fun e j =>
  if c e ((activeIndex (merge hrs c) e).symm j).val = s then 1 else 0

omit [Fintype V] [DecidableEq V] in
private theorem fill_restrict (hrs : r ≠ s) (c : Colouring k (Fin 4)) :
    fill (merge hrs c) (restrict hrs c) = c := by
  funext e i
  by_cases hi : (merge hrs c).val e i = r
  · simp only [fill, dite_eq_left hi, restrict, Equiv.symm_apply_apply]
    by_cases hc : c e i = s
    · simp [hc]
    · have hcr : c e i = r := by simpa [merge, hc] using hi
      simp [hcr, hrs]
  · have hc : c e i ≠ s := fun h => hi (by simp [merge, h])
    rw [fill, dite_eq_right hi]
    simp [merge, hc]

omit [Fintype V] [DecidableEq V] in
private theorem fill_injective (hrs : r ≠ s) (d : Mask k s) :
    Function.Injective (fill (r := r) d) := by
  intro b b' h
  funext e j
  let i := (activeIndex (r := r) d e).symm j
  have he := congrFun (congrFun h e) i.val
  have hj : activeIndex (r := r) d e i = j := Equiv.apply_symm_apply _ _
  simp only [fill, dite_eq_left i.property, hj] at he
  by_cases hb : b e j = 0 <;> by_cases hb' : b' e j = 0 <;>
    simp [hb, hb', hrs, Ne.symm hrs] at he ⊢
  omega

omit [Fintype V] [DecidableEq V] in
private theorem fill_current_active (hrs : r ≠ s) (d : Mask k s)
    (b : Colouring (d.val.current r) (Fin 2)) (j : Fin 2) :
    (fill d b).current (if j = 0 then r else s) = b.current j := by
  classical
  funext e
  have h (i : Fin (k e)) :
      fill d b e i = (if j = 0 then r else s) ↔
        ∃ hi : d.val e i = r, b e (activeIndex d e ⟨i, hi⟩) = j := by
    by_cases hi : d.val e i = r
    · rw [fill, dite_eq_left hi]
      let z := b e (activeIndex d e ⟨i, hi⟩)
      change ((if z = 0 then r else s) = (if j = 0 then r else s)) ↔ ∃ _ : d.val e i = r, z = j
      simp only [hi, exists_const]
      by_cases hj : j = 0 <;> by_cases hz : z = 0 <;> simp [hj, hz, hrs, Ne.symm hrs] <;> omega
    · by_cases hj : j = 0 <;> simp [fill, hi, hj, d.property e i]
  change #{i : Fin (k e) | fill d b e i = (if j = 0 then r else s)} =
    #{i : Fin (d.val.current r e) | b e i = j}
  simp only [h]
  refine card_bij' (fun i hi => activeIndex d e ⟨i, ((mem_filter.mp hi).2).choose⟩)
    (fun j _ => ((activeIndex d e).symm j).val) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hi).2).choose_spec⟩
  · intro j hj
    refine mem_filter.mpr ⟨mem_univ _, ⟨((activeIndex d e).symm j).property, ?_⟩⟩
    exact (congrArg (b e) (Equiv.apply_symm_apply (activeIndex d e) j)).trans (mem_filter.mp hj).2
  · intro i hi
    simp
  · intro j _
    exact Equiv.apply_symm_apply _ _

omit [Fintype V] [DecidableEq V] in
private theorem fill_current_other (d : Mask k s) (b : Colouring (d.val.current r) (Fin 2))
    {t : Fin 4} (htr : t ≠ r) (hts : t ≠ s) :
    (fill d b).current t = d.val.current t := by
  funext e
  change #{i : Fin (k e) | fill d b e i = t} = #{i : Fin (k e) | d.val e i = t}
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  by_cases hi : d.val e i = r
  · rw [fill, dite_eq_left hi, hi]
    split_ifs <;> simp [htr.symm, hts.symm]
  · rw [fill, dite_eq_right hi]

open Classical in
private theorem count_by_mask (hrs : r ≠ s) (P : Colouring k (Fin 4) → Prop) [DecidablePred P] :
    #{c | P c} = ∑ d : Mask k s, #{b : Colouring (d.val.current r) (Fin 2) | P (fill d b)} := by
  classical
  rw [card_eq_sum_card_fiberwise (f := merge hrs) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun d _ => ?_
  symm
  refine card_bij (fun b _ => fill d b) ?_ ?_ ?_
  · intro b hb
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, merge_fill hrs d b⟩
  · intro b _ b' _ he
    exact fill_injective hrs d he
  · intro c hc
    have hp : P c := (mem_filter.mp (mem_filter.mp hc).1).2
    have hd := (mem_filter.mp hc).2
    subst d
    refine ⟨restrict hrs c, mem_filter.mpr ⟨mem_univ _, ?_⟩, fill_restrict hrs c⟩
    rwa [fill_restrict]

end Fibres

omit [Fintype V] [DecidableEq V] in
private theorem split_sum {m : Current V} (b : Colouring m (Fin 2)) :
    b.current 0 + b.current 1 = m := by
  funext e
  exact (Fin.sum_univ_two _).symm.trans (b.sum_current e)

open Classical in
private noncomputable def pairCard (m : Current V) (A B : Finset V) : ℕ :=
  #{b : Colouring m (Fin 2) | (b.current 0).sources = A ∧ (b.current 1).sources = B}

private theorem pairCard_switch {m : Current V} (A B S : Finset V)
    (hS : m.EvenOnClusters S) :
    pairCard m A B = pairCard m (A ∆ S) (B ∆ S) := by
  classical
  let J : Matrix V V ℝ := fun _ _ => 1
  have hJ : J.IsSymm := by ext a b; rfl
  -- For these couplings the weight is the inverse product of the edge factorials.
  have hpos : 0 < m.weight J := by
    refine prod_pos fun ⟨e, he⟩ _ => ?_
    induction e using Sym2.ind with
    | _ a b =>
      rw [bondCoupling_mk hJ he]
      exact div_pos (pow_pos zero_lt_one _) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hweight (A B : Finset V) :
      (∑ l ∈ Iic m, if l.sources = A ∧ (m - l).sources = B
        then l.weight J * (m - l).weight J else 0) = m.weight J * (pairCard m A B : ℝ) := by
    have h := sum_weight_mul_weight J m (fun l l' => if l.sources = A ∧ l'.sources = B then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [h, pairCard, natCast_card_filter]
  have h := switchingLemma V J hJ m A B S hS
  rw [hweight, hweight, mul_right_inj' hpos.ne'] at h
  exact Nat.cast_injective h

private theorem card_zero_of_sources_ne {m : Current V} {A B : Finset V}
    (h : m.sources ≠ A ∆ B) : pairCard m A B = 0 := by
  rw [pairCard, card_eq_zero, filter_eq_empty_iff]
  rintro b _ ⟨ha, hb⟩
  apply h
  rw [← split_sum b, sources_add, ha, hb]

private theorem pairCard_pairing (m : Current V) (u v w z : V) :
    pairCard m (oddSites ![u, v]) (oddSites ![w, z]) =
      if v ∈ m.cluster u ∧ z ∈ m.cluster w
        then pairCard m (oddSites ![u, v, w, z]) ∅ else 0 := by
  classical
  by_cases hc : v ∈ m.cluster u ∧ z ∈ m.cluster w
  · rw [ite_eq_left hc, pairCard_switch _ _ _ (evenOnClusters_pair hc.2),
      oddSites_symmDiff, symmDiff_self, bot_eq_empty]
  · rw [ite_eq_right hc, pairCard, card_eq_zero, filter_eq_empty_iff]
    rintro b _ ⟨ha, hb⟩
    apply hc
    constructor
    · refine mem_cluster.mpr ((mem_cluster.mp (mem_cluster_of_sources ha)).mono ?_)
      rintro x y ⟨h, hxy⟩
      exact ⟨h, (Nat.add_pos_left hxy _).trans_eq (congrFun (split_sum b) _)⟩
    · refine mem_cluster.mpr ((mem_cluster.mp (mem_cluster_of_sources hb)).mono ?_)
      rintro x y ⟨h, hxy⟩
      exact ⟨h, (Nat.add_pos_right _ hxy).trans_eq (congrFun (split_sum b) _)⟩

private abbrev prescribed (v : Fin 4 → V) (p : Fin 4 → Fin 4) (t : Fin 4) : Finset V :=
  oddSites (fun i : {i // p i = t} => v i)

private theorem cast_prescribed (v : Fin 4 → V) (p : Fin 4 → Fin 4) (t : Fin 4) (x : V) :
    (if x ∈ prescribed v p t then (1 : ZMod 2) else 0) =
      ∑ i, if p i = t ∧ v i = x then 1 else 0 := by
  rw [cast_oddSites, ← sum_subtype ({i : Fin 4 | p i = t}) (fun i => mem_filter_univ i)
    (fun i => if v i = x then (1 : ZMod 2) else 0), sum_filter]
  exact sum_congr rfl fun i _ => by by_cases hi : p i = t <;> simp [hi]

omit [Fintype V] in
private theorem eq_of_cast_mem {A B : Finset V}
    (h : ∀ x, (if x ∈ A then (1 : ZMod 2) else 0) = if x ∈ B then 1 else 0) : A = B := by
  ext x
  have hx := h x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb] at hx ⊢

private theorem prescribed_other (v : Fin 4 → V) {p : Fin 4 → Fin 4} {r s t : Fin 4}
    (hp : ∀ i, p i = r ∨ p i = s) (htr : t ≠ r) (hts : t ≠ s) :
    prescribed v p t = ∅ := by
  apply eq_of_cast_mem
  intro x
  rw [cast_prescribed]
  simp only [notMem_empty, ite_false]
  exact sum_eq_zero fun i _ => by
    rcases hp i with hi | hi
    · simp [hi, htr.symm]
    · simp [hi, hts.symm]

section Regroup

variable {k : Current V} {r s : Fin 4}

private def noOtherSources (d : Mask k s) (r : Fin 4) : Prop :=
  ∀ t, t ≠ r → t ≠ s → (d.val.current t).sources = ∅

open Classical in
private theorem count_prescribed (hrs : r ≠ s) (v : Fin 4 → V) (p : Fin 4 → Fin 4)
    (hp : ∀ i, p i = r ∨ p i = s) (Q : Current V → Prop) :
    #{c : Colouring k (Fin 4) | c.HasSources v p ∧ Q (c.current r + c.current s)} =
      ∑ d : Mask k s, if noOtherSources d r ∧ Q (d.val.current r)
        then pairCard (d.val.current r) (prescribed v p r) (prescribed v p s) else 0 := by
  rw [count_by_mask hrs (fun c => c.HasSources v p ∧ Q (c.current r + c.current s))]
  refine sum_congr rfl fun d _ => ?_
  have h (b : Colouring (d.val.current r) (Fin 2)) :
      (fill d b).HasSources v p ∧ Q ((fill d b).current r + (fill d b).current s) ↔
        ((b.current 0).sources = prescribed v p r ∧ (b.current 1).sources = prescribed v p s) ∧
          (noOtherSources d r ∧ Q (d.val.current r)) := by
    have hr : (fill d b).current r = b.current 0 := fill_current_active hrs d b 0
    have hs : (fill d b).current s = b.current 1 := fill_current_active hrs d b 1
    rw [hr, hs, split_sum]
    suffices (fill d b).HasSources v p ↔
        ((b.current 0).sources = prescribed v p r ∧ (b.current 1).sources = prescribed v p s) ∧
          noOtherSources d r by
      rw [this, and_assoc]
    constructor
    · intro hc
      refine ⟨⟨(congrArg Current.sources hr).symm.trans (hc r),
        (congrArg Current.sources hs).symm.trans (hc s)⟩, ?_⟩
      intro t htr hts
      have ht : ((fill d b).current t).sources = prescribed v p t := hc t
      rwa [fill_current_other d b htr hts, prescribed_other v hp htr hts] at ht
    · rintro ⟨⟨ha, hb⟩, ho⟩ t
      change ((fill d b).current t).sources = prescribed v p t
      by_cases htr : t = r
      · simpa only [htr, hr] using ha
      · by_cases hts : t = s
        · simpa only [hts, hs] using hb
        · rw [fill_current_other d b htr hts, prescribed_other v hp htr hts]
          exact ho t htr hts
  simp only [h, pairCard]
  split_ifs with hd
  · simp [hd]
  · simp [hd]

end Regroup

private def pattern (r s : Fin 4) (j : Fin 3) : Fin 4 → Fin 4 :=
  ![![r, r, s, s], ![r, s, r, s], ![r, s, s, r]] j

private def order (j : Fin 3) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 1, 2]] j

private theorem pattern_colours (r s : Fin 4) (j : Fin 3) (i : Fin 4) :
    pattern r s j i = r ∨ pattern r s j i = s := by
  fin_cases j <;> fin_cases i <;> simp [pattern]

private theorem pattern_sources (v : Fin 4 → V) {r s : Fin 4} (hrs : r ≠ s) (j : Fin 3) :
    prescribed v (pattern r s j) r = oddSites ![v (order j 0), v (order j 1)] ∧
    prescribed v (pattern r s j) s = oddSites ![v (order j 2), v (order j 3)] := by
  constructor <;> apply eq_of_cast_mem <;> intro x <;> rw [cast_prescribed, cast_oddSites] <;>
    simp only [Fin.sum_univ_four, Fin.sum_univ_two] <;> fin_cases j <;>
    simp [pattern, order, hrs, hrs.symm]

private abbrev marked (v : Fin 4 → V) := oddSites ![v 0, v 1, v 2, v 3]

private theorem marked_order (v : Fin 4 → V) (j : Fin 3) :
    oddSites ![v (order j 0), v (order j 1), v (order j 2), v (order j 3)] = marked v := by
  apply eq_of_cast_mem
  intro x
  simp only [cast_oddSites, Fin.sum_univ_four]
  fin_cases j <;> simp [order] <;> ac_rfl

private theorem all_one_colour (v : Fin 4 → V) {r s : Fin 4} (hrs : r ≠ s) :
    prescribed v ![r, r, r, r] r = marked v ∧ prescribed v ![r, r, r, r] s = ∅ := by
  constructor <;> apply eq_of_cast_mem <;> intro x
  · rw [cast_prescribed, cast_oddSites]
    have hp (i : Fin 4) : ![r, r, r, r] i = r := by fin_cases i <;> rfl
    have hv (i : Fin 4) : ![v 0, v 1, v 2, v 3] i = v i := by fin_cases i <;> rfl
    refine sum_congr rfl fun i _ => ?_
    by_cases hx : v i = x <;> simp [hp, hv, hx]
  · rw [cast_prescribed]
    simp only [Fin.sum_univ_four, Matrix.cons_val, hrs, false_and, ite_false, add_zero, notMem_empty]

private def fits (m : Current V) (v : Fin 4 → V) (j : Fin 3) : Prop :=
  v (order j 1) ∈ m.cluster (v (order j 0)) ∧ v (order j 3) ∈ m.cluster (v (order j 2))

private def joined (m : Current V) (v : Fin 4 → V) : Prop :=
  v 1 ∈ m.cluster (v 0) ∧ v 2 ∈ m.cluster (v 0) ∧ v 3 ∈ m.cluster (v 0)

omit [DecidableEq V] in
private theorem joined_iff (m : Current V) (v : Fin 4 → V) :
    joined m v ↔ ∀ i, v i ∈ m.cluster (v 0) := by
  refine ⟨fun h i => ?_, fun h => ⟨h 1, h 2, h 3⟩⟩
  fin_cases i
  · exact m.self_mem_cluster _
  · exact h.1
  · exact h.2.1
  · exact h.2.2

omit [DecidableEq V] in
private theorem fits_of_joined {m : Current V} {v : Fin 4 → V} (h : joined m v) (j : Fin 3) :
    fits m v j := by
  have hc := (joined_iff m v).mp h
  exact ⟨mem_cluster_trans (mem_cluster_comm.mp (hc _)) (hc _),
    mem_cluster_trans (mem_cluster_comm.mp (hc _)) (hc _)⟩

open Classical in
private theorem count_pairing_cases {m : Current V} {v : Fin 4 → V} (h : m.sources = marked v)
    (q : ℕ) :
    q + 2 * (if joined m v then q else 0) =
      (if fits m v 0 then q else 0) + (if fits m v 1 then q else 0) +
        (if fits m v 2 then q else 0) := by
  classical
  rcases four_sources h with hall | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
  · have hc : joined m v := hall
    simp only [hc, fits_of_joined hc, ite_true]
    omega
  all_goals simp [fits, order, joined, h₁, h₂, h₃, h₄]

section Counts

variable {k : Current V} {r s : Fin 4}

open Classical in
private noncomputable def base (v : Fin 4 → V) (d : Mask k s) (r : Fin 4) : ℕ :=
  if noOtherSources d r then pairCard (d.val.current r) (marked v) ∅ else 0

open Classical in
private theorem count_paired (hrs : r ≠ s) (v : Fin 4 → V) (j : Fin 3) (Q : Current V → Prop) :
    #{c : Colouring k (Fin 4) | c.HasSources v (pattern r s j) ∧ Q (c.current r + c.current s)} =
      ∑ d : Mask k s, if fits (d.val.current r) v j ∧ Q (d.val.current r) then base v d r else 0 := by
  rw [count_prescribed hrs v _ (pattern_colours r s j) Q]
  obtain ⟨hr, hs⟩ := pattern_sources v hrs j
  refine sum_congr rfl fun d _ => ?_
  rw [hr, hs, pairCard_pairing]
  simp only [marked_order, fits, base]
  by_cases hd : noOtherSources d r <;> by_cases hq : Q (d.val.current r) <;> simp [hd, hq]

private theorem count_base (hrs : r ≠ s) (v : Fin 4 → V) :
    colourCount k v ![r, r, r, r] = ∑ d : Mask k s, base v d r := by
  classical
  have h := count_prescribed (k := k) hrs v ![r, r, r, r]
    (fun i => Or.inl (by fin_cases i <;> rfl)) (fun _ => True)
  obtain ⟨hr, hs⟩ := all_one_colour v hrs
  simpa only [hr, hs, and_true, base, colourCount] using h

open Classical in
private theorem count_joined_paired (hrs : r ≠ s) (v : Fin 4 → V) (j : Fin 3) :
    #{c : Colouring k (Fin 4) | c.HasSources v (pattern r s j) ∧
        ∀ i, v i ∈ (c.current r + c.current s).cluster (v 0)} =
      ∑ d : Mask k s, if joined (d.val.current r) v then base v d r else 0 := by
  simpa only [← joined_iff, and_iff_right_of_imp (fun hc => fits_of_joined hc j)] using
    count_paired (k := k) hrs v j (fun m => ∀ i, v i ∈ m.cluster (v 0))

open Classical in
private theorem count_star (hrs : r ≠ s) (v : Fin 4 → V) :
    connectedColourCount k v r s =
      ∑ d : Mask k s, if joined (d.val.current r) v then base v d r else 0 := by
  classical
  refine Eq.trans ?_ (count_joined_paired (k := k) hrs v 0)
  rw [connectedColourCount]
  congr 1

open Classical in
private theorem count_pair (hrs : r ≠ s) (v : Fin 4 → V) (j : Fin 3) :
    colourCount k v (pattern r s j) =
      ∑ d : Mask k s, if fits (d.val.current r) v j then base v d r else 0 := by
  classical
  simpa only [and_true, colourCount] using count_paired (k := k) hrs v j (fun _ => True)

private theorem star_le_pair (hrs : r ≠ s) (v : Fin 4 → V) (j : Fin 3) :
    connectedColourCount k v r s ≤ colourCount k v (pattern r s j) := by
  classical
  rw [count_star hrs, count_pair hrs]
  refine sum_le_sum fun d _ => ?_
  by_cases hc : joined (d.val.current r) v
  · rw [ite_eq_left hc, ite_eq_left (fits_of_joined hc j)]
  · simp [hc]

/-- The count identity (e.bubble.n0), with the subtractions moved to the left. -/
private theorem count_identity (hrs : r ≠ s) (v : Fin 4 → V) :
    colourCount k v ![r, r, r, r] + 2 * connectedColourCount k v r s =
      colourCount k v (pattern r s 0) + colourCount k v (pattern r s 1) +
        colourCount k v (pattern r s 2) := by
  classical
  rw [count_base hrs, count_star hrs, count_pair hrs, count_pair hrs, count_pair hrs,
    mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases hm : (d.val.current r).sources = marked v
  · exact count_pairing_cases hm _
  · have hz : base v d r = 0 := by
      have h := card_zero_of_sources_ne (m := d.val.current r) (A := marked v) (B := ∅)
        (by simpa only [← bot_eq_empty, symmDiff_bot] using hm)
      simp [base, h]
    simp [hz]

end Counts

private theorem conclude (n₀ n₁ n₂ n₃ nStar : ℤ)
    (h₁ : nStar ≤ n₁) (h₂ : nStar ≤ n₂) (h₃ : nStar ≤ n₃)
    (hcount : n₀ + 2 * nStar = n₁ + n₂ + n₃)
    (hsquares : n₀ ^ 2 ≤ n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) :
    n₁ * n₂ ≤ nStar * (n₁ + n₂) := by
  have hn : n₀ = n₁ + n₂ + n₃ - 2 * nStar := by omega
  rw [hn] at hsquares
  have h13 := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₃)
  have h23 := mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃)
  nlinarith only [hsquares, h13, h23]

end FourColourCount

/-- Lemma 6.5 (paper, lines 1262–1274 and 1324–1328). -/
public theorem fourColours : FourColours.Stmt := by
  intro V _ _ k v r s hrs
  have h₁ := FourColourCount.star_le_pair (k := k) hrs v 0
  have h₂ := FourColourCount.star_le_pair (k := k) hrs v 1
  have h₃ := FourColourCount.star_le_pair (k := k) hrs v 2
  have hcount := FourColourCount.count_identity (k := k) hrs v
  have hsquares := fourColourSquares V k v r s hrs
  have h := FourColourCount.conclude (colourCount k v ![r, r, r, r])
    (colourCount k v ![r, r, s, s]) (colourCount k v ![r, s, r, s])
    (colourCount k v ![r, s, s, r]) (connectedColourCount k v r s)
    (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃)
    (by exact_mod_cast hcount) (by exact_mod_cast hsquares)
  exact_mod_cast h

end Phi44Eps.Proofs
