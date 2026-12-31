module

public import Phi44Eps.Defs.S6.Currents
public import Mathlib.Data.Finset.SymmDiff
import Phi44Eps.Proofs.S6.TwoCurrents.Parity
import Mathlib.Algebra.BigOperators.Field

/-!
# A current inside and outside a set of sites

For `U ⊆ 𝒱` a current `k` is given by its values at the pairs that meet `U` (`inner U k`, extended by zero) and by a current on `𝒱 ∖ U` (`outer U k`). The weight is the
product of the two weights. If `U` is the cluster of `u` in `k + l`, then no edge of `k` leaves `U`, so the sources of `k` in `U` are those of `inner U k`, and the
others those of `outer U k`. That `U` is this cluster depends only on `inner U k` and `l`.
-/

@[expose] public section

open Finset

namespace Phi44Eps.Proofs.TwoCurrents

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- The pair `e` meets `U`. -/
def Meets (U : Finset V) (e : Bond V) : Prop := ∃ x ∈ e.1, x ∈ U

open Classical in
/-- The current `k` at the pairs that meet `U`, and zero elsewhere. -/
noncomputable def inner (U : Finset V) (k : Current V) : Current V := fun e => if Meets U e then k e else 0

/-- A pair of sites of `𝒱 ∖ U` as a pair of sites of `𝒱`. -/
def liftBond (U : Finset V) (e : Bond ↥Uᶜ) : Bond V := ⟨e.1.map Subtype.val, fun h => e.2 ((Sym2.isDiag_map Subtype.val_injective).1 h)⟩

/-- The current `k` on `𝒱 ∖ U`. -/
def outer (U : Finset V) (k : Current V) : Current ↥Uᶜ := fun e => k (liftBond U e)

/-- No edge of `k` leaves `U`. -/
def Closed (U : Finset V) (k : Current V) : Prop := ∀ e : Bond V, k e ≠ 0 → Meets U e → ∀ x ∈ e.1, x ∈ U

end Definitions

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Finset V}

theorem liftBond_injective (U : Finset V) : Function.Injective (liftBond U) := fun _ _ h =>
  Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))

theorem not_meets_iff (e : Bond V) : ¬ Meets U e ↔ e ∈ Set.range (liftBond U) := by
  constructor
  · obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      have ha : a ∈ Uᶜ := mem_compl.2 fun ha => h ⟨a, Sym2.mem_mk_left a b, ha⟩
      have hb : b ∈ Uᶜ := mem_compl.2 fun hb => h ⟨b, Sym2.mem_mk_right a b, hb⟩
      exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), fun hd => he (Sym2.mk_isDiag_iff.2 (congrArg Subtype.val (Sym2.mk_isDiag_iff.1 hd)))⟩, rfl⟩
  · rintro ⟨e', rfl⟩ ⟨x, hx, hxU⟩
    obtain ⟨y, _, rfl⟩ := Sym2.mem_map.1 hx
    exact mem_compl.1 y.2 hxU

open Classical in
/-- A product over all pairs, sorted by whether they meet `U`. -/
theorem prod_bonds {M : Type*} [CommMonoid M] (U : Finset V) (f : Bond V → M) :
    ∏ e, f e = (∏ e, if Meets U e then f e else 1) * ∏ e, f (liftBond U e) := by
  have h : ∏ e, f (liftBond U e) = ∏ e with ¬ Meets U e, f e := by
    refine prod_bij (fun e _ => liftBond U e) (fun e _ => ?_) (fun e _ e' _ h => liftBond_injective U h) (fun e he => ?_) fun _ _ => rfl
    · exact mem_filter.2 ⟨mem_univ _, (not_meets_iff _).2 ⟨e, rfl⟩⟩
    · obtain ⟨e', rfl⟩ := (not_meets_iff e).1 (mem_filter.1 he).2
      exact ⟨e', mem_univ _, rfl⟩
  rw [h, ← prod_filter, prod_filter_mul_prod_filter_not]

theorem weight_eq (J : Matrix V V ℝ) (U : Finset V) (k : Current V) :
    k.weight J = (inner U k).weight J * (outer U k).weight fun a b : ↥Uᶜ => J a b := by
  rw [Current.weight, prod_bonds U]
  congr 1
  · refine prod_congr rfl fun e _ => ?_
    unfold inner
    split_ifs <;> simp
  · refine prod_congr rfl fun ⟨e, he⟩ _ => ?_
    induction e using Sym2.ind with
    | _ a b => rfl

theorem degree_inner_of_mem (k : Current V) {x : V} (hx : x ∈ U) : (inner U k).degree x = k.degree x := by
  refine sum_congr rfl fun e _ => ?_
  by_cases h : x ∈ e.1
  · rw [ite_eq_left h, ite_eq_left h, inner, ite_eq_left ⟨x, h, hx⟩]
  · rw [ite_eq_right h, ite_eq_right h]

theorem degree_inner_of_notMem {k : Current V} (hk : Closed U k) {x : V} (hx : x ∉ U) : (inner U k).degree x = 0 := by
  refine sum_eq_zero fun e _ => ?_
  unfold inner
  split_ifs with h h'
  · by_contra h0
    exact hx (hk e h0 h' x h)
  · rfl
  · rfl

theorem degree_outer {k : Current V} (hk : Closed U k) (x : ↥Uᶜ) : (outer U k).degree x = k.degree x := by
  classical
  have h := prod_bonds U fun e : Bond V => Multiplicative.ofAdd (if x.1 ∈ e.1 then k e else 0)
  have h' := congrArg Multiplicative.toAdd h
  rw [toAdd_mul, toAdd_prod, toAdd_prod, toAdd_prod] at h'
  simp only [toAdd_ofAdd] at h'
  have h0 : ∑ e, Multiplicative.toAdd (if Meets U e then Multiplicative.ofAdd (if x.1 ∈ e.1 then k e else 0) else 1) = 0 := by
    refine sum_eq_zero fun e _ => ?_
    by_cases hm : Meets U e
    · rw [ite_eq_left hm, toAdd_ofAdd]
      split_ifs with hx
      · by_contra h0
        exact mem_compl.1 x.2 (hk e h0 hm x hx)
      · rfl
    · rw [ite_eq_right hm, toAdd_one]
  rw [h0, zero_add] at h'
  rw [Current.degree, Current.degree, h']
  refine sum_congr rfl fun e _ => ?_
  have : x.1 ∈ (liftBond U e).1 ↔ x ∈ e.1 := by
    change x.1 ∈ e.1.map Subtype.val ↔ _
    rw [Sym2.mem_map]
    exact ⟨fun ⟨y, hy, h⟩ => Subtype.ext h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  simp only [this, outer]

/-- The sources of a current of which no edge leaves `U`. -/
theorem sources_eq_iff {k : Current V} (hk : Closed U k) {A B : Finset V} {T : Finset ↥Uᶜ} (hA : A ⊆ U) (hAB : ∀ x ∈ U, x ∈ B ↔ x ∈ A)
    (hTB : ∀ x : ↥Uᶜ, x.1 ∈ B ↔ x ∈ T) : k.sources = B ↔ (inner U k).sources = A ∧ (outer U k).sources = T := by
  have h₁ (x : V) (hx : x ∈ U) : x ∈ (inner U k).sources ↔ x ∈ k.sources := by
    simp only [Current.sources, mem_filter, degree_inner_of_mem k hx]
  have h₂ (x : V) (hx : x ∉ U) : x ∉ (inner U k).sources := by
    simp [Current.sources, degree_inner_of_notMem hk hx]
  have h₃ (x : ↥Uᶜ) : x ∈ (outer U k).sources ↔ x.1 ∈ k.sources := by
    simp only [Current.sources, mem_filter, degree_outer hk, mem_univ]
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · ext x
      by_cases hx : x ∈ U
      · rw [h₁ x hx, hAB x hx]
      · exact iff_of_false (h₂ x hx) fun h => hx (hA h)
    · ext x
      rw [h₃, hTB]
  · rintro ⟨rfl, rfl⟩
    ext x
    by_cases hx : x ∈ U
    · rw [hAB x hx, h₁ x hx]
    · have := hTB ⟨x, mem_compl.2 hx⟩
      rw [h₃] at this
      exact this.symm

omit [DecidableEq V] in
private theorem cluster_eq_of_agree {m m' : Current V} {u : V} (h : ∀ e, Meets U e → m e = m' e) (hm : m.cluster u = U) : m'.cluster u = U := by
  have hstep {a b : V} (ha : a ∈ U) : m.graph.Adj a b ↔ m'.graph.Adj a b :=
    exists_congr fun hd => by rw [h ⟨s(a, b), hd⟩ ⟨a, Sym2.mem_mk_left a b, ha⟩]
  have hclosed {a b : V} (ha : a ∈ U) (hab : m.graph.Adj a b) : b ∈ U := by
    rw [← hm] at ha ⊢
    exact mem_cluster.2 ((mem_cluster.1 ha).trans hab.reachable)
  have hu : u ∈ U := hm ▸ m.self_mem_cluster u
  ext x
  rw [mem_cluster]
  constructor
  · intro hx
    rw [SimpleGraph.reachable_iff_reflTransGen] at hx
    induction hx with
    | refl => exact hu
    | tail _ hab ih => exact hclosed ih ((hstep ih).2 hab)
  · intro hx
    rw [← hm, mem_cluster, SimpleGraph.reachable_iff_reflTransGen] at hx
    have : x ∈ U ∧ m'.graph.Reachable u x := by
      induction hx with
      | refl => exact ⟨hu, .refl _⟩
      | tail _ hab ih => exact ⟨hclosed ih.1 hab, ih.2.trans ((hstep ih.1).1 hab).reachable⟩
    exact this.2

omit [DecidableEq V] in
/-- That `U` is the cluster of `u` in `k + l` depends only on `l` and on the values of `k` at the pairs that meet `U`. -/
theorem cluster_inner_iff (k l : Current V) (u : V) : (inner U k + l).cluster u = U ↔ (k + l).cluster u = U := by
  have h (e : Bond V) (he : Meets U e) : (inner U k + l) e = (k + l) e := by
    rw [Pi.add_apply, Pi.add_apply, inner, ite_eq_left he]
  exact ⟨cluster_eq_of_agree h, cluster_eq_of_agree fun e he => (h e he).symm⟩

omit [DecidableEq V] in
theorem closed_of_cluster {k l : Current V} {u : V} (h : (k + l).cluster u = U) : Closed U k := by
  rintro ⟨e, he⟩ hk ⟨x, hx, hxU⟩ y hy
  obtain rfl | hxy := eq_or_ne x y
  · exact hxU
  obtain rfl := (Sym2.mem_and_mem_iff hxy).1 ⟨hx, hy⟩
  have hadj : (k + l).graph.Adj x y := ⟨he, Nat.add_pos_left (Nat.pos_of_ne_zero hk) _⟩
  rw [← h] at hxU ⊢
  exact mem_cluster.2 ((mem_cluster.1 hxU).trans hadj.reachable)

end Phi44Eps.Proofs.TwoCurrents
