module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Ball growth of a graph made of two sheets (for `GluedGraphGrowth`, P2:L2764–2770)

Abstract form of the two arguments of L2770: a projection onto one sheet with fibres of size at
most two, and the decomposition of the walks between two sheets at their last common point.
-/

public section

namespace SigmaModel.GluedGraphGrowth

/-- A graph which is the union of two sheets `X`, `X'`, whose common points are the `a ∈ C`,
identified with `φ a`. Each edge lies on one sheet and has length at most one there. -/
structure Sheets (V X X' : Type*) where
  G : SimpleGraph V
  ι : X → V
  ι' : X' → V
  C : Set X
  φ : X → X'
  d : X → X → ℕ
  d' : X' → X' → ℕ
  cover : ∀ v, (∃ a, v = ι a) ∨ ∃ a', v = ι' a'
  ι_inj : Function.Injective ι
  ι'_inj : Function.Injective ι'
  meet : ∀ a a', ι a = ι' a' ↔ a ∈ C ∧ φ a = a'
  adj : ∀ v w, G.Adj v w → (∃ a b, v = ι a ∧ w = ι b ∧ d a b ≤ 1) ∨
    ∃ a' b', v = ι' a' ∧ w = ι' b' ∧ d' a' b' ≤ 1
  d_self : ∀ a, d a a = 0
  d_triangle : ∀ a b c, d a c ≤ d a b + d b c
  d'_self : ∀ a, d' a a = 0
  d'_triangle : ∀ a b c, d' a c ≤ d' a b + d' b c

namespace Sheets

variable {V X X' : Type*} (S : Sheets V X X')

/-- A walk either stays on the sheet of its start, or its end is reached on one sheet from a
common point which is close to the start. -/
theorem walk_decomp {y z : V} (p : S.G.Walk y z) :
    (∃ a b, z = S.ι a ∧ y = S.ι b ∧ S.d a b ≤ p.length) ∨
    (∃ a' b', z = S.ι' a' ∧ y = S.ι' b' ∧ S.d' a' b' ≤ p.length) ∨
    ∃ c ∈ S.C, S.G.edist z (S.ι c) ≤ p.length ∧
      ((∃ b, y = S.ι b ∧ S.d c b ≤ p.length) ∨
        ∃ b', y = S.ι' b' ∧ S.d' (S.φ c) b' ≤ p.length) := by
  induction p with
  | @nil u =>
    rcases S.cover u with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact Or.inl ⟨a, a, rfl, rfl, by simp [S.d_self]⟩
    · exact Or.inr (Or.inl ⟨a, a, rfl, rfl, by simp [S.d'_self]⟩)
  | @cons u v w h p ih =>
    have hv : S.G.edist w v ≤ p.length := by
      rw [SimpleGraph.edist_comm]
      exact SimpleGraph.edist_le p
    have hn : (p.length : ℕ∞) ≤ (SimpleGraph.Walk.cons h p).length := by
      simp
    simp only [SimpleGraph.Walk.length_cons] at hn ⊢
    rcases S.adj v u h.symm with ⟨b, e, hb, he, hd⟩ | ⟨b, e, hb, he, hd⟩
    · have common : ∀ b', v = S.ι' b' → ∃ c ∈ S.C,
          S.G.edist w (S.ι c) ≤ (p.length + 1 : ℕ) ∧
          ((∃ x, u = S.ι x ∧ S.d c x ≤ p.length + 1) ∨
            ∃ x', u = S.ι' x' ∧ S.d' (S.φ c) x' ≤ p.length + 1) := by
        intro b' hb'
        refine ⟨b, ((S.meet b b').mp (hb.symm.trans hb')).1, ?_, Or.inl ⟨e, he, by omega⟩⟩
        rw [← hb]
        exact hv.trans hn
      rcases ih with ⟨a, b₁, hz, hy, h1⟩ | ⟨a, b₁, hz, hy, h1⟩ |
        ⟨c, hc, hce, ⟨b₁, hy, h1⟩ | ⟨b₁, hy, h1⟩⟩
      · obtain rfl : b₁ = b := S.ι_inj (hy.symm.trans hb)
        exact Or.inl ⟨a, e, hz, he, (S.d_triangle a b₁ e).trans (by omega)⟩
      · exact Or.inr (Or.inr (common b₁ hy))
      · obtain rfl : b₁ = b := S.ι_inj (hy.symm.trans hb)
        exact Or.inr (Or.inr ⟨c, hc, hce.trans hn,
          Or.inl ⟨e, he, (S.d_triangle c b₁ e).trans (by omega)⟩⟩)
      · exact Or.inr (Or.inr (common b₁ hy))
    · have common : ∀ x, v = S.ι x → ∃ c ∈ S.C,
          S.G.edist w (S.ι c) ≤ (p.length + 1 : ℕ) ∧
          ((∃ y, u = S.ι y ∧ S.d c y ≤ p.length + 1) ∨
            ∃ y', u = S.ι' y' ∧ S.d' (S.φ c) y' ≤ p.length + 1) := by
        intro x hx
        obtain ⟨hC, hφ⟩ := (S.meet x b).mp (hx.symm.trans hb)
        refine ⟨x, hC, ?_, Or.inr ⟨e, he, by rw [hφ]; omega⟩⟩
        rw [← hx]
        exact hv.trans hn
      rcases ih with ⟨a, b₁, hz, hy, h1⟩ | ⟨a, b₁, hz, hy, h1⟩ |
        ⟨c, hc, hce, ⟨b₁, hy, h1⟩ | ⟨b₁, hy, h1⟩⟩
      · exact Or.inr (Or.inr (common b₁ hy))
      · obtain rfl : b₁ = b := S.ι'_inj (hy.symm.trans hb)
        exact Or.inr (Or.inl ⟨a, e, hz, he, (S.d'_triangle a b₁ e).trans (by omega)⟩)
      · exact Or.inr (Or.inr (common b₁ hy))
      · obtain rfl : b₁ = b := S.ι'_inj (hy.symm.trans hb)
        exact Or.inr (Or.inr ⟨c, hc, hce.trans hn,
          Or.inr ⟨e, he, (S.d'_triangle (S.φ c) b₁ e).trans (by omega)⟩⟩)

/-- If `φ` does not shorten distances, a walk from `ι a` does not shorten them either: an
excursion through the second sheet can be replaced on the first one (L2770). -/
theorem walk_from (hφ : ∀ c ∈ S.C, ∀ c' ∈ S.C, S.d c c' ≤ S.d' (S.φ c) (S.φ c'))
    (a : X) {y z : V} (p : S.G.Walk y z) (hz : z = S.ι a) :
    (∃ b, y = S.ι b ∧ S.d a b ≤ p.length) ∨
    ∃ b', y = S.ι' b' ∧ ∃ c ∈ S.C, S.d a c + S.d' (S.φ c) b' ≤ p.length := by
  induction p with
  | nil => exact Or.inl ⟨a, hz, by simp [S.d_self]⟩
  | @cons u v w h p ih =>
    simp only [SimpleGraph.Walk.length_cons]
    rcases S.adj v u h.symm with ⟨b, e, hb, he, hd⟩ | ⟨b, e, hb, he, hd⟩
    · have hab : S.d a b ≤ p.length := by
        rcases ih hz with ⟨b₁, hy, h1⟩ | ⟨b₁, hy, c, hc, h1⟩
        · obtain rfl : b₁ = b := S.ι_inj (hy.symm.trans hb)
          exact h1
        · obtain ⟨hbC, hbφ⟩ := (S.meet b b₁).mp (hb.symm.trans hy)
          have h2 := hφ c hc b hbC
          rw [hbφ] at h2
          exact (S.d_triangle a c b).trans (by omega)
      exact Or.inl ⟨e, he, (S.d_triangle a b e).trans (by omega)⟩
    · refine Or.inr ⟨e, he, ?_⟩
      rcases ih hz with ⟨b₁, hy, h1⟩ | ⟨b₁, hy, c, hc, h1⟩
      · obtain ⟨hC, hφ'⟩ := (S.meet b₁ b).mp (hy.symm.trans hb)
        exact ⟨b₁, hC, by rw [hφ']; omega⟩
      · obtain rfl : b₁ = b := S.ι'_inj (hy.symm.trans hb)
        refine ⟨c, hc, ?_⟩
        have := S.d'_triangle (S.φ c) b₁ e
        omega

/-- Two common points at graph distance `n` are at distance at most `n` on the first sheet. -/
theorem common_dist (hφ : ∀ c ∈ S.C, ∀ c' ∈ S.C, S.d c c' ≤ S.d' (S.φ c) (S.φ c'))
    {c c' : X} (hc' : c' ∈ S.C) {n : ℕ} (h : S.G.edist (S.ι c) (S.ι c') ≤ n) :
    S.d c c' ≤ n := by
  rw [SimpleGraph.edist_comm] at h
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top n) h)
  have hpn : p.length ≤ n := by
    rw [← hp] at h
    exact_mod_cast h
  rcases S.walk_from hφ c p rfl with ⟨b, hb, h1⟩ | ⟨b, hb, e, he, h1⟩
  · obtain rfl := S.ι_inj hb
    omega
  · obtain ⟨_, rfl⟩ := (S.meet c' b).mp hb
    have h2 := hφ e he c' hc'
    have := S.d_triangle c e c'
    omega

private theorem sq_le (l c n : ℕ) (h : n ≤ c * (1 + l)) : n ^ 2 ≤ c ^ 2 * (1 + l) ^ 2 := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left h 2

/-- Quadratic ball growth, from quadratic growth of both sheets and a bounded covering of the
common points of a ball (L2770). -/
theorem ncard_ball_le [Finite V] [Finite X] [Finite X']
    (hφ : ∀ c ∈ S.C, ∀ c' ∈ S.C, S.d c c' ≤ S.d' (S.φ c) (S.φ c'))
    (hX : ∀ a r, {b | S.d a b ≤ r}.ncard ≤ (2 * r + 1) ^ 2)
    (hX' : ∀ a r, {b | S.d' a b ≤ r}.ncard ≤ (2 * r + 1) ^ 2)
    (hcov : ∀ l : ℕ, ∀ K : Set X, K ⊆ S.C → (∀ c ∈ K, ∀ c' ∈ K, S.d c c' ≤ 2 * l) →
      ∃ T : Finset X, T.card ≤ 9 ∧
        ∀ c ∈ K, ∃ e ∈ T, S.d e c ≤ 8 * l ∧ S.d' (S.φ e) (S.φ c) ≤ 16 * l)
    (z : V) (l : ℕ) : {y | S.G.edist z y ≤ l}.ncard ≤ 20000 * (1 + l) ^ 2 := by
  set K : Set X := {c | c ∈ S.C ∧ S.G.edist z (S.ι c) ≤ l} with hK
  have hKd : ∀ c ∈ K, ∀ c' ∈ K, S.d c c' ≤ 2 * l := by
    intro c hc c' hc'
    apply S.common_dist hφ hc'.1
    refine (SimpleGraph.edist_triangle (v := z)).trans ?_
    rw [SimpleGraph.edist_comm (u := S.ι c), two_mul, Nat.cast_add]
    exact add_le_add hc.2 hc'.2
  obtain ⟨T, hT, hcovT⟩ := hcov l K (fun c hc => hc.1) hKd
  set D : Set V := S.ι '' {b | ∃ a, z = S.ι a ∧ S.d a b ≤ l} with hD
  set D' : Set V := S.ι' '' {b | ∃ a, z = S.ι' a ∧ S.d' a b ≤ l} with hD'
  set E : X → Set V := fun e =>
    S.ι '' {b | S.d e b ≤ 9 * l} ∪ S.ι' '' {b | S.d' (S.φ e) b ≤ 17 * l} with hE
  have hsub : {y | S.G.edist z y ≤ l} ⊆ D ∪ D' ∪ ⋃ e ∈ T, E e := by
    intro y hy
    have hy' : S.G.edist y z ≤ l := by rwa [SimpleGraph.edist_comm]
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top l) hy')
    have hpl : p.length ≤ l := by
      rw [← hp] at hy'
      exact_mod_cast hy'
    rcases S.walk_decomp p with ⟨a, b, hz, rfl, h1⟩ | ⟨a, b, hz, rfl, h1⟩ |
      ⟨c, hc, hce, h1⟩
    · exact Or.inl (Or.inl ⟨b, ⟨a, hz, h1.trans hpl⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨b, ⟨a, hz, h1.trans hpl⟩, rfl⟩)
    · have hcK : c ∈ K := ⟨hc, hce.trans (by exact_mod_cast hpl)⟩
      obtain ⟨e, he, h2, h3⟩ := hcovT c hcK
      refine Or.inr (Set.mem_biUnion he ?_)
      rcases h1 with ⟨b, rfl, h4⟩ | ⟨b, rfl, h4⟩
      · have := S.d_triangle e c b
        exact Or.inl ⟨b, show S.d e b ≤ 9 * l by omega, rfl⟩
      · have := S.d'_triangle (S.φ e) (S.φ c) b
        exact Or.inr ⟨b, show S.d' (S.φ e) b ≤ 17 * l by omega, rfl⟩
  have hDc : D.ncard ≤ (2 * l + 1) ^ 2 := by
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    by_cases h : ∃ a, z = S.ι a
    · obtain ⟨a, ha⟩ := h
      refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (hX a l)
      rintro b ⟨a', ha', h'⟩
      obtain rfl := S.ι_inj (ha'.symm.trans ha)
      exact h'
    · have : {b | ∃ a, z = S.ι a ∧ S.d a b ≤ l} = ∅ :=
        Set.eq_empty_of_forall_notMem fun b ⟨a, ha, _⟩ => h ⟨a, ha⟩
      simp [this]
  have hDc' : D'.ncard ≤ (2 * l + 1) ^ 2 := by
    refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
    by_cases h : ∃ a, z = S.ι' a
    · obtain ⟨a, ha⟩ := h
      refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (hX' a l)
      rintro b ⟨a', ha', h'⟩
      obtain rfl := S.ι'_inj (ha'.symm.trans ha)
      exact h'
    · have : {b | ∃ a, z = S.ι' a ∧ S.d' a b ≤ l} = ∅ :=
        Set.eq_empty_of_forall_notMem fun b ⟨a, ha, _⟩ => h ⟨a, ha⟩
      simp [this]
  have hEc : ∀ e, (E e).ncard ≤ (2 * (9 * l) + 1) ^ 2 + (2 * (17 * l) + 1) ^ 2 := by
    intro e
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (Set.ncard_image_le (Set.toFinite _)).trans (hX _ _)
    · exact (Set.ncard_image_le (Set.toFinite _)).trans (hX' _ _)
  have hU : (⋃ e ∈ T, E e).ncard ≤
      9 * ((2 * (9 * l) + 1) ^ 2 + (2 * (17 * l) + 1) ^ 2) := by
    refine (T.set_ncard_biUnion_le E).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ (fun e _ => hEc e)).trans ?_
    exact Nat.mul_le_mul_right _ hT
  have h1 := sq_le l 2 (2 * l + 1) (by omega)
  have h2 := sq_le l 18 (2 * (9 * l) + 1) (by omega)
  have h3 := sq_le l 34 (2 * (17 * l) + 1) (by omega)
  have hsum := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
  omega

end Sheets

/-- Quadratic ball growth from a map to a set of quadratic growth which does not lengthen edges
and has fibres of at most two points (L2770, one grid). -/
theorem ncard_ball_le_of_proj {V X : Type*} [Finite V] [Finite X] (G : SimpleGraph V)
    (π : V → X) (d : X → X → ℕ) (d_self : ∀ a, d a a = 0)
    (d_triangle : ∀ a b c, d a c ≤ d a b + d b c)
    (hadj : ∀ v w, G.Adj v w → d (π v) (π w) ≤ 1)
    (s : Bool → X → V) (hfib : ∀ v, ∃ t, v = s t (π v))
    (hX : ∀ a r, {b | d a b ≤ r}.ncard ≤ (2 * r + 1) ^ 2)
    (z : V) (l : ℕ) : {y | G.edist z y ≤ l}.ncard ≤ 20000 * (1 + l) ^ 2 := by
  have hwalk : ∀ {u v : V} (p : G.Walk u v), d (π u) (π v) ≤ p.length := by
    intro u v p
    induction p with
    | nil => simp [d_self]
    | @cons u v w h p ih =>
      have h1 := hadj u v h
      have := d_triangle (π u) (π v) (π w)
      rw [SimpleGraph.Walk.length_cons]
      omega
  have hsub : {y | G.edist z y ≤ l} ⊆
      s false '' {b | d (π z) b ≤ l} ∪ s true '' {b | d (π z) b ≤ l} := by
    intro y hy
    change G.edist z y ≤ l at hy
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top l) hy)
    have hpl : p.length ≤ l := by
      rw [← hp] at hy
      exact_mod_cast hy
    have hb : d (π z) (π y) ≤ l := (hwalk p).trans hpl
    obtain ⟨t, ht⟩ := hfib y
    cases t
    · exact Or.inl ⟨π y, hb, ht.symm⟩
    · exact Or.inr ⟨π y, hb, ht.symm⟩
  have h : ∀ t, (s t '' {b | d (π z) b ≤ l}).ncard ≤ (2 * l + 1) ^ 2 := fun t =>
    (Set.ncard_image_le (Set.toFinite _)).trans (hX _ _)
  have h1 : (2 * l + 1) ^ 2 ≤ 4 * (1 + l) ^ 2 := by
    have := Nat.pow_le_pow_left (show 2 * l + 1 ≤ 2 * (1 + l) by omega) 2
    rwa [mul_pow] at this
  have hsum := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (h false) (h true)))
  omega

end SigmaModel.GluedGraphGrowth
