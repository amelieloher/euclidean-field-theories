module

public import SigmaModel.Statements.Gap.StripParts
public import SigmaModel.Proofs.Gap.RingSystem.Box
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The sides and corners of one ring (for `GapRingSystem`, P2:L5847–5849)

The ring of layers `u ≤ d < u+b` about `D` is the union of its four trimmed sides and of the
corner sites. Sides, their normal boxes and the corners are read in integer coordinates.
-/

public section

namespace SigmaModel.GapRingSystem

open Gap

variable {w : ℕ}

/-- The size conditions for the ring at radius `u` about a `W` by `H` rectangle. -/
structure Good (w W H r b K u : ℕ) : Prop where
  width : 0 < W ∧ W + 4*r ≤ w
  height : 0 < H ∧ H + 4*r ≤ w
  thick : 1 ≤ b ∧ b ≤ K
  low : 50*K ≤ u
  high : u+b+50*K ≤ r

/-- Side `j` at radius `u`, with `k` further layers on both long sides. -/
def side (D : Rectangle w) (u b K : ℕ) (j : Fin 4) (k : ℕ) : Finset (Site w w) :=
  ![zbox D.origin (-u+3*K) (D.width+u-3*K) (-(u+b-1)-k) (-u+1+k),
    zbox D.origin (-u+3*K) (D.width+u-3*K) (D.height+u-1-k) (D.height+u+b-1+k),
    zbox D.origin (-(u+b-1)-k) (-u+1+k) (-u+3*K) (D.height+u-3*K),
    zbox D.origin (D.width+u-1-k) (D.width+u+b-1+k) (-u+3*K) (D.height+u-3*K)] j

theorem normalBox_zero (R : Rectangle w) (axis : Bool) : R.normalBox axis 0 = R := by
  cases axis <;>
    simp [Rectangle.normalBox, Rectangle.shiftNormal, Rectangle.slice, Rectangle.axisLength,
      Prod.mk_zero_zero]

theorem normalBox_ringSide (D : Rectangle w) {u b K : ℕ} (hu : 3*K ≤ u) (hu' : 1 ≤ u)
    (hb : 1 ≤ b) (j : Fin 4) (k : ℕ) :
    ((D.ringSide u b K j).normalBox (decide (2 ≤ j.val)) k).sites = side D u b K j k := by
  have key : ∀ (R : Rectangle w) (a c a' c' : ℤ) (m n : ℕ), R = ⟨pt D.origin a c, m, n⟩ →
      a' = a+m → c' = c+n → R.sites = zbox D.origin a a' c c' := by
    rintro R a c a' c' m n rfl rfl rfl
    exact sites_eq_zbox D.origin a c m n
  have hub : 1 ≤ u+b := by omega
  fin_cases j
  · refine key _ (-u+3*K) (-(u+b-1)-k) _ _ (D.width+2*u-6*K) (b+2*k) ?_ (by omega) (by omega)
    simp [Rectangle.normalBox, Rectangle.shiftNormal, Rectangle.slice, Rectangle.axisLength,
      Rectangle.ringSide, pt, Prod.ext_iff, Nat.cast_sub hub]
    constructor <;> ring
  · refine key _ (-u+3*K) (D.height+u-1-k) _ _ (D.width+2*u-6*K) (b+2*k) ?_
      (by omega) (by omega)
    have h : 1 ≤ D.height+u := by omega
    simp [Rectangle.normalBox, Rectangle.shiftNormal, Rectangle.slice, Rectangle.axisLength,
      Rectangle.ringSide, pt, Prod.ext_iff, Nat.cast_sub h]
    constructor <;> ring
  · refine key _ (-(u+b-1)-k) (-u+3*K) _ _ (b+2*k) (D.height+2*u-6*K) ?_ (by omega) (by omega)
    simp [Rectangle.normalBox, Rectangle.shiftNormal, Rectangle.slice, Rectangle.axisLength,
      Rectangle.ringSide, pt, Prod.ext_iff, Nat.cast_sub hub]
    constructor <;> ring
  · refine key _ (D.width+u-1-k) (-u+3*K) _ _ (b+2*k) (D.height+2*u-6*K) ?_
      (by omega) (by omega)
    have h : 1 ≤ D.width+u := by omega
    simp [Rectangle.normalBox, Rectangle.shiftNormal, Rectangle.slice, Rectangle.axisLength,
      Rectangle.ringSide, pt, Prod.ext_iff, Nat.cast_sub h]
    constructor <;> ring

theorem expand_sites (D : Rectangle w) (m : ℕ) :
    (D.expand m).sites = zbox D.origin (-m) (D.width+m) (-m) (D.height+m) := by
  have e : D.expand m = ⟨pt D.origin (-m) (-m), D.width+2*m, D.height+2*m⟩ := by
    simp [Rectangle.expand, pt, sub_eq_add_neg]
  rw [e, sites_eq_zbox]
  congr 1 <;> omega

theorem expand_mono (D : Rectangle w) {m m' : ℕ} (h : m ≤ m') :
    (D.expand m).sites ⊆ (D.expand m').sites := by
  rw [expand_sites, expand_sites]
  exact zbox_mono _ (by omega) (by omega) (by omega) (by omega)

variable {D : Rectangle w} {r b K u u' : ℕ}

theorem side_subset (g : Good w D.width D.height r b K u) (j : Fin 4) (k : ℕ) :
    side D u b K j k ⊆ (D.expand (u+b-1+k)).sites := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := g
  rw [expand_sites]
  fin_cases j <;> exact zbox_mono _ (by omega) (by omega) (by omega) (by omega)

theorem side_disjoint_expand (g : Good w D.width D.height r b K u) (j : Fin 4) {k : ℕ}
    (hk : k ≤ 2*K) : Disjoint (side D u b K j k) (D.expand (u-1-k)).sites := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := g
  rw [expand_sites]
  fin_cases j <;>
    exact zbox_disjoint _ (by omega) (by omega) (by omega) (by omega) (by omega)

/-- A box of one ring does not meet the other ring. -/
theorem ring_other (g : Good w D.width D.height r b K u') {j : Fin 4} {k : ℕ} (hk : k ≤ 2*K)
    (h : u+b+4*K ≤ u' ∨ u'+b+4*K ≤ u) {x : Site w w} (hx : x ∈ D.ring u b)
    (hx' : x ∈ side D u' b K j k) : False := by
  obtain ⟨hout, hin⟩ := Finset.mem_sdiff.1 hx
  have := g.thick
  rcases h with h | h
  · exact Finset.disjoint_left.1 (side_disjoint_expand g j hk) hx'
      (expand_mono D (by omega) hout)
  · exact hin (expand_mono D (by omega) (side_subset g j k hx'))

/-- A side lies in its ring. -/
theorem side_zero_subset_ring (g : Good w D.width D.height r b K u) (j : Fin 4) :
    side D u b K j 0 ⊆ D.ring u b := by
  intro x hx
  have := g.thick
  refine Finset.mem_sdiff.2 ⟨side_subset g j 0 hx, fun h => ?_⟩
  exact Finset.disjoint_left.1 (side_disjoint_expand g j (Nat.zero_le _)) hx h

/-- The box of a side meets its ring only in the side. -/
theorem mem_side_zero (g : Good w D.width D.height r b K u) {j : Fin 4} {x : Site w w}
    (hx : x ∈ D.ring u b) (hx' : x ∈ side D u b K j (2*K)) : x ∈ side D u b K j 0 := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := g
  obtain ⟨hout, hin⟩ := Finset.mem_sdiff.1 hx
  rw [expand_sites] at hout hin
  fin_cases j <;>
  · obtain ⟨p, q, hp, hp', hq, hq', rfl⟩ := mem_zbox.1 hx'
    rw [pt_mem_zbox (by omega) (by omega) (by omega) (by omega)] at hout hin
    exact mem_zbox.2 ⟨p, q, by omega, by omega, by omega, by omega, rfl⟩

/-- Two sides of one ring have disjoint boxes. -/
theorem side_apart (g : Good w D.width D.height r b K u) {j j' : Fin 4} (h : j ≠ j') {k : ℕ}
    (hk : k ≤ 2*K) : Disjoint (side D u b K j k) (side D u b K j' k) := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := g
  fin_cases j <;> fin_cases j' <;> first
    | exact absurd rfl h
    | exact zbox_disjoint _ (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### The corners -/

/-- The coordinates of the corners along an axis on which `D` has length `n`. -/
def cornerRange (n u b K : ℕ) : Finset ℤ :=
  Finset.Ico (-(u+b-1 : ℤ)) (-u+3*K) ∪ Finset.Ico (n+u-3*K : ℤ) (n+u+b-1)

/-- The coordinates on which a corner can touch its complement. Not exposed: the unfolding of a
membership in this set of symbolic numbers is very large. -/
def edges (n u b K : ℕ) : Finset ℤ :=
  [-(u+b-1 : ℤ), -u, -u+3*K-1, n+u-3*K, n+u-1, n+u+b-2].toFinset

theorem card_cornerRange {n u b K : ℕ} (hb : 1 ≤ b) (hbK : b ≤ K) :
    (cornerRange n u b K).card ≤ 8*K := by
  refine (Finset.card_union_le _ _).trans ?_
  rw [Int.card_Ico, Int.card_Ico]
  omega

theorem card_edges (n u b K : ℕ) : (edges n u b K).card ≤ 6 :=
  List.toFinset_card_le _

/-- Away from the edge coordinates, a unit step stays in the corner range and does not enter the
range of the inner rectangle from outside. -/
theorem cornerRange_step {n u b K : ℕ} {p p' : ℤ} (hp : p ∈ cornerRange n u b K)
    (he : p ∉ edges n u b K) (h : p' = p+1 ∨ p' = p-1) :
    p' ∈ cornerRange n u b K ∧ (-u+1 ≤ p' ∧ p' < n+u-1 → -u+1 ≤ p ∧ p < n+u-1) := by
  simp only [cornerRange, edges, Finset.mem_union, Finset.mem_Ico, List.mem_toFinset,
    List.mem_cons, List.not_mem_nil, or_false] at hp he ⊢
  omega

/-- The corner sites of the ring are those outside `D_{u-1}` with both coordinates in the
corner ranges. -/
theorem corner_coords (g : Good w D.width D.height r b K u) {x : Site w w}
    (hx : x ∈ D.ring u b) (hs : ∀ j, x ∉ side D u b K j 0) :
    ∃ p q : ℤ, x = pt D.origin p q ∧ p ∈ cornerRange D.width u b K ∧
      q ∈ cornerRange D.height u b K ∧
      ¬((-u+1 ≤ p ∧ p < D.width+u-1) ∧ (-u+1 ≤ q ∧ q < D.height+u-1)) := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := g
  obtain ⟨hout, hin⟩ := Finset.mem_sdiff.1 hx
  rw [expand_sites] at hout hin
  obtain ⟨p, q, hp, hp', hq, hq', rfl⟩ := mem_zbox.1 hout
  rw [pt_mem_zbox (by omega) (by omega) (by omega) (by omega)] at hin
  have no : ∀ (j : Fin 4) (a a' c c' : ℤ), side D u b K j 0 = zbox D.origin a a' c c' →
      ¬(a ≤ p ∧ p < a' ∧ c ≤ q ∧ q < c') := by
    intro j a a' c c' e h
    exact hs j (e ▸ mem_zbox.2 ⟨p, q, h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩)
  have h0 := no 0 _ _ _ _ rfl
  have h1 := no 1 _ _ _ _ rfl
  have h2 := no 2 _ _ _ _ rfl
  have h3 := no 3 _ _ _ _ rfl
  refine ⟨p, q, rfl, ?_, ?_, by omega⟩ <;>
    simp only [cornerRange, Finset.mem_union, Finset.mem_Ico] <;> omega

theorem corner_mem (g : Good w D.width D.height r b K u) {p q : ℤ}
    (hp : p ∈ cornerRange D.width u b K) (hq : q ∈ cornerRange D.height u b K)
    (h : ¬((-u+1 ≤ p ∧ p < D.width+u-1) ∧ (-u+1 ≤ q ∧ q < D.height+u-1))) :
    pt D.origin p q ∈ D.ring u b ∧ ∀ j, pt D.origin p q ∉ side D u b K j 0 := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := g
  simp only [cornerRange, Finset.mem_union, Finset.mem_Ico] at hp hq
  refine ⟨Finset.mem_sdiff.2 ?_, fun j => ?_⟩
  · rw [expand_sites, expand_sites,
      pt_mem_zbox (by omega) (by omega) (by omega) (by omega),
      pt_mem_zbox (by omega) (by omega) (by omega) (by omega)]
    omega
  · fin_cases j <;>
    · refine fun hm => ?_
      have := (pt_mem_zbox (by omega) (by omega) (by omega) (by omega)).1 hm
      omega

end SigmaModel.GapRingSystem
