module

public import SigmaModel.Statements.Gap.RareParts
public import SigmaModel.Proofs.Gap.PairsFail.Bands

/-!
# Geometry of the windows of GapPairsFail (P2:L5982–5986, L6001–6005)

Every site of side `j` of a ring, or of its two outer strips, is described by its distance `d`
from `D` along the normal coordinate. This gives the separation of a piece from its outer strips,
the separation of the windows of different pairs, and their position inside the annulus.
-/

public section

namespace SigmaModel.GapPairsFail

open Gap

/-- The offset of depth zero on side `j`, along the normal coordinate. -/
def nbase {w : ℕ} (D : Rectangle w) (j : Fin 4) : ℤ :=
  ![0, (D.height : ℤ) - 1, 0, (D.width : ℤ) - 1] j

/-- The direction in which the depth grows on side `j`. -/
def nsgn (j : Fin 4) : ℤ := ![-1, 1, -1, 1] j

/-- The length of side `j` of `D`. -/
def tlen {w : ℕ} (D : Rectangle w) (j : Fin 4) : ℕ := ![D.width, D.width, D.height, D.height] j

/-- The normal coordinate of side `j` is the first one. -/
@[expose]
def nfirst (j : Fin 4) : Bool := decide (2 ≤ j.val)

theorem nsgn_eq (j : Fin 4) : nsgn j = 1 ∨ nsgn j = -1 := by
  fin_cases j <;> simp [nsgn]

/-- A site at depth `d` over side `j` of `D`, within the trimmed length of the side of radius `s`
with trim `3 κ`. -/
def Depth {w : ℕ} (D : Rectangle w) (j : Fin 4) (s κ : ℕ) (x : Site w w) (d : ℤ) : Prop :=
  ∃ u : ℤ, 3 * (κ : ℤ) - s ≤ u ∧ u ≤ (tlen D j : ℤ) + s - 3 * κ - 1 ∧
    x = D.origin +
      (if nfirst j then (((nbase D j + nsgn j * d : ℤ) : ZMod w), (u : ZMod w))
        else ((u : ZMod w), ((nbase D j + nsgn j * d : ℤ) : ZMod w)))

/-- The normal coordinate of a site at depth `d`. -/
theorem Depth.coord {w : ℕ} {D : Rectangle w} {j : Fin 4} {s κ : ℕ} {x : Site w w} {d : ℤ}
    (h : Depth D j s κ x d) :
    (if nfirst j then x.1 else x.2) =
      ((if nfirst j then D.origin.1 else D.origin.2) + (nbase D j : ZMod w)) +
        ((nsgn j * d : ℤ) : ZMod w) := by
  obtain ⟨u, -, -, rfl⟩ := h
  cases nfirst j <;> simp [add_assoc]

private theorem mem_sites {w : ℕ} {R : Rectangle w} {x : Site w w} (h : x ∈ R.sites) :
    ∃ a b : ℕ, a < R.width ∧ b < R.height ∧ x = R.origin + ((a : ZMod w), (b : ZMod w)) := by
  simp only [Rectangle.sites, Finset.mem_image, Finset.mem_product, Finset.mem_range] at h
  obtain ⟨z, ⟨h1, h2⟩, rfl⟩ := h
  exact ⟨z.1, z.2, h1, h2, rfl⟩

private theorem mem_piece {w : ℕ} {R : Rectangle w} {axis : Bool} {x : Site w w}
    (h : x ∈ R.sites) :
    ∃ i n : ℕ, i < R.axisLength axis ∧ n < R.axisLength (!axis) ∧
      x = R.origin + (if axis then ((i : ZMod w), (n : ZMod w))
        else ((n : ZMod w), (i : ZMod w))) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_sites h
  cases axis
  · exact ⟨b, a, hb, ha, rfl⟩
  · exact ⟨a, b, ha, hb, rfl⟩

private theorem mem_outer {w : ℕ} {R : Rectangle w} {axis : Bool} {κ : ℕ} {x : Site w w}
    (h : x ∈ R.outerStrips axis κ) :
    ∃ (i : ℤ) (n : ℕ), (-(2 * (κ : ℤ)) ≤ i ∧ i ≤ -(κ : ℤ) - 1 ∨
        (R.axisLength axis : ℤ) + κ ≤ i ∧ i ≤ (R.axisLength axis : ℤ) + 2 * κ - 1) ∧
      n < R.axisLength (!axis) ∧
      x = R.origin + (if axis then ((i : ZMod w), (n : ZMod w))
        else ((n : ZMod w), (i : ZMod w))) := by
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_sites h
    cases axis
    · simp only [Rectangle.slice, Rectangle.shiftNormal, Rectangle.axisLength,
        Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
      refine ⟨-(2 * (κ : ℤ)) + b, a, .inl ⟨by omega, by omega⟩, by simpa using ha, ?_⟩
      ext <;> simp [add_assoc]
    · simp only [Rectangle.slice, Rectangle.shiftNormal, Rectangle.axisLength,
        ↓reduceIte] at ha hb ⊢
      refine ⟨-(2 * (κ : ℤ)) + a, b, .inl ⟨by omega, by omega⟩, by simpa using hb, ?_⟩
      ext <;> simp [add_assoc]
  · obtain ⟨a, b, ha, hb, rfl⟩ := mem_sites h
    cases axis
    · simp only [Rectangle.slice, Rectangle.axisLength, Bool.false_eq_true, ↓reduceIte] at ha hb ⊢
      refine ⟨(R.height : ℤ) + κ + b, a, .inr ⟨by omega, by omega⟩, by simpa using ha, ?_⟩
      ext <;> simp [add_assoc]
    · simp only [Rectangle.slice, Rectangle.axisLength, ↓reduceIte] at ha hb ⊢
      refine ⟨(R.width : ℤ) + κ + a, b, .inr ⟨by omega, by omega⟩, by simpa using hb, ?_⟩
      ext <;> simp [add_assoc]

/-- The normal and tangential sizes of a ring side. -/
private theorem ringSide_length {w : ℕ} (D : Rectangle w) (s κ : ℕ) (j : Fin 4) :
    (D.ringSide s κ κ j).axisLength (nfirst j) = κ ∧
      (D.ringSide s κ κ j).axisLength (!nfirst j) = tlen D j + 2 * s - 6 * κ := by
  fin_cases j <;> simp [Rectangle.ringSide, Rectangle.axisLength, nfirst, tlen]

/-- A site with normal index `i` and tangential index `n` on a ring side lies at the depth
fixed by `i`. -/
private theorem depth_of_index {w : ℕ} (D : Rectangle w) {s κ n : ℕ} (hs : 3 * κ ≤ s)
    (hκ : 1 ≤ κ) (j : Fin 4) (i : ℤ) (hn : n < tlen D j + 2 * s - 6 * κ) {x : Site w w}
    (hx : x = (D.ringSide s κ κ j).origin + (if nfirst j then ((i : ZMod w), (n : ZMod w))
        else ((n : ZMod w), (i : ZMod w)))) :
    Depth D j s κ x (![(s : ℤ) + κ - 1 - i, s + i, (s : ℤ) + κ - 1 - i, s + i] j) := by
  have h1 : ((s + κ - 1 : ℕ) : ZMod w) = (s : ZMod w) + κ - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h2 : ∀ a : ℕ, ((a + s - 1 : ℕ) : ZMod w) = (a : ZMod w) + s - 1 := by
    intro a
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  refine ⟨3 * (κ : ℤ) - s + n, by omega, by omega, ?_⟩
  rw [hx]
  fin_cases j <;>
    simp only [Rectangle.ringSide, nfirst, nbase, nsgn, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, Nat.reduceLeDiff, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte] <;>
    ext <;> simp only [Prod.fst_add, Prod.snd_add, h1, h2] <;> push_cast <;> ring

/-- A piece of a ring side lies at depths `s ≤ d < s + κ`. -/
theorem depth_of_mem_sites {w : ℕ} (D : Rectangle w) {s κ : ℕ} (hs : 3 * κ ≤ s) (hκ : 1 ≤ κ)
    (j : Fin 4) {x : Site w w} (hx : x ∈ (D.ringSide s κ κ j).sites) :
    ∃ d : ℤ, (s : ℤ) ≤ d ∧ d ≤ s + κ - 1 ∧ Depth D j s κ x d := by
  obtain ⟨i, n, hi, hn, e⟩ := mem_piece (axis := nfirst j) hx
  rw [(ringSide_length D s κ j).1] at hi
  rw [(ringSide_length D s κ j).2] at hn
  refine ⟨_, ?_, ?_, depth_of_index D hs hκ j i hn (by simpa using e)⟩ <;>
    fin_cases j <;> simp <;> omega

/-- The outer strips of a ring side lie at depths `[s - 2κ, s - κ)` and `[s + 2κ, s + 3κ)`. -/
theorem depth_of_mem_outer {w : ℕ} (D : Rectangle w) {s κ : ℕ} (hs : 3 * κ ≤ s) (hκ : 1 ≤ κ)
    (j : Fin 4) {x : Site w w} (hx : x ∈ (D.ringSide s κ κ j).outerStrips (nfirst j) κ) :
    ∃ d : ℤ, ((s : ℤ) - 2 * κ ≤ d ∧ d ≤ s - κ - 1 ∨ (s : ℤ) + 2 * κ ≤ d ∧ d ≤ s + 3 * κ - 1) ∧
      Depth D j s κ x d := by
  obtain ⟨i, n, hi, hn, e⟩ := mem_outer hx
  rw [(ringSide_length D s κ j).1] at hi
  rw [(ringSide_length D s κ j).2] at hn
  refine ⟨_, ?_, depth_of_index D hs hκ j i hn e⟩
  fin_cases j <;> simp <;> omega

/-- The sites of the window of side `j` at radius `s`: the piece and its outer strips. -/
@[expose]
def window {w : ℕ} (D : Rectangle w) (s κ : ℕ) (j : Fin 4) : Finset (Site w w) :=
  (D.ringSide s κ κ j).sites ∪ (D.ringSide s κ κ j).outerStrips (nfirst j) κ

/-- A window lies at depths `s - 2κ ≤ d < s + 3κ`. -/
theorem depth_of_mem_window {w : ℕ} (D : Rectangle w) {s κ : ℕ} (hs : 3 * κ ≤ s) (hκ : 1 ≤ κ)
    (j : Fin 4) {x : Site w w} (hx : x ∈ window D s κ j) :
    ∃ d : ℤ, (s : ℤ) - 2 * κ ≤ d ∧ d ≤ s + 3 * κ - 1 ∧ Depth D j s κ x d := by
  rcases Finset.mem_union.1 hx with hx | hx
  · obtain ⟨d, h1, h2, h⟩ := depth_of_mem_sites D hs hκ j hx
    exact ⟨d, by omega, by omega, h⟩
  · obtain ⟨d, h1, h⟩ := depth_of_mem_outer D hs hκ j hx
    exact ⟨d, by omega, by omega, h⟩

/-- A piece and its outer strips are `κ` steps apart in the normal coordinate. -/
theorem bands_piece {w : ℕ} (D : Rectangle w) {s κ : ℕ} (hs : 3 * κ ≤ s) (hκ : 1 ≤ κ)
    (hw : 5 * κ ≤ w) (j : Fin 4) :
    CountBandsSeparated κ (D.ringSide s κ κ j).sites
      ((D.ringSide s κ κ j).outerStrips (nfirst j) κ) := by
  refine bands_of_depth κ _ _ (nfirst j)
    ((if nfirst j then D.origin.1 else D.origin.2) + (nbase D j : ZMod w)) (nsgn j) (nsgn_eq j)
    s (s + κ - 1) (s + 2 * κ) (s - κ - 1 + w) ?_ ?_ (by omega) (by omega) (by omega) (by omega)
  · intro x hx
    obtain ⟨d, h1, h2, h⟩ := depth_of_mem_sites D hs hκ j hx
    exact ⟨d, h1, h2, h.coord⟩
  · intro x hx
    obtain ⟨d, h1 | h1, h⟩ := depth_of_mem_outer D hs hκ j hx
    · refine ⟨d + w, by omega, by omega, ?_⟩
      rw [h.coord]
      push_cast
      rw [ZMod.natCast_self]
      ring
    · exact ⟨d, by omega, by omega, h.coord⟩

private theorem mem_expand {w : ℕ} (D : Rectangle w) (p : ℕ) (a b : ℤ) (ha : -(p : ℤ) ≤ a)
    (ha' : a < (D.width : ℤ) + p) (hb : -(p : ℤ) ≤ b) (hb' : b < (D.height : ℤ) + p) :
    D.origin + ((a : ZMod w), (b : ZMod w)) ∈ (D.expand p).sites := by
  simp only [Rectangle.sites, Rectangle.expand, Finset.mem_image, Finset.mem_product,
    Finset.mem_range]
  refine ⟨((a + p).toNat, (b + p).toNat), ⟨by omega, by omega⟩, ?_⟩
  have cast : ∀ {n : ℕ} {z : ℤ}, (n : ℤ) = z → (n : ZMod w) = (z : ZMod w) := by
    intro n z h
    rw [← h, Int.cast_natCast]
  rw [cast (n := (a + p).toNat) (z := a + p) (by omega),
    cast (n := (b + p).toNat) (z := b + p) (by omega)]
  ext <;> simp

private theorem intCast_ne {w : ℕ} {a b : ℤ} (h : a < b) (h' : b < a + w) :
    (a : ZMod w) ≠ (b : ZMod w) := by
  intro e
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e
  have := Int.le_of_dvd (by omega) e
  omega

/-- A site of a window at depth `l ≤ d < l + b` lies in the annulus. -/
theorem mem_ring_of_depth {w : ℕ} (D : Rectangle w) {s κ l b r : ℕ} {j : Fin 4} {x : Site w w}
    {d : ℤ} (h : Depth D j s κ x d) (hκ : (s : ℤ) - 2 * κ ≤ d) (hl : 1 ≤ l)
    (hld : (l : ℤ) ≤ d) (hdb : d ≤ (l : ℤ) + b - 1) (hlr : l + b ≤ r)
    (hw : D.longest + 4 * r ≤ w) : x ∈ D.ring l b := by
  have hwid : D.width ≤ D.longest := le_max_left _ _
  have hhei : D.height ≤ D.longest := le_max_right _ _
  obtain ⟨u, hu1, hu2, hx⟩ := h
  rw [Rectangle.ring, Finset.mem_sdiff]
  constructor
  · rw [hx]
    fin_cases j <;> simp [nfirst, nbase, nsgn, tlen] at hu2 ⊢ <;>
      [ (have := mem_expand D (l + b - 1) u (-d) (by omega) (by omega) (by omega) (by omega));
        (have := mem_expand D (l + b - 1) u (D.height - 1 + d)
          (by omega) (by omega) (by omega) (by omega));
        (have := mem_expand D (l + b - 1) (-d) u (by omega) (by omega) (by omega) (by omega));
        (have := mem_expand D (l + b - 1) (D.width - 1 + d) u
          (by omega) (by omega) (by omega) (by omega)) ] <;>
      simpa using this
  · intro hin
    obtain ⟨α, β, hα, hβ, e⟩ := mem_sites hin
    simp only [Rectangle.expand] at hα hβ e
    have e' := congrArg (fun y : Site w w => if nfirst j then y.1 else y.2) (hx.symm.trans e)
    fin_cases j
    all_goals
      simp [nfirst, nbase, nsgn] at e'
    · refine intCast_ne (w := w) (a := -d) (b := (β : ℤ) - (l - 1 : ℕ)) (by omega) (by omega) ?_
      push_cast [Nat.cast_sub hl] at e' ⊢
      linear_combination e'
    · refine intCast_ne (w := w) (a := (β : ℤ) - (l - 1 : ℕ)) (b := D.height - 1 + d)
        (by omega) (by omega) ?_
      push_cast [Nat.cast_sub hl] at e' ⊢
      linear_combination -e'
    · refine intCast_ne (w := w) (a := -d) (b := (α : ℤ) - (l - 1 : ℕ)) (by omega) (by omega) ?_
      push_cast [Nat.cast_sub hl] at e' ⊢
      linear_combination e'
    · refine intCast_ne (w := w) (a := (α : ℤ) - (l - 1 : ℕ)) (b := D.width - 1 + d)
        (by omega) (by omega) ?_
      push_cast [Nat.cast_sub hl] at e' ⊢
      linear_combination -e'

/-- The annulus lies in one square of side `D.longest + 2 r`. -/
theorem ring_subset_square {w : ℕ} (D : Rectangle w) {l b r : ℕ} (hlr : l + b ≤ r) :
    D.ring l b ⊆ square (D.expand (l + b - 1)).origin (D.longest + 2 * r) := by
  have hwid : D.width ≤ D.longest := le_max_left _ _
  have hhei : D.height ≤ D.longest := le_max_right _ _
  intro x hx
  rw [Rectangle.ring, Finset.mem_sdiff] at hx
  obtain ⟨α, β, hα, hβ, rfl⟩ := mem_sites hx.1
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  refine ⟨(α, β), ⟨?_, ?_⟩, rfl⟩
  all_goals
    simp only [Rectangle.expand] at hα hβ
    omega

/-- A window between the two ends of the annulus lies in the annulus. -/
theorem window_subset_ring {w : ℕ} (D : Rectangle w) {s κ l b r : ℕ} (hs : 3 * κ ≤ s)
    (hκ : 1 ≤ κ) (hl : 1 ≤ l) (hls : l + 2 * κ ≤ s) (hsb : s + 3 * κ ≤ l + b) (hlr : l + b ≤ r)
    (hw : D.longest + 4 * r ≤ w) (j : Fin 4) : window D s κ j ⊆ D.ring l b := by
  intro x hx
  obtain ⟨d, h1, h2, h⟩ := depth_of_mem_window D hs hκ j hx
  exact mem_ring_of_depth D h h1 hl (by omega) (by omega) hlr hw

/-- Windows of the inner rings: the window of pair `i` is separated from all later ones. -/
theorem bands_inner {w : ℕ} (D : Rectangle w) {κ σ l b m i r : ℕ} (j : Fin 4) (hκ : 1 ≤ κ)
    (hσ : 10 * κ ≤ σ) (hl : 3 * κ ≤ l) (hb : (m + 2) * σ ≤ b) (hlr : l + b ≤ r)
    (hw : 4 * r ≤ w) (hi : i < m) :
    CountBandsSeparated (σ - 5 * κ) (window D (l + (i + 1) * σ) κ j)
      ((Finset.Ico (i + 1) m).biUnion fun k => window D (l + (k + 1) * σ) κ j) := by
  have him : (i + 1) * σ ≤ m * σ := Nat.mul_le_mul_right σ (by omega)
  have hm2 : (m + 2) * σ = m * σ + 2 * σ := by ring
  have hm1 : (((m + 1) * σ : ℕ) : ℤ) = (m * σ : ℕ) + σ := by push_cast; ring
  refine bands_of_depth _ _ _ (nfirst j)
    ((if nfirst j then D.origin.1 else D.origin.2) + (nbase D j : ZMod w)) (nsgn j) (nsgn_eq j)
    (((l + (i + 1) * σ : ℕ) : ℤ) - 2 * κ) (((l + (i + 1) * σ : ℕ) : ℤ) + 3 * κ - 1)
    (((l + (i + 1) * σ : ℕ) : ℤ) + σ - 2 * κ) (((l + (m + 1) * σ : ℕ) : ℤ) + 3 * κ - 1)
    ?_ ?_ (by omega) (by omega) (by omega) (by omega)
  · intro x hx
    obtain ⟨d, h1, h2, h⟩ := depth_of_mem_window D (by omega) hκ j hx
    exact ⟨d, h1, h2, h.coord⟩
  · intro x hx
    obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.1 hx
    rw [Finset.mem_Ico] at hk
    obtain ⟨d, h1, h2, h⟩ := depth_of_mem_window D (by omega) hκ j hx
    have hk1 : (i + 1) * σ + σ ≤ (k + 1) * σ := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right σ (by omega)
    have hk2 : (k + 1) * σ ≤ m * σ := Nat.mul_le_mul_right σ (by omega)
    exact ⟨d, by omega, by omega, h.coord⟩

/-- Windows of the outer rings: the window of pair `i` is separated from all later ones. -/
theorem bands_outer {w : ℕ} (D : Rectangle w) {κ σ l b m i r : ℕ} (j : Fin 4) (hκ : 1 ≤ κ)
    (hσ : 10 * κ ≤ σ) (hl : 3 * κ ≤ l) (hb : (m + 2) * σ ≤ b) (hlr : l + b ≤ r)
    (hw : 4 * r ≤ w) (hi : i < m) :
    CountBandsSeparated (σ - 5 * κ) (window D (l + b - (i + 1) * σ - κ) κ j)
      ((Finset.Ico (i + 1) m).biUnion fun k => window D (l + b - (k + 1) * σ - κ) κ j) := by
  have him : (i + 1) * σ ≤ m * σ := Nat.mul_le_mul_right σ (by omega)
  have hm2 : (m + 2) * σ = m * σ + 2 * σ := by ring
  have hm1 : (((m + 1) * σ : ℕ) : ℤ) = (m * σ : ℕ) + σ := by push_cast; ring
  have hs : ((l + b - (i + 1) * σ - κ : ℕ) : ℤ) = l + b - ((i + 1) * σ : ℕ) - κ := by omega
  refine bands_of_depth _ _ _ (nfirst j)
    ((if nfirst j then D.origin.1 else D.origin.2) + (nbase D j : ZMod w)) (nsgn j) (nsgn_eq j)
    (((l + b - (i + 1) * σ - κ : ℕ) : ℤ) - 2 * κ)
    (((l + b - (i + 1) * σ - κ : ℕ) : ℤ) + 3 * κ - 1)
    ((l : ℤ) + b - ((m + 1) * σ : ℕ) - 3 * κ + w)
    (((l + b - (i + 1) * σ - κ : ℕ) : ℤ) - σ + 3 * κ - 1 + w)
    ?_ ?_ (by omega) (by omega) (by omega) (by omega)
  · intro x hx
    obtain ⟨d, h1, h2, h⟩ := depth_of_mem_window D (by omega) hκ j hx
    exact ⟨d, h1, h2, h.coord⟩
  · intro x hx
    obtain ⟨k, hk, hx⟩ := Finset.mem_biUnion.1 hx
    rw [Finset.mem_Ico] at hk
    have hk1 : (i + 1) * σ + σ ≤ (k + 1) * σ := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right σ (by omega)
    have hk2 : (k + 1) * σ ≤ m * σ := Nat.mul_le_mul_right σ (by omega)
    obtain ⟨d, h1, h2, h⟩ := depth_of_mem_window D (by omega) hκ j hx
    refine ⟨d + w, by omega, by omega, ?_⟩
    rw [h.coord]
    push_cast
    rw [ZMod.natCast_self]
    ring

end SigmaModel.GapPairsFail
