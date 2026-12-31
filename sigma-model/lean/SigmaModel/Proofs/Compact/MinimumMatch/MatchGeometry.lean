module

public import SigmaModel.Proofs.Compact.MinimumMatch.BlockDistance
public import SigmaModel.Statements.Compact.Kernels
public import SigmaModel.Proofs.Compact.MinimumMatch.Neighbourhood

/-!
# Geometry of the lifted patch comparison, P2:L971–978, L1055–1068.
-/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

/-- In a coordinate with enough distance from the cut, a nearby torus
coordinate lies in the ordinary interval of representatives. -/
theorem val_close_of_margin {R : ℕ} [NeZero R] (a b : ZMod R) (s : ℕ)
    (ha : s ≤ a.val) (ha' : a.val + s < R) (h : (b - a).valMinAbs.natAbs ≤ s) :
    (b.val : ℤ) - a.val ∈ Set.Icc (-(s : ℤ)) s := by
  have hb := ZMod.val_lt b
  have ha₀ := ZMod.val_lt a
  rcases le_total a.val b.val with hle | hle
  · rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub hle] at h
    rcases min_le_iff.mp h with h | h
    · constructor <;> omega
    · omega
  · rw [← neg_sub a b, ZMod.natAbs_valMinAbs_neg,
      ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub hle] at h
    rcases min_le_iff.mp h with h | h
    · constructor <;> omega
    · omega

/-- The width is the increment of the literal cut interval start. -/
theorem width_eq_start_sub (g : Grid) (Y : ℕ) :
    axisStart g.L g.remainder (Y + 1) = axisStart g.L g.remainder Y + g.width Y := by
  unfold axisStart Grid.width
  rw [Nat.mul_succ]
  split <;> omega

/-- Every legal block has coordinates in the literal interval, and every
representative in the interval has that block index. -/
theorem axis_cast_index (g : Grid) (hg : g.Legal) (Y : ZMod g.coarse)
    (d : ℕ) (hd : d < g.width Y.val) :
    axisIndex g.L g.remainder
      ((axisStart g.L g.remainder Y.val + d : ℕ) : ZMod g.fine).val = Y.val := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hs : StrictMono (axisStart g.L g.remainder) := by
    intro a b h
    unfold axisStart
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h hL)
      (min_le_min_right _ h.le)
  have hEnd : axisStart g.L g.remainder g.coarse = g.fine := by
    unfold axisStart
    rw [min_eq_right hg.2.2.2.2]
    unfold Grid.remainder
    have := hg.2.2.1
    omega
  have hY := ZMod.val_lt Y
  have h := hs.monotone (show Y.val + 1 ≤ g.coarse by omega)
  rw [hEnd, width_eq_start_sub] at h
  have hval : axisStart g.L g.remainder Y.val + d < g.fine := by omega
  rw [ZMod.val_natCast_of_lt hval]
  exact axis_eq hL (by omega) (by rw [width_eq_start_sub]; omega)

/-- The fine spin with a prescribed offset in a legal block. -/
@[expose] def fineAt (g : Grid) (Y : g.Y) (d : ℕ × ℕ) : g.X :=
  ((axisStart g.L g.remainder Y.1.val + d.1 : ℕ),
   (axisStart g.L g.remainder Y.2.val + d.2 : ℕ))

theorem fineAt_index (g : Grid) (hg : g.Legal) (Y : g.Y) (d : ℕ × ℕ)
    (hd : d.1 < g.width Y.1.val ∧ d.2 < g.width Y.2.val) :
    g.index (fineAt g Y d) = Y := by
  apply Prod.ext
  · change (axisIndex g.L g.remainder
      ((axisStart g.L g.remainder Y.1.val + d.1 : ℕ) : ZMod g.fine).val : ZMod g.coarse) = Y.1
    rw [axis_cast_index g hg Y.1 d.1 hd.1, ZMod.natCast_zmod_val]
  · change (axisIndex g.L g.remainder
      ((axisStart g.L g.remainder Y.2.val + d.2 : ℕ) : ZMod g.fine).val : ZMod g.coarse) = Y.2
    rw [axis_cast_index g hg Y.2 d.2 hd.2, ZMod.natCast_zmod_val]

@[expose] def offset (g : Grid) (x : g.X) : ℕ × ℕ :=
  (x.1.val - axisStart g.L g.remainder (g.index x).1.val,
   x.2.val - axisStart g.L g.remainder (g.index x).2.val)

theorem offset_bound (g : Grid) (hg : g.Legal) (x : g.X) :
    (offset g x).1 < g.width (g.index x).1.val ∧
      (offset g x).2 < g.width (g.index x).2.val := by
  have h0 := partition_index g hg x 0
  have h1 := partition_index g hg x 1
  simp only [ite_true, one_ne_zero, ite_false] at h0 h1
  rw [width_eq_start_sub] at h0 h1
  dsimp only [offset]
  omega

theorem fineAt_offset (g : Grid) (hg : g.Legal) (x : g.X) :
    fineAt g (g.index x) (offset g x) = x := by
  have h0 := (partition_index g hg x 0).1
  have h1 := (partition_index g hg x 1).1
  simp only [ite_true, one_ne_zero, ite_false] at h0 h1
  apply Prod.ext
  · simp [fineAt, offset, Nat.add_sub_of_le h0]
  · simp [fineAt, offset, Nat.add_sub_of_le h1]

/-- The representative of one coordinate of a site. -/
@[expose] def axisVal {R : ℕ} (x : Site R R) (j : Fin 2) : ℕ :=
  if j = 0 then x.1.val else x.2.val

theorem coord_close {R : ℕ} [NeZero R] (o y : Site R R) (j : Fin 2) (r : ℕ)
    (h : siteDist o y ≤ r) (h₁ : r ≤ axisVal o j) (h₂ : axisVal o j + r < R) :
    (axisVal y j : ℤ) - axisVal o j ∈ Set.Icc (-(r : ℤ)) r := by
  fin_cases j
  · simp only [axisVal, Fin.zero_eta, ite_true] at *
    apply val_close_of_margin o.1 y.1 r h₁ h₂
    rw [← neg_sub o.1 y.1, ZMod.natAbs_valMinAbs_neg]
    exact (Nat.le_add_right _ _).trans h
  · simp only [axisVal, Fin.mk_one, one_ne_zero, ite_false] at *
    apply val_close_of_margin o.2 y.2 r h₁ h₂
    rw [← neg_sub o.2 y.2, ZMod.natAbs_valMinAbs_neg]
    exact (Nat.le_add_left _ _).trans h

/-- Away from a cut, the axis intervals all have their regular length. -/
theorem matched_regular_axis {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hsame : m.sameGrid = false → g'.remainder = 0)
    (Y : neighbourhood ({o} : Finset g.Y) s) (hY : siteDist o Y ≤ r) (j : Fin 2)
    (htrans : m.sameGrid = false ∨ m.sign j ≠ 1 ∨ m.shift j ≠ 0) :
    g.remainder ≤ axisVal (Y : g.Y) j ∧
      g'.remainder ≤ axisVal (m.equiv Y : g'.Y) j := by
  have hm := m.margin o (Finset.mem_singleton_self _) j htrans
  have hm' : s + 1 ≤ axisVal o j ∧ axisVal o j + s + 2 ≤ g.coarse := by
    fin_cases j <;> simpa [axisVal] using hm
  have hcl := coord_close o Y j r hY (by omega) (by omega)
  have hr₀ := hg.2.2.2.1
  have ha : g.remainder ≤ axisVal (Y : g.Y) j := by
    obtain ⟨ha, _⟩ := hcl
    omega
  refine ⟨ha, ?_⟩
  cases hsg : m.sameGrid
  · rw [hsame hsg]; exact Nat.zero_le _
  · have htr : m.sign j ≠ 1 ∨ m.shift j ≠ 0 := by
      rcases htrans with h | h
      · simp [hsg] at h
      · exact h
    have hmargin := m.target_margin o' (Finset.mem_singleton_self _) j hsg htr
    have hmarg : s + 1 ≤ axisVal o' j ∧ axisVal o' j + s + 2 ≤ g'.coarse := by
      fin_cases j <;> simpa [axisVal] using hmargin
    have hd : siteDist o' (m.equiv Y) ≤ r := (singleton_match_dist m Y).trans_le hY
    have hclose := coord_close o' (m.equiv Y) j r hd (by omega) (by omega)
    have hr' := hg'.2.2.2.1
    obtain ⟨hcl, _⟩ := hclose
    omega

/-- Every block within the comparison patch has the same width as its image. -/
theorem matched_width {g g' : Grid} (hg : g.Legal) (hg' : g'.Legal)
    {o : g.Y} {o' : g'.Y} {r s : ℕ} (hr : r + g.L ≤ s)
    (m : Match ({o} : Finset g.Y) ({o'} : Finset g'.Y) s)
    (hl : g.L = g'.L) (hf : m.sameGrid = true → g.fine = g'.fine)
    (hsame : m.sameGrid = false → g'.remainder = 0)
    (Y : neighbourhood ({o} : Finset g.Y) s) (hY : siteDist o Y ≤ r) (j : Fin 2) :
    g.width (axisVal (Y : g.Y) j) = g'.width (axisVal (m.equiv Y : g'.Y) j) := by
  by_cases h : m.sameGrid = false ∨ m.sign j ≠ 1 ∨ m.shift j ≠ 0
  · obtain ⟨h₁, h₂⟩ := matched_regular_axis hg hg' hr m hl hsame Y hY j h
    simp [Grid.width, hl, not_lt_of_ge h₁, not_lt_of_ge h₂]
  · have hsg : m.sameGrid = true := by cases hsg : m.sameGrid <;> simp_all
    have hsign : m.sign j = 1 := by tauto
    have hshift : m.shift j = 0 := by tauto
    have hrem : g.remainder = g'.remainder := by
      unfold Grid.remainder
      rw [hf hsg, hl, m.same_side hsg]
    have hcoord := m.coordinate Y j
    simp only [hsg, ite_true, hsign, hshift, one_mul, add_zero] at hcoord
    have he : axisVal (m.equiv Y : g'.Y) j = axisVal (Y : g.Y) j := by
      have hInt : (axisVal (m.equiv Y : g'.Y) j : ℤ) = axisVal (Y : g.Y) j := by
        fin_cases j
        · change ((m.equiv Y).val.1.val : ℤ) = Y.val.1.val
          exact hcoord
        · change ((m.equiv Y).val.2.val : ℤ) = Y.val.2.val
          exact hcoord
      omega
    simp [Grid.width, he, hl, hrem]

theorem fineAt_val {g : Grid} (hg : g.Legal) (Y : ZMod g.coarse) (d : ℕ)
    (hd : d < g.width Y.val) :
    ((axisStart g.L g.remainder Y.val + d : ℕ) : ZMod g.fine).val =
      axisStart g.L g.remainder Y.val + d := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have hs : StrictMono (axisStart g.L g.remainder) := by
    intro a b h
    unfold axisStart
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h hL)
      (min_le_min_right _ h.le)
  have hEnd : axisStart g.L g.remainder g.coarse = g.fine := by
    unfold axisStart
    rw [min_eq_right hg.2.2.2.2]
    unfold Grid.remainder
    have := hg.2.2.1
    omega
  have hY := ZMod.val_lt Y
  have h := hs.monotone (show Y.val + 1 ≤ g.coarse by omega)
  rw [hEnd, width_eq_start_sub] at h
  exact ZMod.val_natCast_of_lt (by omega)

theorem offset_fineAt (g : Grid) (hg : g.Legal) (Y : g.Y) (d : ℕ × ℕ)
    (hd : d.1 < g.width Y.1.val ∧ d.2 < g.width Y.2.val) :
    offset g (fineAt g Y d) = d := by
  dsimp only [offset]
  rw [fineAt_index g hg Y d hd]
  apply Prod.ext
  · show (fineAt g Y d).1.val - axisStart g.L g.remainder Y.1.val = d.1
    rw [fineAt, fineAt_val hg Y.1 d.1 hd.1]
    omega
  · show (fineAt g Y d).2.val - axisStart g.L g.remainder Y.2.val = d.2
    rw [fineAt, fineAt_val hg Y.2 d.2 hd.2]
    omega

/-- A block consists exactly of its admissible local offsets. -/
@[expose] noncomputable def blockOffsetEquiv (g : Grid) (hg : g.Legal) (Y : g.Y) :
    g.block Y ≃ Fin (g.width Y.1.val) × Fin (g.width Y.2.val) := by
  let f (x : g.block Y) : Fin (g.width Y.1.val) × Fin (g.width Y.2.val) :=
    let he : g.index x.val = Y := (Finset.mem_filter.mp x.property).2
    let hd := offset_bound g hg x.val
    ⟨⟨(offset g x.val).1, by simpa only [he] using hd.1⟩,
      ⟨(offset g x.val).2, by simpa only [he] using hd.2⟩⟩
  let inv (d : Fin (g.width Y.1.val) × Fin (g.width Y.2.val)) : g.block Y :=
    ⟨fineAt g Y (d.1.val, d.2.val), by
      rw [Grid.block, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fineAt_index g hg Y _ ⟨d.1.isLt, d.2.isLt⟩⟩⟩
  exact ⟨f, inv, fun x => by
    apply Subtype.ext
    dsimp [inv, f]
    have he : g.index x.val = Y := (Finset.mem_filter.mp x.property).2
    have h := fineAt_offset g hg x.val
    rw [he] at h
    exact h, fun d => by
    apply Prod.ext
    · apply Fin.ext
      change (offset g (fineAt g Y (d.1.val, d.2.val))).1 = d.1.val
      rw [offset_fineAt g hg Y _ ⟨d.1.isLt, d.2.isLt⟩]
    · apply Fin.ext
      change (offset g (fineAt g Y (d.1.val, d.2.val))).2 = d.2.val
      rw [offset_fineAt g hg Y _ ⟨d.1.isLt, d.2.isLt⟩]⟩

end SigmaModel.CompactMinimumComparison

