module

public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Torus
public import YMFlow.M1.Defs.Gauge
import YMFlow.Lib.Misc.Misc07
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Taylor.Taylor03
import YMFlow.Lib.Taylor.Taylor07
public import YMFlow.Lib.Taylor.Taylor10

/-!
# SmallFine, helper: the cells of the fine torus and the path products `π_x`

Facts about `cellBase`, `cellOff`, `coarsePt` and `inTreeT` on the torus of side `Lf = b Lc` (the
cells `by + {0,…,b-1}⁴`), the path product `ptree` from `by` to `x` in the cell of `x`, an induction
principle along the tree, and the cube `Ỹ` which contains the neighbourhoods of the cells of `Y`
(note:1509).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.SmallFine

variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem ptree_zero (h : (Lf : ℕ) = b * Lc) (U : Field (Torus Lf) (SU N)) (x : Pt (Torus Lf))
    (hx : cellOff b x = 0) : Lib.Taylor.ptree (Lc := Lc) h U x = 1 := by
  simp only [Lib.Taylor.ptree, hx, Lib.Misc.pathProd_zero]

/-- Induction along the tree of the cells: a property of the points of the fine torus which holds
at the corners `by` of the cells and is preserved by the tree links holds everywhere. -/
theorem ptree_induct (h : (Lf : ℕ) = b * Lc) (Pr : Pt (Torus Lf) → Prop)
    (h0 : ∀ x, cellOff b x = 0 → Pr x)
    (hs : ∀ x i, inTreeT b (x, i) → Pr x → Pr (x + (unit i : Pt (Torus Lf)))) :
    ∀ x, Pr x := by
  have key : ∀ (n : ℕ) (x : Pt (Torus Lf)), ∑ α, (x α).val % b = n → Pr x := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have h0' : ∀ α, (x α).val % b = 0 := fun α =>
        (Finset.sum_eq_zero_iff.1 hx) α (Finset.mem_univ _)
      apply h0
      funext α
      simp [cellOff, h0' α]
    | succ n ih =>
      intro x hx
      classical
      have hne : (Finset.univ.filter fun α : Dir => (x α).val % b ≠ 0).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
        have : ∑ α, (x α).val % b = 0 := Finset.sum_eq_zero fun α hα => by
          simpa using hempty hα
        omega
      set i := (Finset.univ.filter fun α : Dir => (x α).val % b ≠ 0).max' hne with hi_def
      have hi : (x i).val % b ≠ 0 :=
        (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
      have hgt : ∀ l, i < l → (x l).val % b = 0 := fun l hl => by
        by_contra hc
        have := Finset.le_max' (Finset.univ.filter fun α : Dir => (x α).val % b ≠ 0) l
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
        exact absurd hl (not_lt.2 this)
      obtain ⟨hx0, hmod, hother⟩ := Lib.Misc.pred_point h x i hi
      set x₀ := x - (unit i : Pt (Torus Lf)) with hx₀
      have hlt : (x₀ i).val % b + 1 < b := by
        have := Nat.mod_lt (x i).val (Lib.Misc.b_pos h)
        omega
      have htree : inTreeT b (x₀, i) := (Lib.Taylor.inTreeT_iff _ _).2 ⟨hlt, fun l hl => by
        rw [hother l (ne_of_gt hl)]
        exact hgt l hl⟩
      have hsum : ∑ α, (x₀ α).val % b = n := by
        have e1 := Finset.add_sum_erase Finset.univ (fun α => (x α).val % b) (Finset.mem_univ i)
        have e2 := Finset.add_sum_erase Finset.univ (fun α => (x₀ α).val % b) (Finset.mem_univ i)
        have e3 : ∑ α ∈ Finset.univ.erase i, (x₀ α).val % b =
            ∑ α ∈ Finset.univ.erase i, (x α).val % b :=
          Finset.sum_congr rfl fun α hα => by rw [hother α (Finset.ne_of_mem_erase hα)]
        omega
      have := hs x₀ i htree (ih x₀ hsum)
      rwa [hx0] at this
  exact fun x => key _ x rfl

/-! ## Points of the cells -/

theorem val_cell (h : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) (r : Pt ℕ) (hr : ∀ α, r α < b)
    (α : Dir) :
    ((coarsePt h y + fun α => ((r α : ℕ) : Torus Lf)) α).val = b * (y α).val + r α := by
  have hlt : (y α).val < (Lc : ℕ) := ZMod.val_lt _
  have hb := hr α
  have : b * (y α).val + r α < (Lf : ℕ) := by
    rw [h]
    calc b * (y α).val + r α < b * (y α).val + b := by omega
      _ = b * ((y α).val + 1) := by ring
      _ ≤ b * Lc := Nat.mul_le_mul_left _ hlt
  have e : (coarsePt h y + fun α => ((r α : ℕ) : Torus Lf)) α = ((b * (y α).val + r α : ℕ) : Torus Lf) := by
    simp [coarsePt]
  rw [e]
  exact ZMod.val_natCast_of_lt this

theorem cellBase_cell (h : (Lf : ℕ) = b * Lc) (y : Pt (Torus Lc)) (r : Pt ℕ) (hr : ∀ α, r α < b) :
    cellBase b (coarsePt h y + fun α => ((r α : ℕ) : Torus Lf)) = y := by
  have hb := Lib.Misc.b_pos h
  funext α
  simp only [cellBase, val_cell h y r hr α, Nat.mul_add_div hb, Nat.div_eq_of_lt (hr α), add_zero]
  exact ZMod.natCast_zmod_val _

/-- If `x` lies in a cell `by`, `y ∈ Y`, then the coarse point of its cell is `y`, in the cube. -/
theorem inCube_cellBase {o : Pt (Torus Lc)} {R : ℕ} (h : (Lf : ℕ) = b * Lc) {x : Pt (Torus Lf)}
    (hx : InCellsT h o R x) : InCubeT o R (cellBase b x : Pt (Torus Lc)) := by
  obtain ⟨y, hy, r, hr, rfl⟩ := hx
  rw [cellBase_cell h y r hr]
  exact hy

/-- The cell of `x + e_i`: the same cell, or the next one, `y + e_i`. -/
theorem cellBase_unit_cases (h : (Lf : ℕ) = b * Lc) (x : Pt (Torus Lf)) (i : Dir) :
    cellBase b (x + (unit i : Pt (Torus Lf))) = (cellBase b x : Pt (Torus Lc)) ∨
    cellBase b (x + (unit i : Pt (Torus Lf))) = (cellBase b x : Pt (Torus Lc)) + unit i := by
  by_cases hx : (x i).val % b + 1 < b
  · exact Or.inl (Lib.Taylor.cellBase_add_unit h x i hx)
  · right
    have hb := Lib.Misc.b_pos h
    set v := (x i).val with hv
    have hmod : v % b + 1 = b := by have := Nat.mod_lt v hb; omega
    obtain ⟨q, hq⟩ : ∃ q, v + 1 = b * (q + 1) := ⟨v / b, by
      have := Nat.div_add_mod v b; rw [Nat.mul_add, mul_one]; omega⟩
    have hqd : v / b = q := by
      have h1 := hq
      rw [Nat.mul_add, mul_one] at h1
      have : v = b * q + (b - 1) := by omega
      rw [this, Nat.mul_add_div hb, Nat.div_eq_of_lt (by omega)]; simp
    funext α
    simp only [cellBase, Pi.add_apply]
    by_cases hα : α = i
    · subst hα
      have e1 : x α + (unit α : Pt (Torus Lf)) α = ((v + 1 : ℕ) : Torus Lf) := by
        simp [unit, hv]
      have e2 : ((v + 1 : ℕ) : Torus Lf).val = (v + 1) % (Lf : ℕ) := ZMod.val_natCast _ _
      have e3 : (v + 1) % (Lf : ℕ) = b * ((q + 1) % (Lc : ℕ)) := by
        rw [hq, h, Nat.mul_mod_mul_left]
      rw [e1, e2, e3, Nat.mul_div_cancel_left _ hb, ← hv, hqd]
      simp [unit, ZMod.natCast_mod]
    · simp [unit, hα]

/-! ## Arithmetic of coarse points -/

/-- The corner `bo - b(R + R₀ + 2)` of the cube `Ỹ`. -/
def cornerPt (h : (Lf : ℕ) = b * Lc) (o : Pt (Torus Lc)) (R R₀ : ℕ) : Pt (Torus Lf) :=
  fun α => coarsePt h o α - ((b * (R + R₀ + 2) : ℕ) : Torus Lf)

/-- The cube `Ỹ`: a point `x` whose coordinates are those of the coarse point `by`, `y` in the cube
`Y` of centre `o` and radius `R`, up to `b (R₀ + 2)`, lies in the corner cube of corner
`bo - b(R + R₀ + 2)` and side `2b(R + R₀ + 2) + 1` (note:1509). -/
theorem inCorner_of (h : (Lf : ℕ) = b * Lc) {o y : Pt (Torus Lc)} {R R₀ : ℕ}
    (hy : InCubeT o R y) (hd : 2 * b * (R + R₀ + 2) + 1 ≤ (Lf : ℕ)) (x : Pt (Torus Lf))
    (hx : ∀ α, ∃ t : ℤ, |t| ≤ (b : ℤ) * (R₀ + 2) ∧ x α = coarsePt h y α + (t : Torus Lf)) (α : Dir) :
    (x α - cornerPt h o R R₀ α).val <
      2 * b * (R + R₀ + 2) + 1 := by
  obtain ⟨k, hk, hyk⟩ := hy
  obtain ⟨t, ht, hxt⟩ := hx α
  have hy' : y α = o α + ((k α : ℤ) : ZMod (Lc : ℕ)) := by
    rw [hyk]; simp [proj]
  have hc : coarsePt h y α = coarsePt h o α + (b : Torus Lf) * ((k α : ℤ) : Torus Lf) := by
    simp only [coarsePt]
    rw [hy']
    exact Lib.Taylor.coarsePt_add_int h (o α) (k α)
  set n : ℤ := (b : ℤ) * (k α + R + R₀ + 2) + t with hn
  have hk1 := abs_le.1 (hk α)
  have ht1 := abs_le.1 ht
  have hbpos : (0 : ℤ) < b := by exact_mod_cast Lib.Misc.b_pos h
  have hn0 : 0 ≤ n := by
    have : 0 ≤ (b : ℤ) * (k α + R) := mul_nonneg hbpos.le (by linarith)
    nlinarith [ht1.1]
  have hn1 : n < 2 * b * (R + R₀ + 2) + 1 := by
    have : (b : ℤ) * (k α + R + R₀ + 2) ≤ (b : ℤ) * (2 * R + R₀ + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hbpos.le
    have h2 : (b : ℤ) * (R₀ + 2) + (b : ℤ) * (2 * R + R₀ + 2) = 2 * b * (R + R₀ + 2) := by ring
    nlinarith [ht1.2]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hn0
  have hm1 : m < 2 * b * (R + R₀ + 2) + 1 := by
    rw [hm] at hn1
    exact_mod_cast hn1
  have e : x α - cornerPt h o R R₀ α = (m : Torus Lf) := by
    have : (m : Torus Lf) = ((m : ℤ) : Torus Lf) := by simp
    rw [this, ← hm, hn]
    simp only [cornerPt, hxt, hc]
    push_cast
    ring
  rw [e, ZMod.val_natCast_of_lt (by omega)]
  exact hm1

end YMFlow.M1.SmallFine
