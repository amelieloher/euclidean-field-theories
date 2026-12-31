module

public import Phi44.Proofs.S7.Capacity.BlockGeometry
import Mathlib.Tactic.Linarith

/-!
# Natural coordinates on a fine block

Paper line 1135. The odd-side block is a translate of a natural
coordinate cube, so the rectangular partition applies to its sums.
-/

open Matrix Finset

namespace Phi44.Proofs

private theorem close_iff_offset {s N r : ℕ} [NeZero s] [NeZero N]
    (hs : s = 2 * r + 1) (a c : ZMod (s * N)) :
    cdist a c ≤ r ↔ ∃ j : Fin s, a = c + (j.val : ZMod (s * N)) - (r : ZMod (s * N)) := by
  have hside : s ≤ s * N := Nat.le_mul_of_pos_right _ (NeZero.pos N)
  unfold cdist
  rw [min_le_iff]
  constructor
  · rintro (h | h)
    · refine ⟨⟨r + (a - c).val, by omega⟩, ?_⟩
      simp only [Nat.cast_add, ZMod.natCast_zmod_val]
      abel
    · refine ⟨⟨r - (c - a).val, by omega⟩, ?_⟩
      simp only [Nat.cast_sub h, ZMod.natCast_zmod_val]
      abel
  · rintro ⟨j, hj⟩
    have hjs := j.isLt
    by_cases h : r ≤ j.val
    · left
      have he : a - c = ((j.val - r : ℕ) : ZMod (s * N)) := by
        rw [hj, Nat.cast_sub h]
        abel
      rw [he, ZMod.val_cast_of_lt (by omega)]
      omega
    · right
      have he : c - a = ((r - j.val : ℕ) : ZMod (s * N)) := by
        rw [hj, Nat.cast_sub (by omega)]
        abel
      rw [he, ZMod.val_cast_of_lt (by omega)]
      omega

private def capacityBlockPointFin {s N : ℕ} (r : ℕ) (y : TorusSite N) (j : Fin 4 → Fin s) :
    TorusSite (s * N) :=
  fun k => (((y k).val * s + (j k).val : ℕ) : ZMod (s * N)) - (r : ZMod (s * N))

private theorem capacityBlockPointFin_injective {s N : ℕ} [NeZero s] [NeZero N] (r : ℕ) :
    Function.Injective (fun p : TorusSite N × (Fin 4 → Fin s) => capacityBlockPointFin r p.1 p.2) := by
  intro ⟨y, i⟩ ⟨z, j⟩ h
  have hval (a : ZMod N) (k : Fin s) : a.val * s + k.val < s * N := by
    calc
      _ < a.val * s + s := Nat.add_lt_add_left k.isLt _
      _ = (a.val + 1) * s := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ s * N := by rw [Nat.mul_comm s N]; exact Nat.mul_le_mul_right _ a.val_lt
  have hcode (k : Fin 4) : (y k).val * s + (i k).val = (z k).val * s + (j k).val := by
    have he := congrFun h k
    change (↑((y k).val * s + (i k).val) : ZMod (s * N)) - ↑r =
      ↑((z k).val * s + (j k).val) - ↑r at he
    have hv := congrArg ZMod.val (sub_left_injective he)
    rwa [ZMod.val_cast_of_lt (hval (y k) (i k)), ZMod.val_cast_of_lt (hval (z k) (j k))] at hv
  apply Prod.ext
  · funext k
    apply ZMod.val_injective
    have he := congrArg (· / s) (hcode k)
    simpa [Nat.mul_comm _ s, Nat.mul_add_div (NeZero.pos s),
      Nat.div_eq_of_lt (i k).isLt, Nat.div_eq_of_lt (j k).isLt] using he
  · funext k
    apply Fin.ext
    have he := congrArg (· % s) (hcode k)
    simpa [Nat.mul_comm _ s, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (i k).isLt, Nat.mod_eq_of_lt (j k).isLt] using he

private theorem inBlock_iff_point {s N r : ℕ} [NeZero s] [NeZero N]
    (hs : s = 2 * r + 1) (y : TorusSite N) (x : TorusSite (s * N)) :
    inBlock s y x ↔ ∃ j : Fin 4 → Fin s, x = capacityBlockPointFin r y j := by
  classical
  have hdist : inBlock s y x ↔ ∀ k, cdist (x k) (scaleSite s y k) ≤ r := by
    unfold inBlock torusDistInf
    have hs' : (s : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hs
    rw [hs']
    constructor
    · intro h
      have hn : (Finset.univ.sup fun k => cdist (x k) (scaleSite s y k)) ≤ r := by
        by_contra! hle
        have hcast : (r : ℝ) + 1 ≤ ((Finset.univ.sup
            fun k => cdist (x k) (scaleSite s y k) : ℕ) : ℝ) := by exact_mod_cast hle
        linarith
      intro k
      exact (Finset.sup_le_iff.mp hn) k (Finset.mem_univ _)
    · intro h
      have hn : (Finset.univ.sup fun k => cdist (x k) (scaleSite s y k)) ≤ r :=
        Finset.sup_le fun k _ => h k
      have hh : ((Finset.univ.sup fun k => cdist (x k) (scaleSite s y k) : ℕ) : ℝ) ≤ r := by
        exact_mod_cast hn
      linarith
  rw [hdist]
  simp_rw [close_iff_offset hs, scaleSite]
  constructor
  · intro h
    choose j hj using h
    exact ⟨j, funext fun k => by simpa only [capacityBlockPointFin, Nat.cast_add] using hj k⟩
  · rintro ⟨j, rfl⟩ k
    exact ⟨j k, by rw [capacityBlockPointFin, Nat.cast_add]⟩

/-- The integer displacement from the center in natural coordinates. -/
@[expose] public def capacityChartOffset (b : ℕ) (p : Fin 4 → ℕ) : Site :=
  fun i => (p i : ℤ) - (b / 2 : ℕ)

/-- Parametrization of an odd-side block, extended to all natural coordinates. -/
@[expose] public def capacityChartPoint {b N : ℕ} (y : TorusSite N) (p : Fin 4 → ℕ) :
    TorusSite (b * N) :=
  capacityOffsetSite b y (capacityChartOffset b p)

private theorem capacity_chart_eq {b N : ℕ} {r : ℕ} (hr : b / 2 = r)
    (y : TorusSite N) (p : Fin 4 → Fin b) :
    capacityChartPoint y (fun i => (p i).val) = capacityBlockPointFin r y p := by
  funext k
  simp only [capacityChartPoint, capacityOffsetSite, capacityChartOffset, hr,
    Pi.add_apply, Int.cast_sub, Int.cast_natCast, scaleSite, capacityBlockPointFin, Nat.cast_add]
  abel

/-- Transfer a block sum to the natural-coordinate cube. -/
public theorem capacity_sum_block_chart {b N : ℕ} [NeZero b] [NeZero N] (hb : Odd b)
    (y : TorusSite N) (F : TorusSite (b * N) → ℝ) :
    ∑ p ∈ Fintype.piFinset (fun _ : Fin 4 => range b), F (capacityChartPoint y p) =
      ∑ x ∈ univ.filter (inBlock b y), F x := by
  classical
  obtain ⟨r, hr⟩ := hb
  have hh : b = 2 * r + 1 := by omega
  have hd : b / 2 = r := by omega
  refine sum_bij' (s := Fintype.piFinset (fun _ : Fin 4 => range b)) (t := univ.filter (inBlock b y))
    (f := fun p => F (capacityChartPoint y p)) (g := F) (fun p _ => capacityChartPoint y p)
    (fun x hx i => ((Classical.choose ((inBlock_iff_point hh y x).mp (mem_filter.mp hx).2)) i).val) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hh' : ∀ i, p i < b := fun i => mem_range.mp (Fintype.mem_piFinset.mp hp i)
    let k (i : Fin 4) : Fin b := ⟨p i, hh' i⟩
    exact mem_filter.mpr ⟨mem_univ _, (inBlock_iff_point hh _ _).mpr ⟨k, capacity_chart_eq hd y k⟩⟩
  · intro x hx
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr
      ((Classical.choose ((inBlock_iff_point hh y x).mp (mem_filter.mp hx).2)) i).isLt
  · intro p hp
    have hh' : ∀ i, p i < b := fun i => mem_range.mp (Fintype.mem_piFinset.mp hp i)
    let k (i : Fin 4) : Fin b := ⟨p i, hh' i⟩
    have hx : inBlock b y (capacityChartPoint y p) :=
      (inBlock_iff_point hh _ _).mpr ⟨k, capacity_chart_eq hd y k⟩
    let j := Classical.choose ((inBlock_iff_point hh y (capacityChartPoint y p)).mp hx)
    have hJ := Classical.choose_spec ((inBlock_iff_point hh y (capacityChartPoint y p)).mp hx)
    have he : capacityBlockPointFin r y j = capacityBlockPointFin r y k :=
      hJ.symm.trans (capacity_chart_eq hd y k)
    exact congrArg (fun q : TorusSite N × (Fin 4 → Fin b) => fun i => (q.2 i).val)
      (capacityBlockPointFin_injective r (a₁ := (y, j)) (a₂ := (y, k)) he)
  · intro x hx
    let j := Classical.choose ((inBlock_iff_point hh y x).mp (mem_filter.mp hx).2)
    exact (capacity_chart_eq hd y j).trans
      (Classical.choose_spec ((inBlock_iff_point hh y x).mp (mem_filter.mp hx).2)).symm
  · intro p _; rfl

/-- The chart intertwines forward steps with unit lattice steps. -/
public theorem capacity_chart_step {b N : ℕ} (y : TorusSite N) (p : Fin 4 → ℕ) (k : Fin 4) :
    capacityChartPoint (b := b) y (p + Pi.single k 1) = capacityChartPoint y p + unitSite k := by
  funext i
  simp only [capacityChartPoint, capacityOffsetSite, capacityChartOffset, Pi.add_apply,
    Int.natCast_add, Int.cast_sub, Int.cast_add, Int.cast_natCast, unitSite]
  by_cases h : i = k
  · subst i; simp [Pi.single]; ring
  · simp [h]

end Phi44.Proofs
