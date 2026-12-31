module

public import YMFlow.M1.Defs.Nodes
public import Mathlib.Data.ZMod.ValMinAbs
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc04

/-!
# Distances on the torus (helper of Tail, Steps 2-3)

The triangle inequality, the distance of attached points, a lower bound for the distance of points
in different blocks, and the position of the points near a point with given coordinates.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Tail

open YMFlow

section Zmod

variable {L : ℕ+}

theorem pdist_add_unit (w : Pt (Torus L)) (k : Dir) : pdist (w + unit k) w ≤ 1 := by
  unfold pdist
  refine Finset.sup_le fun α _ => ?_
  have : (w + unit k : Pt (Torus L)) α - w α = (((if α = k then 1 else 0 : ℕ) : ℤ) : Torus L) := by
    by_cases h : α = k
    · subst h; simp [unit]
    · simp [unit, h]
  rw [this]
  refine (Lib.Misc.cabs_le_natAbs _ _ rfl).trans ?_
  split_ifs <;> simp

variable {L0 : ℕ+}

/-- Points of different blocks are far apart: if `z = aℓ + e` with `0 < |a| < 2M`, `|e| ≤ s` and
`L = 2Mℓ`, then `|z| ≥ ℓ - s` on the torus. -/
theorem cabs_lower {M ℓ : ℕ} (hL : (L : ℕ) = 2 * M * ℓ) {a e : ℤ} (ha0 : a ≠ 0)
    (ha : |a| < 2 * M) {s : ℕ} (he : |e| ≤ s) (z : Torus L) (hz : ((a * ℓ + e : ℤ) : Torus L) = z) :
    (ℓ : ℤ) - s ≤ CoordAbs.cabs z := by
  show (ℓ : ℤ) - s ≤ ((ZMod.valMinAbs z).natAbs : ℤ)
  have h1 : ((ZMod.valMinAbs z : ℤ) : Torus L) = ((a * ℓ + e : ℤ) : Torus L) := by
    rw [ZMod.coe_valMinAbs, hz]
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1.symm
  have hL' : ((L : ℕ) : ℤ) = 2 * M * ℓ := by exact_mod_cast hL
  rw [hL'] at ht
  have hv : ZMod.valMinAbs z = (a + 2 * M * t) * ℓ + e := by linarith
  have hat : a + 2 * M * t ≠ 0 := by
    intro h0
    have hat : a = -(2 * M * t) := by linarith
    rcases eq_or_ne t 0 with ht0 | ht0
    · apply ha0; rw [hat, ht0]; ring
    · have h1 : 1 ≤ |t| := Int.one_le_abs ht0
      have h2 : |a| = 2 * M * |t| := by
        rw [hat, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * M)]
      nlinarith
  rw [Int.natCast_natAbs, hv]
  have h2 : (ℓ : ℤ) ≤ |(a + 2 * M * t) * ℓ| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ℓ)]
    nlinarith [Int.one_le_abs hat, (by positivity : (0 : ℤ) ≤ ℓ)]
  have h3 := abs_add_le ((a + 2 * M * t) * ℓ + e) (-e)
  rw [add_neg_cancel_right, abs_neg] at h3
  linarith

/-- If `pdist z c ≤ R` and `c α = C α` with `R ≤ C α` and `C α + R + 1 < L`, then the link from `z`
in any direction has both end points with coordinates at most `C α + R + 1`. -/
theorem val_le_of_pdist {z c : Pt (Torus L)} {R : ℕ} (hz : pdist z c ≤ R) (C : Dir → ℕ)
    (hc : ∀ α, c α = ((C α : ℕ) : Torus L)) (hR : ∀ α, R ≤ C α) (hL : ∀ α, C α + R + 1 < L)
    (k : Dir) (α : Dir) : (z α).val ≤ C α + R ∧ ((z + unit k : Pt (Torus L)) α).val ≤ C α + R + 1 := by
  set v : ℤ := ZMod.valMinAbs (z α - c α) with hv
  have hvR : |v| ≤ R := by
    have := (Lib.LatticeSym.cabs_le_pdist_Tail z c α).trans hz
    have h' : (v.natAbs : ℤ) ≤ R := by exact_mod_cast this
    rwa [Int.natCast_natAbs] at h'
  have hzv : z α = (((C α : ℤ) + v : ℤ) : Torus L) := by
    have : ((v : ℤ) : Torus L) = z α - c α := by rw [hv, ZMod.coe_valMinAbs]
    push_cast
    rw [this, hc α]; ring
  have hnn : 0 ≤ (C α : ℤ) + v := by
    have := (abs_le.mp hvR).1
    have : (R : ℤ) ≤ C α := by exact_mod_cast hR α
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = (C α : ℤ) + v := ⟨((C α : ℤ) + v).toNat, Int.toNat_of_nonneg hnn⟩
  have hnle : n ≤ C α + R := by
    have := (abs_le.mp hvR).2
    have : (n : ℤ) ≤ C α + R := by rw [hn]; linarith
    exact_mod_cast this
  have hz' : z α = ((n : ℕ) : Torus L) := by rw [hzv, ← hn]; push_cast; ring
  have hlt : n < L := by have := hL α; omega
  constructor
  · rw [hz', ZMod.val_natCast_of_lt hlt]; exact hnle
  · have : (z + unit k : Pt (Torus L)) α = (((n + if α = k then 1 else 0 : ℕ)) : Torus L) := by
      rw [Pi.add_apply, hz']
      by_cases h : α = k
      · subst h; simp [unit]
      · simp [unit, h]
    rw [this]
    have hLα := hL α
    have hlt' : n + (if α = k then 1 else 0) < L := by split_ifs <;> omega
    rw [ZMod.val_natCast_of_lt hlt']
    split_ifs <;> omega

end Zmod

section Flow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (F : Flow K)

end Flow

end YMFlow.M1.Tail
