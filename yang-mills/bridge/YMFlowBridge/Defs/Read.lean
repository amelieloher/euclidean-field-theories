/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7) and the helper file `SpecialUnitary.lean` in
`Formal`; nothing is copied from them.
-/
import YMFlow.Defs.Construction
import SpecialUnitary
import YM.Wilson.Law

/-!
# The read map: the Core's `SU(n+2)` and fields, and OpenAI's group record `SU.group n`

The helper record `YM.HS.SU.group n` (formal/SpecialUnitary.lean:20) is OpenAI's gauge record for the
defining representation of `SU(n+2)`: its elements are the unitary matrices of size `n+2` (indexed by
`Fin (n+1+1)`, definitionally `Fin (n+2)`) with determinant one. The Core's `SU (n+2)` is Mathlib's
`specialUnitaryGroup (Fin (n+2)) ℂ`, the same set of matrices. `toEl` and `fromEl` pass between the two
carriers without changing the matrix.

A Core field on the lattice with coordinate ring `R` is a function `Link R → SU N` with
`Link R = (Fin 4 → R) × Fin 4`; OpenAI's `Links R K` is `Edge (Four R) → K`, the same domain
(`Four R = Axis → R`, `Axis = Fin 4`). So the read map is composition with `toEl`, on the torus
(`R = ZMod L`, where OpenAI's `Config G L` is `Links (Per L) G.El`) and on `ℤ⁴` alike.

Every statement of the Bridge is made for `N = n + 2`; the final statement for `N ≥ 2` writes `N = n + 2`.

**Characterisation.** `fromEl (toEl V) = V`, `toEl (fromEl u) = u`, both preserve products and the
matrix: proved below (`fromEl_toEl`, `toEl_fromEl`, `toEl_mul`, `mat_toEl`). That `toEl` carries
Haar measure to Haar measure and `ρ`, `|·|` to `price`, `chord` is the content of T0 (d), (e)
(`Statements/Group.lean`).
-/

noncomputable section

namespace Bridge

open YMFlow

/-- OpenAI's gauge record for `SU(n+2)` (helper formal/SpecialUnitary.lean:20). -/
abbrev G (n : ℕ) : YM.Gauge := YM.HS.SU.group n

/-- The Core's element `V ∈ SU(n+2)` as an element of OpenAI's group `(SU.group n).El`, with the same
matrix. -/
def toEl {n : ℕ} (V : SU (n + 2)) : (G n).El :=
  ⟨⟨V.1, (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1⟩,
    (Matrix.mem_specialUnitaryGroup_iff.mp V.2).2⟩

/-- An element of OpenAI's group `(SU.group n).El` as an element of the Core's `SU(n+2)`, with the same
matrix. -/
def fromEl {n : ℕ} (u : (G n).El) : SU (n + 2) :=
  ⟨u.1.1, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨u.1.2, u.2⟩⟩

@[simp] theorem fromEl_toEl {n : ℕ} (V : SU (n + 2)) : fromEl (toEl V) = V := rfl

@[simp] theorem toEl_fromEl {n : ℕ} (u : (G n).El) : toEl (fromEl u) = u := rfl

theorem toEl_mul {n : ℕ} (V W : SU (n + 2)) : toEl (V * W) = toEl V * toEl W := rfl

theorem toEl_one {n : ℕ} : toEl (1 : SU (n + 2)) = 1 := rfl

theorem toEl_inv {n : ℕ} (V : SU (n + 2)) : toEl V⁻¹ = (toEl V)⁻¹ := rfl

/-- `toEl` keeps the matrix. -/
theorem mat_toEl {n : ℕ} (V : SU (n + 2)) : (G n).mat (toEl V) = (V : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) :=
  rfl

/-- `toEl` and `fromEl` as a group isomorphism. -/
def elEquiv (n : ℕ) : SU (n + 2) ≃* (G n).El where
  toFun := toEl
  invFun := fromEl
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The read map: a Core field with values in `SU(n+2)` as an OpenAI link array (`Links R (G n).El`),
on any coordinate ring `R` (`ZMod L` for the torus of side `L`, `ℤ` for the cover). -/
def read {R : Type} {n : ℕ} (U : Field R (SU (n + 2))) : YM.Lattice.Links R (G n).El :=
  fun e => toEl (U e)

/-- The inverse of the read map. -/
def unread {R : Type} {n : ℕ} (U : YM.Lattice.Links R (G n).El) : Field R (SU (n + 2)) :=
  fun e => fromEl (U e)

@[simp] theorem unread_read {R : Type} {n : ℕ} (U : Field R (SU (n + 2))) : unread (read U) = U := rfl

@[simp] theorem read_unread {R : Type} {n : ℕ} (U : YM.Lattice.Links R (G n).El) : read (unread U) = U :=
  rfl

/-- The read map on gauge transformations (functions on the points). -/
def readGauge {R : Type} {n : ℕ} (g : Pt R → SU (n + 2)) : (Fin 4 → R) → (G n).El :=
  fun x => toEl (g x)

/-- Transport of a Core field between two tori whose sides are equal (`L = s` as positive naturals). It is the
identity after `subst`; it is used only to compare the Core torus of side `b^{n-m} L'` with OpenAI's torus of the
same side, which is written differently (`Schedule.side`). -/
def castField {N : ℕ} {L s : ℕ+} (h : L = s) (U : Field (Torus L) (SU N)) : Field (Torus s) (SU N) :=
  cast (congrArg (fun t : ℕ+ => Field (Torus t) (SU N)) h) U

@[simp] theorem castField_rfl {N : ℕ} {L : ℕ+} (U : Field (Torus L) (SU N)) : castField rfl U = U := rfl

/-- On the torus of side `L` OpenAI's `Config (G n) L` and the Core's `Field (Torus L) (G n).El` are the same type,
so `read` needs no transport. -/
example (n : ℕ) (L : ℕ+) : YM.Wilson.Config (G n) L = Field (Torus L) (G n).El := rfl

end Bridge
