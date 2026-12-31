module

public import SigmaModel.Proofs.Drift.MapRegularity.ActionWick
public import SigmaModel.Proofs.Drift.MapRegularity.WickShape
public import SigmaModel.Proofs.Drift.MapRegularity.ShapeReindex
import Mathlib.Data.Finset.Card

/-!
# Graph placement of Wick factors for `DriftMapRegularity`

L2300 and L2343–2346. Each label has a position, an offset
and a tangent coordinate; external legs and pairings refer to these
labels even when several of them use the same lattice site.
-/

@[expose] public section

open Finset

namespace SigmaModel.DriftMapRegularity

open Bg Bg.WickPairings

noncomputable section

structure WickLayout (J : Type) (d : ℕ) (U S : Type) where
  position : S → U
  offset : S → J ⊕ Unit
  color : S → Fin d

def BlockVertex.layout {J : Type} {d : ℕ} (A : BlockVertex J d) :
    WickLayout J d (Fin A.sites) (Fin A.arity) :=
  ⟨A.position, A.offset, A.color⟩

def BlockVertex.joinLayout {J : Type} {d : ℕ} (A B : BlockVertex J d) :
    WickLayout J d (Fin A.sites ⊕ Fin B.sites) (Fin (A.arity + B.arity)) :=
  ⟨Sum.elim (Sum.inl ∘ A.position) (Sum.inr ∘ B.position) ∘ finSumFinEquiv.symm,
    Sum.elim A.offset B.offset ∘ finSumFinEquiv.symm,
    Sum.elim A.color B.color ∘ finSumFinEquiv.symm⟩

namespace WickLayout

variable {J U S X Y : Type} {d : ℕ}

def coordinate (A : WickLayout J d U S) (site : Y × J → X) (z : U → Y) (i : S) :
    (X ⊕ Y) × Fin d :=
  ((A.offset i).elim (fun k => .inl (site (z (A.position i), k)))
    (fun _ => .inr (z (A.position i))), A.color i)

def index (A : WickLayout J d U S) (site : Y × J → X) (z : U → Y) (base : X) (i : S) :
    X × Fin d :=
  (Sum.elim id (fun _ => base) (A.coordinate site z i).1, A.color i)

def leg [DecidableEq Y] (A : WickLayout J d U S) (site : Y × J → X) (P : Matrix X Y ℝ)
    (i : S) (w : Amb d) (x y : Y) : ℝ :=
  (A.offset i).elim (fun k => P (site (x, k)) y * w (A.color i))
    (fun _ => if x = y then w (A.color i) else 0)

theorem leg_eq [Fintype Y] [DecidableEq Y] (A : WickLayout J d U S)
    (site : Y × J → X) (P : Matrix X Y ℝ) (z : U → Y)
    (i : S) (y : Y) (w : Amb d) :
    slotMean P (A.coordinate site z i) (Pi.single y w) =
      A.leg site P i w (z (A.position i)) y := by
  rw [slotMean_single]
  unfold coordinate leg
  rcases A.offset i with k | k <;> rfl

def contraction (A : WickLayout J d U S) (site : Y × J → X) (C : Matrix X X ℝ)
    (i j : S) (x y : Y) : ℝ :=
  (A.offset i).elim (fun k =>
    (A.offset j).elim (fun l => if A.color i = A.color j then
      C (site (x, k)) (site (y, l)) else 0) (fun _ => 0)) (fun _ => 0)

end WickLayout

theorem join_layout_coordinate {J X Y : Type} [Fintype Y] {d : ℕ} (A B : BlockVertex J d)
    (site : Y × J → X) (x : Fin A.sites → Y) (y : Fin B.sites → Y)
    (i : Fin (A.arity + B.arity)) :
    (A.joinLayout B).coordinate site (Sum.elim x y) i =
      Sum.elim (A.coordinate site x) (B.coordinate site y) (finSumFinEquiv.symm i) := by
  rcases h : finSumFinEquiv.symm i with j | j <;> simp [WickLayout.coordinate,
    BlockVertex.joinLayout, BlockVertex.coordinate, h]

theorem join_layout_index {J X Y : Type} [Fintype Y] {d : ℕ} (A B : BlockVertex J d)
    (site : Y × J → X) (x : Fin A.sites → Y) (y : Fin B.sites → Y)
    (P : Matrix X Y ℝ) (base : X) (i : Fin (A.arity + B.arity)) :
    (A.joinLayout B).index site (Sum.elim x y) base i =
      (A.wickVertex site x P base).joinIndex (B.wickVertex site y P base) i := by
  rw [WickLayout.index, join_layout_coordinate]
  change _ = Sum.elim (A.wickVertex site x P base).index (B.wickVertex site y P base).index
    (finSumFinEquiv.symm i : Fin A.arity ⊕ Fin B.arity)
  rcases h : (finSumFinEquiv.symm i : Fin A.arity ⊕ Fin B.arity) with j | j <;>
    simp [h, BlockVertex.joinLayout, BlockVertex.coordinate, BlockVertex.wickVertex]

theorem join_layout_mean {J X Y : Type} [Fintype Y] {d : ℕ} (A B : BlockVertex J d)
    (site : Y × J → X) (x : Fin A.sites → Y) (y : Fin B.sites → Y)
    (P : Matrix X Y ℝ) (base : X) (i : Fin (A.arity + B.arity)) :
    slotMean P ((A.joinLayout B).coordinate site (Sum.elim x y) i) =
      (A.wickVertex site x P base).joinMean (B.wickVertex site y P base) i := by
  rw [join_layout_coordinate]
  change _ = Sum.elim (A.wickVertex site x P base).mean (B.wickVertex site y P base).mean
    (finSumFinEquiv.symm i : Fin A.arity ⊕ Fin B.arity)
  cases (finSumFinEquiv.symm i : Fin A.arity ⊕ Fin B.arity) <;> rfl

end

end SigmaModel.DriftMapRegularity

