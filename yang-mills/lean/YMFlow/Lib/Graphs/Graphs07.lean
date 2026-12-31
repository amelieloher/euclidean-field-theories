module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Int.Lemmas
public import YMFlow.M1.Defs.Family
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs03
public import YMFlow.Lib.Torus.Torus08
public import YMFlow.Lib.Torus.Torus13

/-!
# YMFlow.Lib.Graphs.Graphs07

Library subject `Graphs`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Data.Count`
- `YMFlow.M1.Proofs.Fluctuation.Shift`
- `YMFlow.M1.Proofs.Fluctuation.TorA`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Graphs

open YMFlow

theorem tupleDiam_le {R : Type} [CommRing R] [DecidableEq R] [CoordAbs R] {l : ℕ} {T : Finset (Link R)}
    (es : Fin l → Link R) (h : ∀ i, es i ∈ T) : tupleDiam es ≤ sdiam T :=
  Finset.sup_le fun _ _ => YMFlow.Lib.Torus.ldist_le_sdiam (h _) (h _)

theorem sdiam_torusImage_le {L : ℕ+} (x : Pt (Torus L)) (Y : Finset (Link ℤ)) :
    sdiam (torusImage x Y) ≤ sdiam Y := by
  classical
  refine sdiam_le_of_forall fun e he e' he' => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 he'
  exact (pdist_proj_add_le L x y.1 y'.1).trans (YMFlow.Lib.Torus.ldist_le_sdiam hy hy')

theorem sdiam_shiftLinks_le (x : Pt ℤ) (Y : Finset (Link ℤ)) : sdiam (shiftLinks x Y) ≤ sdiam Y := by
  classical
  refine sdiam_le_of_forall fun e he e' he' => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 he'
  have : pdist (y.1 + x) (y'.1 + x) = pdist y.1 y'.1 := by
    simp [pdist]
  exact this.le.trans (YMFlow.Lib.Torus.ldist_le_sdiam hy hy')

theorem memℓ2_sh (w : Pt ℤ) {X : Field ℤ ℝ} (h : Memℓ2 X) : Memℓ2 (YMFlow.Lib.Torus.sh w X) :=
  (YMFlow.Lib.Torus.shE w).summable_iff.2 h

theorem freeL2_sh {b : ℕ} (v : Pt ℤ) {A : Field ℤ ℝ} (h : FreeL2 b A) :
    FreeL2 b (YMFlow.Lib.Torus.sh (coarseZ b v) A) :=
  ⟨memℓ2_sh _ h.1, fun e he => h.2 _ ((inTree_shift b e v).2 he)⟩

end YMFlow.Lib.Graphs
