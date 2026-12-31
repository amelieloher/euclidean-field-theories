module

public import YMFlow.M1.Proofs.Cubes.Additive
public import YMFlow.M1.Statements.Large
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Misc.Misc13
public import YMFlow.Lib.Resolvent.Resolvent05
import YMFlow.Lib.Resolvent.Resolvent09

/-!
# Cubes: (e.additive) for the function `S` of a flow

`S` is invariant under the symmetries of the torus (the fields `W_inv`, `E_inv` of the admissible data),
so `S_{Y₀}(U^{Θ_k}) = S(U_{[k]}) - S(1)`; with the terms of Statement 5.6 (Rows) as the family of
`additive_abstract` this is (e.additive).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M1.Cubes

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem SY0_pull (F : Flow K) (m : ℕ) (hm : F.Def m) {R : ℕ} (hR : 0 < R)
    (k : CubeIdx ((F.side m : ℕ+) : ℕ) R) (U : Field (Torus (F.side m)) (SU N)) :
    F.SY0 m hm R ((cubeSym R k).pull U) = F.S m hm (Lib.Resolvent.restrictK R k U) - F.S m hm 1 := by
  unfold Flow.SY0
  rw [Lib.Resolvent.restrictY0_pull hR k U, Lib.Misc.S_pull]

theorem βs_pos (F : Flow K) (m : ℕ) (hm : F.Def m) : 0 < F.βs m := by
  have := (F.adm m hm).three_le
  linarith

/-- The clauses of Statement 5.6 at one level. -/
def RowsAt (F : Flow K) (m : ℕ) (hm : F.Def m) (C : ℝ) : Prop :=
    (∀ U : Field (Torus (F.side m)) (SU N),
      HasSum (fun i => F.rowTerm m hm i U) (F.S m hm U - F.S m hm 1)) ∧
    (∀ i, F.rowTerm m hm i 1 = 0) ∧
    (∀ i, DependsOn (F.rowTerm m hm i) (rowSupp i : Set (Link (Torus (F.side m))))) ∧
    (∀ i, IsCk 6 (F.rowTerm m hm i) (rowSupp i)) ∧
    (∀ (x : Pt (Torus (F.side m))) (X : Finset (Link ℤ)),
      (torusImage x X).card ≤ X.card ∧ sdiam (torusImage x X) ≤ dOrigin X) ∧
    (∀ i : RowIdx (F.side m), (rowSupp i).card ≤ 4 * (2 * sdiam (rowSupp i) + 1) ^ 4) ∧
    ∀ e : Link (Torus (F.side m)),
      (∑' i, if e ∈ rowSupp i then
          ENNReal.ofReal ((1 + (sdiam (rowSupp i) : ℝ)) ^ 9) *
            (supDeriv (F.rowTerm m hm i) (rowSupp i) 1 + supDeriv (F.rowTerm m hm i) (rowSupp i) 2)
        else 0) ≤ ENNReal.ofReal (C * F.βs m) ∧
      ∀ j : ℕ, j ≤ 6 →
        (∑' i, if e ∈ rowSupp i then supDeriv (F.rowTerm m hm i) (rowSupp i) j else 0) ≤
          ENNReal.ofReal (C * F.βs m ^ 2)

theorem rowsAt_of (hRows : _root_.YMFlow.Rows.Stmt N ε K) :
    ∃ C : ℝ, ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), 1 ≤ m → RowsAt F m hm C := hRows

theorem rowsAt_mono {F : Flow K} {m : ℕ} {hm : F.Def m} {C : ℝ} (h : RowsAt F m hm C) :
    RowsAt F m hm (max C 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hb := βs_pos F m hm
  refine ⟨h1, h2, h3, h4, h5, h6, fun e => ⟨(h7 e).1.trans ?_, fun j hj => ((h7 e).2 j hj).trans ?_⟩⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- (e.additive). -/
theorem additive_flow {Clog : ℝ} (hlog : ∀ W : SU N, ∃ A : Lie N, expSU A = W ∧ ‖A‖ ≤ Clog * absSU W)
    (hC : 0 ≤ Clog) (F : Flow K) (m : ℕ) (hm : F.Def m) {Cr : ℝ} (hCr : 0 ≤ Cr)
    (hrows : RowsAt F m hm Cr) {R : ℕ} (hR : 2 ≤ R) (hRL : R ^ 2 ≤ ((F.side m : ℕ+) : ℕ))
    (U : Field (Torus (F.side m)) (SU N)) :
    |F.S m hm U - F.S m hm 1 -
      ∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, F.SY0 m hm R ((cubeSym R k).pull U)| ≤
      130 * Clog * Cr * 96 * F.βs m * (Fintype.card (Pt (Torus (F.side m))) : ℝ) / R := by
  obtain ⟨hsum, hflat, hdep, hck, _, hcard, hrow⟩ := hrows
  have hb := βs_pos F m hm
  have h := additive_abstract hlog hC hR hRL (fun i => F.rowTerm m hm i) (fun i => rowSupp i)
    (fun U => F.S m hm U - F.S m hm 1) hsum hflat hdep
    (fun i V => (hck i V).of_le (by norm_num)) hcard (mul_nonneg hCr hb.le) (fun e => (hrow e).1) U
  have e1 : ∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, F.SY0 m hm R ((cubeSym R k).pull U) =
      ∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, (F.S m hm (Lib.Resolvent.restrictK R k U) - F.S m hm 1) :=
    Finset.sum_congr rfl fun k _ => SY0_pull F m hm (by omega) k U
  rw [e1, Lib.Graphs.card_pt]
  calc _ ≤ 130 * Clog * (Cr * F.βs m) * (96 * (((F.side m : ℕ+) : ℕ) : ℝ) ^ 4 / R) := h
    _ = _ := by ring

end YMFlow.M1.Cubes
