module

public import YMFlow.M1.Proofs.TreeGauge.Bound
public import YMFlow.M1.Statements.Facts
import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.SUChart.SUChart08

/-!
# TreeGauge: the facts about `|·|` on `SU(N)` and the bound, for every `N`

`SUAbs N` from `Facts.SU.Stmt N` (for `N = 1` the group is trivial) and the bound
`|loopHol U o z i| ≤ 3Bδ` for every `N` (for `N = 0` the group is trivial and `|·|` is the constant `√2`).
-/

public section

noncomputable section

namespace YMFlow.M1.TreeGauge

open YMFlow

variable {R : Type} [CommRing R] {N : ℕ}

theorem subsingleton_SU_zero : Subsingleton (SU 0) :=
  ⟨fun _ _ => Subtype.ext (Matrix.ext fun i => i.elim0)⟩

theorem subsingleton_SU_one : Subsingleton (SU 1) := by
  refine ⟨fun a b => Subtype.ext (Matrix.ext fun i j => ?_)⟩
  have ha := (Matrix.mem_specialUnitaryGroup_iff.mp a.2).2
  have hb := (Matrix.mem_specialUnitaryGroup_iff.mp b.2).2
  rw [Matrix.det_unique] at ha hb
  have hi : i = default := Subsingleton.elim _ _
  have hj : j = default := Subsingleton.elim _ _
  rw [hi, hj, ha, hb]

theorem suAbs (hSU : Facts.SU.Stmt N) (hN : N ≠ 0) : Lib.Misc.SUAbs N := by
  by_cases h2 : 2 ≤ N
  · obtain ⟨h1, h2', h3, -⟩ := hSU h2
    exact ⟨h1, h2', h3, Lib.SUChart.absSU_one hN⟩
  · have hN1 : N = 1 := by omega
    subst hN1
    haveI := subsingleton_SU_one
    refine ⟨fun V W => ?_, fun V g => ?_, fun V => ?_, Lib.SUChart.absSU_one hN⟩
    · rw [Subsingleton.elim (V * W) V]
      have : 0 ≤ absSU W := Real.sqrt_nonneg _
      linarith
    · rw [Subsingleton.elim (g * V * g⁻¹) V]
    · rw [Subsingleton.elim V⁻¹ V]

/-- (e.treegauge) for every `N`, for the points `o + cst w` with `|w| ≤ B`, `1 ≤ B`. -/
theorem loopHol_le (hSU : Facts.SU.Stmt N) (P : Pt R → Prop) (o : Pt R) (B : ℕ) (hB : 1 ≤ B)
    (hP : ∀ w : Pt ℤ, (∀ a, |w a| ≤ B) → P (o + cst w)) (U : Field R (SU N)) (δ : ℝ)
    (hU : ∀ p : Plaq R, PlaqWithin P p → absSU (hol U p) ≤ δ) (i : Dir) (z : Pt ℤ)
    (hz : ∀ a, |z a| ≤ B) (hz1 : ∀ a, |(z + (unit i : Pt ℤ)) a| ≤ B) :
    absSU (loopHol U o z i) ≤ 3 * B * δ := by
  have hB' : (1 : ℤ) ≤ B := by exact_mod_cast hB
  -- a plaquette of the cube gives `0 ≤ δ`
  have hpl : PlaqWithin P (o + cst 0, ⟨(0, 1), by decide⟩) := by
    refine plaqWithin_of P o B hP 0 0 1 (by decide) ?_ ?_ ?_ ?_ <;> intro a <;>
      simp only [Pi.add_apply, Pi.zero_apply, Lib.Misc.unit_apply] <;> rw [abs_le] <;> (try split_ifs) <;>
      refine ⟨?_, ?_⟩ <;> first | omega | (exfalso; simp_all)
  have hδ : 0 ≤ δ := le_trans (Real.sqrt_nonneg _) (hU _ hpl)
  by_cases hN : N = 0
  · subst hN
    haveI := subsingleton_SU_zero
    rw [Subsingleton.elim (loopHol U o z i) (hol U (o + cst 0, ⟨(0, 1), by decide⟩))]
    refine (hU _ hpl).trans ?_
    have : (1 : ℝ) ≤ 3 * B := by
      have : (1 : ℝ) ≤ B := by exact_mod_cast hB
      linarith
    nlinarith
  · exact loopHol_abs_le_three (suAbs hSU hN) P o B hP U δ hδ hU i z hz hz1

end YMFlow.M1.TreeGauge
