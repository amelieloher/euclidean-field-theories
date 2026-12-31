module

public import YMFlow.M456.Proofs.QuadTransfer.Plaq
public import YMFlow.Lib.Misc.PJ1
import YMFlow.Lib.Misc.Misc11

/-!
# l.quadtransfer: the cube `Y_R` of `ℤ⁴` and of the torus

For `2R < L` the projection identifies the internal links of `Y_R = [-R,R]⁴ ⊂ ℤ⁴` (M1 `InBox`) with internal
links of the cube `centredCubeT R` of the torus, injectively.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow

theorem proj_inj_cube {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {x y : Pt ℤ} (hx : InCube 0 R x)
    (hy : InCube 0 R y) (h : proj L x = proj L y) : x = y := by
  funext i
  have h1 := hx i
  have h2 := hy i
  simp only [Pi.zero_apply, sub_zero, abs_le] at h1 h2
  have hL' : (2 * R : ℤ) < ((L : ℕ) : ℤ) := by exact_mod_cast hL
  have e := congrFun h i
  simp only [proj] at e
  have ex := YMFlow.Lib.Torus.valMinAbs_intCast_of_mem (n := (L : ℕ)) (x i) (by omega) (by omega)
  have ey := YMFlow.Lib.Torus.valMinAbs_intCast_of_mem (n := (L : ℕ)) (y i) (by omega) (by omega)
  rw [← ex, ← ey]
  exact congrArg ZMod.valMinAbs e

theorem proj_mem_cube {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {x : Pt ℤ} (hx : InCube 0 R x) :
    proj L x ∈ centredCubeT (L := L) R := by
  intro i
  have h1 := hx i
  simp only [Pi.zero_apply, sub_zero, abs_le] at h1
  have hL' : (2 * R : ℤ) < ((L : ℕ) : ℤ) := by exact_mod_cast hL
  have ex := YMFlow.Lib.Torus.valMinAbs_intCast_of_mem (n := (L : ℕ)) (x i) (by omega) (by omega)
  show ((proj L x i : ZMod (L : ℕ)).valMinAbs).natAbs ≤ R
  simp only [proj]
  rw [ex]
  omega

theorem linkAt_zero {L : ℕ+} (e : Link ℤ) : linkAt (0 : Pt (Torus L)) e = projLink L e := by
  simp [linkAt, projLink]

theorem projLink_mem_internal {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {e : Link ℤ} (he : InBox R e) :
    projLink L e ∈ internalLinks (centredCubeT (L := L) R) :=
  ⟨proj_mem_cube hL he.1, by rw [Lib.Misc.projLink_tgt]; exact proj_mem_cube hL he.2⟩

theorem projLink_inj_box {L : ℕ+} {R : ℕ} (hL : 2 * R < (L : ℕ)) {e e' : Link ℤ} (he : InBox R e)
    (he' : InBox R e') (h : projLink L e = projLink L e') : e = e' := by
  simp only [projLink, Prod.mk.injEq] at h
  exact Prod.ext (proj_inj_cube hL he.1 he'.1 h.1) h.2

end YMFlow.M456.Proofs.QuadTransfer
