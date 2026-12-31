module

public import YMFlow.M1.Proofs.Sbar.Bound4
public import YMFlow.M1.Statements.FlowBounds
import YMFlow.Lib.Misc.Misc13

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem family_of (F : Flow K) (m : ℕ) (hm : F.Def m) :
    _root_.YMFlow.Sbar.Family F m hm K.c (4 * Real.exp K.c) (eY (F.adm m hm).E (F.βs m)) := by
  have hL4 := Lib.Misc.side_ge_four F m
  have d := F.adm m hm
  refine ⟨fun U => ?_, fun Y hY => eY_support _ Y hY, fun Y => ⟨eY_gauge _ hL4 Y, eY_isCk _ Y,
    eY_dependsOn _ Y, eY_flat _ Y⟩, fun σ Y V => eY_inv _ σ Y V,
    fun Y A A' hA hA' => eY_affine _ Y A A' hA hA', fun f j hj => bound_Z _ f j hj,
    fun f j hj => bound_T _ hL4 f j hj⟩
  exact torus_sum (F.adm m hm) U

theorem part_a : ∃ c C : ℝ, 0 < c ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
    ∃ e : Finset (Link ℤ) → Field ℤ (SU N) → ℝ, _root_.YMFlow.Sbar.Family F m hm c C e :=
  ⟨K.c, 4 * Real.exp K.c, K.c_pos, fun F m hm => ⟨_, family_of F m hm⟩⟩

end YMFlow.M1.Sbar
