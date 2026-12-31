module

public import SigmaModel.Statements.Cal.Reference
public import SigmaModel.Statements.Gap.SeamParts

/-! # Vertex increment bounds at the seam, P2:L5819–5825. -/

public section

namespace SigmaModel.GapSeamIncrement

open Compact Stiff Gap Cal MeasureTheory

theorem vertex_width {s : Schedule} {hs : s.Valid} {D : Chain s hs} {ref : Bool}
    {E : Reference D ref} {r : Rules} (hE : E.Valid r) (i : Fin (s.J + 1)) :
    3 ≤ s.sideAt ref i / s.mesh := by
  rw [hE.1.2.2.1]
  exact hE.1.2.2.2.2.2.1 ref i (by omega)

theorem increments_of_weighted {X : Type*} [MeasurableSpace X] (v : VertexLaw X)
    (hw : 3 ≤ v.w) {C c : ℝ}
    (hb : ∀ (q : v.Array) (x y : Site v.w v.w) (u z : X), x ≠ y →
      |v.energy (Function.update q x u) - v.energy q| +
        Real.exp (c * siteDist x y) *
          |v.energy (Function.update (Function.update q x u) y z) -
            v.energy (Function.update q y z) - v.energy (Function.update q x u) +
            v.energy q| ≤ C) :
    v.increments C c := by
  classical
  constructor
  · intro q x u
    let : Fact (1 < v.w) := ⟨by omega⟩
    have hxy : x ≠ x + (1, 0) := by
      intro he
      have hf := congrArg Prod.fst he
      simp at hf
    exact (le_add_of_nonneg_right
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans (hb q x _ u u hxy)
  · intro q x y u z hxy
    have hm := (le_add_of_nonneg_left (abs_nonneg _)).trans (hb q x y u z hxy)
    rw [sub_right_comm (v.energy (Function.update (Function.update q x u) y z))] at hm
    have h := (le_div_iff₀' (Real.exp_pos (c * siteDist x y))).mpr hm
    simpa [div_eq_mul_inv, Real.exp_neg] using h

theorem increments_mono {X : Type*} [MeasurableSpace X] {v : VertexLaw X}
    {C C' c c' : ℝ} (h : v.increments C c) (hC : 0 ≤ C) (hCC' : C ≤ C') (hc : c' ≤ c) :
    v.increments C' c' := by
  refine ⟨fun q x u => (h.1 q x u).trans hCC', fun q x y u z hxy => ?_⟩
  refine (h.2 q x y u z hxy).trans
    (mul_le_mul hCC' (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (hC.trans hCC'))
  exact mul_le_mul_of_nonneg_right (neg_le_neg hc) (Nat.cast_nonneg _)

end SigmaModel.GapSeamIncrement
