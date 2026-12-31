module

public import SigmaModel.Proofs.Spin.Divergence.TransferData
public import SigmaModel.Proofs.Spin.Output.OutputScales
public import SigmaModel.Proofs.Spin.ErrorFields.Geometry

/-!
# Geometric inputs to the level transfer
L3293–3302, L3358–L3367. The output pole is the actual central parent and
the auxiliary fine period has enough room for the local score patches.
-/

public section

open scoped Matrix

namespace SigmaModel.SpinDivergence

open Bg SpinOutput
noncomputable section

theorem auxiliary_fine_long (L r : ℕ) [NeZero L] :
    ((spinAux L r).per 0).Long (8*(r:ℝ)) := by
  let t := towerSide L (spinAuxSide L r) 1 0
  have hL : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have hceil : 4*(r:ℝ)/L ≤ (⌈4*(r:ℝ)/L⌉₊:ℝ) := Nat.le_ceil _
  have ht : t = L*(2*⌈4*(r:ℝ)/L⌉₊+1) := by simp [t,towerSide,spinAuxSide]
  have hh : 8*(r:ℝ) ≤ t := by
    rw [ht]
    push_cast
    nlinarith [(div_le_iff₀ hL).mp hceil]
  exact SpinErrorFieldsBounds.rectangle_long t t _ hh hh

theorem pull_pole {L r n : ℕ} [NeZero L] {H : Type} [AddCommGroup H]
    (T : Periods H) (O : Lattice) (V : Config H n) :
    SpinAuxiliary.pole (SpinAuxiliary.pullOutput (L := L) (r := r) T O V) = V (T.proj O) := by
  have hzero : ((spinAux L r).per 1).lift 0 = 0 := by
    ext j
    fin_cases j <;> simp [Periods.square]
  change V (T.proj (O+((spinAux L r).per 1).lift 0)) = _
  rw [hzero,add_zero]

theorem lifted_output_chord {L r n : ℕ} [NeZero L] {H : Type} [AddCommGroup H]
    (T : Periods H) (O : Lattice) (S : Finset Lattice) (hO : O ∈ S)
    (V : Config H n)
    (hwin : ∀ y : (spinAux L r).Grp 1, O+((spinAux L r).per 1).lift y ∈ S)
    (K : ℝ) (hK : 0 ≤ K)
    (h : spinRestrict T S V ∈ poleRegion ⟨O,hO⟩ (K/2)) :
    ∀ y : (spinAux L r).Grp 1, ‖((SpinAuxiliary.pullOutput T O V) y : Amb n) -
      SpinAuxiliary.pole (SpinAuxiliary.pullOutput (L := L) (r := r) T O V)‖ ≤ K := by
  intro y
  rw [pull_pole]
  have hh := h ⟨_,hwin y⟩
  change ‖(V (T.proj (O+((spinAux L r).per 1).lift y)) : Amb n) - V (T.proj O)‖ < K/2 at hh
  exact hh.le.trans (by linarith)

end

end SigmaModel.SpinDivergence
