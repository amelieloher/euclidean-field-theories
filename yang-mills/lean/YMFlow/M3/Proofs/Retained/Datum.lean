module

public import YMFlow.M3.Proofs.Retained.Sum4

/-!
# x.retained, stage C5: the data of the sums from x.joint

`dat_of`: with the bundle of the joint space (`JB`), x.joint gives everything the sums need.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Retained

open YMFlow YMFlow.M3 YMFlow.M3.Retained YMFlow.Lib.Ward VX

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `𝒟∘⁺` has internal values. -/
theorem Dplus_out {X : Lie N} {So : TKer N (Pt ℤ) (Pt ℤ)} (h : ∀ n x x', InCoarseZ K.b x ∨ InCoarseZ K.b x' → So n x x' = 0)
    (φ : GLab N) (a : FLab N) (hφ : ¬ inn K.b φ) : tl (DcircPlus K X So).lab φ a = 0 := by
  have e : tl (DcircPlus K X So).lab = mm (tl So.lab) (tl (fineD K.b X).adj.lab) := NN.mul_lab (nn_fineD So K.b X)
  rw [e]
  refine (tsum_congr fun r => ?_).trans tsum_zero
  have z : tl So.lab φ r = 0 := T3.ext fun n =>
    congrFun (congrFun (h n φ.1 r.1 (.inl ((coP_iff _ _).1 (not_not.1 hφ)))) φ.2) r.2
  rw [z, zero_mul]

theorem dat_of {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) (hS : Joint.Stmt N ε K) {X : Lie N} (hX : ‖X‖ = 1) {H : HaarChart N}
    {J : JointData N} (hV : J.ValidGap K (Fd.Winf 0) X) (j : JB K (Fd.Winf 0) (Fd.Winf 1) H X) (hc : IsWt (wS (N := N) linkSites)) :
    Dat K (Fd.Winf 0) (Fd.Winf 1) H X J := by
  have d := dec3 hq Fd hS hX hV
  obtain ⟨cg, -, h⟩ := hS q hq Fd
  obtain ⟨⟨-, hK⟩, -, -, -, -, -, h7, -⟩ := h X hX
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hP, -⟩ := h7 J hV
  exact ⟨j, d, on_xi j hV hK hc d.xi hP, lpJ j hV hK, ll_of_line (line_gN K X J (Fd.Winf 0) d.so), Dplus_out hV.1.1⟩

end YMFlow.M3.Proofs.Retained
