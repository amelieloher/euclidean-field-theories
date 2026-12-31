module

public import YMFlow.M3.Proofs.Joint.Gal4
public import YMFlow.Lib.Resolvent.RX2
public import YMFlow.M3.Proofs.Joint.Mfd
public import YMFlow.Lib.Resolvent.RX1
public import YMFlow.M3.Proofs.Joint.Block
public import YMFlow.Lib.Resolvent.RX3

/-!
# x.joint, helper: the joint kernel against `Ξ_c` and `(Π, 0)` (B:445-449)

With `𝒦 = (M, -Q'*; -Q', 1)` (clause (1)): `𝒦(Π; 0) = (M; -Q')` (as `MΠ = M`, `Q'Π = Q'`) and
`Ξ_c*𝒦(Π; 0) = Ĩ*M - Q' = (MĨ)* - Q' = 0`; `𝒦Ξ_c = (0; 1 - Q'Ĩ)` (as `MĨ = Q'*`) and
`Ξ_c*𝒦Ξ_c = 1 - Q'Ĩ = 1 - Q'𝒢∘Q'*` (as `Q'P = 0`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ}

theorem mulSummable_zero_right {S S' S'' : Type} (F : TKer N S S') : F.MulSummable (0 : TKer N S' S'') :=
  fun a b s s'' α β => by simp

section Block

variable {ε c : ℝ} {Cj : ℕ → ℝ} (K : Construction N ε) (W0 : LocalAction N c Cj) {X : Lie N}
  {S : TKer N (Pt ℤ) (Pt ℤ)} {Go I : TKer N (Link ℤ) (Link ℤ)}
  (hS : IsGappedLapInv K X S) (hG : IsGcirc K W0 X S Go) (hI : IsInterp K X I) (hX : ‖X‖ = 1)
  (hKD : (Kker W0.toLocalTerms (fineX K.b X)).mul (Dker0 (fineX K.b X)) = 0)

include hX hS in
theorem Q_mul_Pi : (QprimeKer K X).mul (PiCirc K X S) = QprimeKer K X := by
  unfold PiCirc
  rw [YMFlow.Lib.Resolvent.mul_sub_of _ _ _ (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ (YMFlow.Lib.Resolvent.finite_Q_row K X)) (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ (YMFlow.Lib.Resolvent.finite_Q_row K X)),
    YMFlow.Lib.Resolvent.mul_one', YMFlow.Lib.Resolvent.Q_mul_P K hX hS, sub_zero]

include hS hG hI hX hKD in
theorem It_adj_mul_M : (Itilde K X S Go I).adj.mul (KfQ K W0 X) = QprimeKer K X := by
  have h := congrArg TKer.adj (YMFlow.Lib.Resolvent.M_mul_It K W0 hS hG hI hX hKD)
  rwa [YMFlow.Lib.SUChart.adj_mul_Kernels, YMFlow.Lib.Resolvent.M_adj K W0 hX.le, YMFlow.Lib.SUChart.adj_adj_Compositions] at h

include hS hX in
theorem sum_M_Pi : (KfQ K W0 X).MulSummable (PiCirc K X S) :=
  (YMFlow.Lib.Resolvent.nn_dg (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.rdM K W0 hX.le) ((locPi hS).cd (YMFlow.Lib.Resolvent.wL K)).cg).mulSummable

include hS hG hI hX in
theorem sum_Itadj_M : (Itilde K X S Go I).adj.MulSummable (KfQ K W0 X) :=
  (YMFlow.Lib.Resolvent.nn_dg (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.RD.adj (YMFlow.Lib.Resolvent.cdIt K W0 hS hG hI)) (YMFlow.Lib.Resolvent.cdM K W0 hX.le).cg).mulSummable

include hS hX hKD in
theorem Kj_mul_jcolPi : (jointKker K W0 X).mul (TKer.jcol (PiCirc K X S) 0) =
    TKer.jcol (KfQ K W0 X) (-QprimeKer K X) := by
  rw [(YMFlow.Lib.Resolvent.clause1 K W0 X hX).2, YMFlow.Lib.Resolvent.jblock_mul_jcol _ _ _ _ _ _ (sum_M_Pi K W0 hS hX)
      (mulSummable_zero_right _) (YMFlow.Lib.Resolvent.mulSummable_neg (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ (YMFlow.Lib.Resolvent.finite_Q_row K X)))
      (mulSummable_zero_right _),
    YMFlow.Lib.Resolvent.M_mul_Pi K W0 hX hKD hS, YMFlow.Lib.Resolvent.neg_mul' (QprimeKer K X) (PiCirc K X S), Q_mul_Pi K hS hX]
  simp only [YMFlow.Lib.Resolvent.mul_zero', add_zero]

include hS hX in
theorem clause7_sum13 : (jointKker K W0 X).MulSummable (TKer.jcol (PiCirc K X S) 0) := by
  rw [(YMFlow.Lib.Resolvent.clause1 K W0 X hX).2]
  exact mulSummable_jblock_jcol (sum_M_Pi K W0 hS hX) (mulSummable_zero_right _)
    (YMFlow.Lib.Resolvent.mulSummable_neg (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ (YMFlow.Lib.Resolvent.finite_Q_row K X))) (mulSummable_zero_right _)

include hS hG hI hX hKD in
theorem clause7_sum14 : (XiC (Itilde K X S Go I)).adj.MulSummable
    ((jointKker K W0 X).mul (TKer.jcol (PiCirc K X S) 0)) := by
  rw [Kj_mul_jcolPi K W0 hS hX hKD]
  unfold XiC
  rw [jcol_adj, YMFlow.Lib.Resolvent.adj_one]
  exact mulSummable_jrow_jcol (sum_Itadj_M K W0 hS hG hI hX) (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ YMFlow.Lib.Resolvent.finite_one_row)

include hS hG hI hX hKD in
/-- **`Ξ_c*𝒦(A∘, 0) = 0`** for `A∘ = ΠA` (B:445-449). -/
theorem clause7_vi : (XiC (Itilde K X S Go I)).adj.mul ((jointKker K W0 X).mul (TKer.jcol (PiCirc K X S) 0)) = 0 := by
  rw [Kj_mul_jcolPi K W0 hS hX hKD]
  unfold XiC
  rw [jcol_adj, YMFlow.Lib.Resolvent.adj_one, jrow_mul_jcol _ _ _ _ (sum_Itadj_M K W0 hS hG hI hX)
      (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ YMFlow.Lib.Resolvent.finite_one_row), It_adj_mul_M K W0 hS hG hI hX hKD, YMFlow.Lib.Resolvent.one_mul', add_neg_cancel]

include hS hG hI hX in
theorem clause7_sum11 : (jointKker K W0 X).MulSummable (XiC (Itilde K X S Go I)) := by
  rw [(YMFlow.Lib.Resolvent.clause1 K W0 X hX).2]
  unfold XiC
  exact mulSummable_jblock_jcol (YMFlow.Lib.Resolvent.sum_M_It K W0 hS hG hI hX) (YMFlow.Lib.Resolvent.mulSummable_of_finR _ _ YMFlow.Lib.Resolvent.finite_one_col)
    (YMFlow.Lib.Resolvent.mulSummable_neg (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ (YMFlow.Lib.Resolvent.finite_Q_row K X))) (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ YMFlow.Lib.Resolvent.finite_one_row)

include hS hG hI hX hKD in
theorem clause7_sum12 : (XiC (Itilde K X S Go I)).adj.MulSummable
    ((jointKker K W0 X).mul (XiC (Itilde K X S Go I))) := by
  rw [YMFlow.Lib.Resolvent.Kj_mul_XiC K W0 hS hG hI hX hKD]
  unfold XiC
  rw [jcol_adj, YMFlow.Lib.Resolvent.adj_one]
  exact mulSummable_jrow_jcol (mulSummable_zero_right _) (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ YMFlow.Lib.Resolvent.finite_one_row)

include hS hG hI hX hKD in
/-- **`Ξ_c*𝒦Ξ_c = 1 - Q'𝒢∘Q'*`.** -/
theorem XiC_K_XiC : (XiC (Itilde K X S Go I)).adj.mul ((jointKker K W0 X).mul (XiC (Itilde K X S Go I))) =
    TKer.one - (QprimeKer K X).mul (Go.mul (QprimeKer K X).adj) := by
  rw [YMFlow.Lib.Resolvent.Kj_mul_XiC K W0 hS hG hI hX hKD]
  unfold XiC
  rw [jcol_adj, YMFlow.Lib.Resolvent.adj_one, jrow_mul_jcol _ _ _ _ (mulSummable_zero_right _) (YMFlow.Lib.Resolvent.mulSummable_of_finL _ _ YMFlow.Lib.Resolvent.finite_one_row),
    YMFlow.Lib.Resolvent.mul_zero', zero_add, YMFlow.Lib.Resolvent.one_mul', YMFlow.Lib.Resolvent.Q_mul_It K hS hI hX]

end Block

end YMFlow.M3.Proofs.Joint
