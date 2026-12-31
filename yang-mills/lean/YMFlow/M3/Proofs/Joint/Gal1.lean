module

public import YMFlow.M3.Proofs.Joint.Vec
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.Resolvent.PK1
public import YMFlow.Lib.Resolvent.RX3

/-!
# x.joint, helper: the gapped inverse `S∘ = (𝒟∘*𝒟∘)⁻¹` and the projection `Π` (B:406-408)

For `S∘` with `IsGappedLapInv`: `S∘`, `𝒟∘`, `𝒟∘⁺ = S∘𝒟∘*` and `P = 𝒟∘𝒟∘⁺ = 1 - Π` are local; `𝒟∘⁺𝒟∘ = intOne`,
`P² = P`, `S∘* = S∘`, `P* = P`, `Π* = Π`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Joint

open YMFlow YMFlow.Lib.Ward

variable {N : ℕ}

/-! ## The identity kernels -/

theorem n3_I3_le {α : Type} [DecidableEq α] (a b : α) : n3 (I3 a b) ≤ if a = b then 1 else 0 := by
  unfold I3
  split_ifs
  · simp [n3]
  · simp [n3_zero]

theorem ll_I3 {α : Type} [DecidableEq α] {w : α → ℝ} (hw : ∀ a, 0 ≤ w a) : LL w w I3 := by
  have h : GD w w I3 := fun K => ⟨K, 1, zero_le_one, fun a b => by
    refine (mul_le_mul_of_nonneg_right (n3_I3_le a b) (pow_nonneg (hw b) K)).trans ?_
    split_ifs with h
    · subst h; simp
    · simp only [zero_mul, one_mul]; exact pow_nonneg (hw a) K⟩
  refine ⟨h, ?_⟩
  have e : (fun b a => I3 a b : α → α → T3) = I3 := by
    funext b a; unfold I3; simp only [eq_comm]
  rw [e]
  exact h

theorem loc_one {S : Type} [DecidableEq S] (dS : SiteData S) : YMFlow.Lib.Resolvent.Loc dS dS (TKer.one : TKer N S S) := by
  classical
  unfold YMFlow.Lib.Resolvent.Loc
  rw [one_lab]
  exact ll_I3 (YMFlow.Lib.Resolvent.wS_nonneg dS)

open scoped Classical in

/-! ## The gapped inverse -/

section Gapped

variable {ε : ℝ} (K : Construction N ε) (X : Lie N)

variable {K X} {S : TKer N (Pt ℤ) (Pt ℤ)} (hS : IsGappedLapInv K X S)
include hS

theorem locPi : YMFlow.Lib.Resolvent.Loc (fineLinkSites K.b) (fineLinkSites K.b) (PiCirc K X S) :=
  (Loc.sub (hF := (loc_one _))) (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.locP hS)

/-- **`𝒟∘⁺𝒟∘ = intOne`.** -/
theorem Dp_mul_D : (DcircPlus K X S).mul (fineD K.b X) = intOne K.b := by
  unfold DcircPlus
  rw [YMFlow.Lib.Resolvent.assoc_dlg' (YMFlow.Lib.Resolvent.wP K) (YMFlow.Lib.Resolvent.wL K) ((YMFlow.Lib.Resolvent.locS hS).rd (YMFlow.Lib.Resolvent.wP K)) (YMFlow.Lib.Resolvent.locD K X).adj ((YMFlow.Lib.Resolvent.locD K X).cd (YMFlow.Lib.Resolvent.wP K)).cg]
  exact hS.2.2.2.2.1

theorem Dp_rows (n : Fin 3) (x : Pt ℤ) (e : Link ℤ) (hx : InCoarseZ K.b x) : DcircPlus K X S n x e = 0 := by
  unfold DcircPlus TKer.mul
  simp [hS.1 _ x _ (Or.inl hx)]

/-- **`P² = P`.** -/
theorem P_mul_P :
    ((fineD K.b X).mul (DcircPlus K X S)).mul ((fineD K.b X).mul (DcircPlus K X S)) =
      (fineD K.b X).mul (DcircPlus K X S) := by
  rw [YMFlow.Lib.Resolvent.assoc_dlg' (YMFlow.Lib.Resolvent.wP K) (YMFlow.Lib.Resolvent.wL K) ((YMFlow.Lib.Resolvent.locD K X).rd (YMFlow.Lib.Resolvent.wL K)) (YMFlow.Lib.Resolvent.locDp hS) ((YMFlow.Lib.Resolvent.locP hS).cd (YMFlow.Lib.Resolvent.wL K)).cg,
    ← YMFlow.Lib.Resolvent.assoc_dlg' (YMFlow.Lib.Resolvent.wL K) (YMFlow.Lib.Resolvent.wP K) ((YMFlow.Lib.Resolvent.locDp hS).rd (YMFlow.Lib.Resolvent.wP K)) (YMFlow.Lib.Resolvent.locD K X) ((YMFlow.Lib.Resolvent.locDp hS).cd (YMFlow.Lib.Resolvent.wL K)).cg,
    Dp_mul_D hS, YMFlow.Lib.Resolvent.intOne_mul _ fun n x e hx => Dp_rows hS n x e hx]

end Gapped

end YMFlow.M3.Proofs.Joint
