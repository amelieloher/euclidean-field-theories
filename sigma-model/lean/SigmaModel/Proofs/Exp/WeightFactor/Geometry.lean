module

public import SigmaModel.Statements.Exp.WeightContinuity

/-! # Common geometry of WeightFactorContinuity (L7073–L7078, L7092) -/

public section

namespace SigmaModel.WeightFactor

variable {X Y : StepData} {a t : ℝ} {σ : ℕ → ℕ → ℝ}

theorem same_scalars (h : X.IsNear Y a σ t) :
    X.S.c₀ = Y.S.c₀ ∧ X.S.dStar = Y.S.dStar ∧ X.S.rStar = Y.S.rStar := by
  obtain ⟨_, _, ⟨ε, ε', c, d, R, hX, hY, _⟩, _⟩ := h
  rw [hX, hY]
  exact ⟨rfl, rfl, rfl⟩

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G']
 
/-- The common geometric and incoming data of a mixed factor integral. -/
structure Common (X Y : StepOn 𝕜 n G G') : Prop where
  same : Y = { X with O := Y.O, S := Y.S, poly := Y.poly }
  c₀ : X.S.c₀ = Y.S.c₀
  dStar : X.S.dStar = Y.S.dStar
  rStar : X.S.rStar = Y.S.rStar

theorem common_of_near (h : X.IsNear Y a σ t)
    (T : Periods G) (T' : Periods G') (F : TermFamily 𝕜 n G) (K : WeightFamily 𝕜 n G) :
    Common (⟨X, T, T', F, K⟩ : StepOn 𝕜 n G G') ⟨Y, T, T', F, K⟩ := by
  obtain ⟨hc, hd, hR⟩ := same_scalars h
  refine ⟨?_, hc, hd, hR⟩
  exact congrArg (fun Z => StepOn.mk Z T T' F K) h.same

namespace Common

variable {X Y : StepOn 𝕜 n G G'} (h : Common X Y)

include h

theorem supp (l : StepLabel G G') : X.supp l = Y.supp l := by
  rw [h.same]
  rfl

theorem graph (C : Finset (StepLabel G G')) :
    X.selections.graph X.T' C = Y.selections.graph Y.T' C := by
  rw [h.same]
  rfl

theorem goodOutput (C : Finset (StepLabel G G')) (V : Config G' n) :
    X.GoodOutput C V ↔ Y.GoodOutput C V := by
  rw [h.same]
  rfl

theorem validSel (C : Finset (StepLabel G G')) : X.ValidSel C ↔ Y.ValidSel C := by
  rw [h.same]
  constructor <;> intro hC <;>
    exact ⟨hC.declared, hC.old, hC.disjoint, hC.assigned, hC.power⟩

theorem free (B : Finset G') (m : Finset (Mark G G')) :
    X.free B m = Y.free B m := by
  rw [h.same]
  rfl

theorem fixed (B : Finset G') (m : Finset (Mark G G')) :
    X.fixed B m = Y.fixed B m := by
  rw [h.same]
  rfl

theorem drawn (B : Finset G') (m : Finset (Mark G G')) :
    X.drawn B m = Y.drawn B m := by
  rw [h.same]
  rfl

theorem chart_factor (s : StepState n G G') (o : G') :
    X.factor s (.chart o) = Y.factor s (.chart o) := by
  rw [h.same]
  rfl

theorem old_factor (s : StepState n G G') (P : Finset G) (J : Finset (EdgeOf G)) :
    X.factor s (.old P J) = Y.factor s (.old P J) := by
  rw [h.same]
  rfl

theorem prof_factor (s : StepState n G G') (e : EdgeOf G ⊕ G') :
    X.factor s (.prof e) = Y.factor s (.prof e) := by
  rw [h.same]
  rfl

theorem smooth_factor (s : StepState n G G') (o : G') (P : Finset G') (r : Fin 3) :
    X.factor s (.term .smooth o P r) = Y.factor s (.term .smooth o P r) := by
  rw [h.same]
  rfl

end Common
end SigmaModel.WeightFactor
