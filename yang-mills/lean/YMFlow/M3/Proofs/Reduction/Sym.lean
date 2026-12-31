module

public import YMFlow.M3.Proofs.Reduction.Base
public import YMFlow.Lib.Ward.RV3

/-!
# l.reduction, helper: the symmetries of the vertices on one lattice

The derivatives of a local action are symmetric in their labels (`dD_perm`), so `Φ'''` and `Φ''''` of `vOne` are
invariant under all permutations of their labels.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

variable (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (H : HaarChart N) (X : Lie N)

theorem vS_eq (i a b : FLab N) : (vOne W0 W1 H X).S i a b = Lib.Ward.tT (Lib.Ward.PhL W0 X [i, a, b]) :=
  Lib.Ward.phiV_one W0 X ![i, a, b]

theorem vV4_eq (i j a b : FLab N) : (vOne W0 W1 H X).V4 i j a b = Lib.Ward.tT (Lib.Ward.PhL W0 X [i, j, a, b]) :=
  Lib.Ward.phiV_one W0 X ![i, j, a, b]

theorem vS_perm {i a b i' a' b' : FLab N} (hp : [i, a, b].Perm [i', a', b']) :
    (vOne W0 W1 H X).S i a b = (vOne W0 W1 H X).S i' a' b' := by
  rw [vS_eq, vS_eq]; exact congrArg Lib.Ward.tT (funext (Lib.Ward.PhL_perm W0 X hp))

theorem vV4_perm {i j a b i' j' a' b' : FLab N} (hp : [i, j, a, b].Perm [i', j', a', b']) :
    (vOne W0 W1 H X).V4 i j a b = (vOne W0 W1 H X).V4 i' j' a' b' := by
  rw [vV4_eq, vV4_eq]; exact congrArg Lib.Ward.tT (funext (Lib.Ward.PhL_perm W0 X hp))

theorem vS1 (i a b : FLab N) : (vOne W0 W1 H X).S i a b = (vOne W0 W1 H X).S a i b :=
  vS_perm W0 W1 H X (List.Perm.swap a i [b])

theorem vS2 (i a b : FLab N) : (vOne W0 W1 H X).S i a b = (vOne W0 W1 H X).S i b a :=
  vS_perm W0 W1 H X ((List.Perm.swap b a []).cons i)

theorem vVsw (i j a b : FLab N) : (vOne W0 W1 H X).V4 i j a b = (vOne W0 W1 H X).V4 a b i j :=
  vV4_perm W0 W1 H X (by
    have h : [i, j, a, b] = [i, j] ++ [a, b] := rfl
    have h' : [a, b, i, j] = [a, b] ++ [i, j] := rfl
    rw [h, h']; exact List.perm_append_comm)

end YMFlow.M3.Proofs.Reduction
