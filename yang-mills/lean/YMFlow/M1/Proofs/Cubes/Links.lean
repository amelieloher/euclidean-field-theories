module

public import YMFlow.M1.Proofs.Cubes.HolFold
import YMFlow.Lib.Resolvent.Resolvent05

/-!
# Cubes: the links of `Y₀` and of the cube `k`

`Θ_k` maps the links internal to `Y₀` bijectively onto the links internal to the cube `k`; hence
`V̄` of `U^{Θ_k}` is `(U_{[k]})^{Θ_k}`, with `U_{[k]}` equal to `U` on the links internal to the cube `k`
and to `1` elsewhere. On `Y₀`, `(V^Π)^{Θ_k} = V`, and on the cube `k`, `((U^{Θ_k})^Π) = U`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Cubes

open YMFlow

variable {N : ℕ} {L : ℕ+}

/-- On the links of `Y₀`, `(V^Π)^{Θ_k} = V`. -/
theorem pull_pullP_fold {R : ℕ} (hR : 0 < R) (hL : 3 ≤ (L : ℕ)) (k : CubeIdx (L : ℕ) R)
    (V : Field (Torus L) (SU N)) (f : Link (Torus L)) (hf : InternalY0 R f) :
    (cubeSym R k).pull (pullP (foldPt R) V) f = V f := by
  obtain ⟨x, α⟩ := f
  rw [pull_eq_pullP hL (Lib.Resolvent.cubeSym_perm R k), pullP_comp hL _ _ _ _ _ (stepAt_sym (Lib.Resolvent.cubeSym_perm R k) x α)]
  have e : ∀ y : Pt (Torus L), InY0 R y → (foldPt R ∘ (cubeSym R k).apply) y = id y := by
    intro y hy
    funext γ
    exact fold_cubeSym hR k y γ (hy γ)
  rw [pullP_congr (e x hf.1) (e _ hf.2), pullP_id]

/-- On the links of the cube `k`, `(U^{Θ_k})^Π = U`. -/
theorem pullP_fold_pull {R : ℕ} (hR : 0 < R) (hRL : R ≤ (L : ℕ)) (hL : 3 ≤ (L : ℕ))
    (k : CubeIdx (L : ℕ) R) (U : Field (Torus L) (SU N)) (l : Link (Torus L))
    (hl : InternalK R k l) : pullP (foldPt R) ((cubeSym R k).pull U) l = U l := by
  obtain ⟨x, α⟩ := l
  rw [pull_eq_pullP hL (Lib.Resolvent.cubeSym_perm R k),
    pullP_comp hL _ _ _ _ _ (stepAt_foldPt hR (by omega) x α)]
  have e : ∀ y : Pt (Torus L), InCubeK R k y → ((cubeSym R k).apply ∘ foldPt R) y = id y :=
    fun y hy => cubeSym_foldPt hR hRL k y hy
  rw [pullP_congr (e x hl.1) (e _ hl.2), pullP_id]

end YMFlow.M1.Cubes
