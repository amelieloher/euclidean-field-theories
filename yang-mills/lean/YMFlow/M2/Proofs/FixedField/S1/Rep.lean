module

public import YMFlow.M2.Proofs.FixedField.S1.Setting
public import YMFlow.M2.Proofs.FixedField.S1.Bch
public import YMFlow.Lib.Taylor.Taylor35

/-!
# l.fixedfield, Step 1: `Φ(exp(a)U₀)` in flat coordinates

If `exp(L_e) = U₀_e` for every link, `U₀ = 1` on the tree and `exp(Bch(ιa, L)_e) = exp((ιa)_e) exp(L_e)`, then
`exp(a)U₀ = exp(Bch(ιa, L))`, so `Φ(exp(a)U₀, exp(σB)) = Fphi(Bch(ιa, L), σB)` and
`W_h(exp(a)U₀) = W_h(exp(Bch(ιa, L)))`.
-/

@[expose] public section

noncomputable section

open YMFlow.Lib.OneStep (psi_contDiffAt_zero)
open YMFlow.Lib.Resolvent (treeExt)
open YMFlow.Lib.SUChart (coordE_apply expSU_zero')
open YMFlow.Lib.Taylor (Fphi torusPhi_eq_Fphi)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- `A ↦ W(exp A)` on the fine fields. -/
def psiW {Lf : ℕ+} (W : LocalTerms N c Cj) (A : Field (Torus Lf) (Lie N)) : ℝ := W.onTorus (expField A)

theorem Uz_eq (K : Construction N ε) (Lc : ℕ+) (U₀ : Field (Torus (K.fineSide Lc)) (SU N))
    (L : Fld K Lc) (a : FE K Lc) (hL : ∀ e, expSU (L e) = U₀ e) (hT : ∀ e, inTreeT K.b e → U₀ e = 1)
    (hB : ∀ e, expSU (Bch (iotaF K Lc a, L) e) = expSU (iotaF K Lc a e) * expSU (L e)) :
    Uz K Lc U₀ a = expField (Bch (iotaF K Lc a, L)) := by
  funext e
  show treeExt K.b (K.fineSide Lc) _ e = expSU (Bch (iotaF K Lc a, L) e)
  rw [hB e, hL e]
  by_cases he : inTreeT K.b e
  · simp only [treeExt, dif_pos he, iotaF_tree K Lc a he, hT e he, expSU_zero', mul_one]
  · simp only [treeExt, dif_neg he]
    rw [← iotaF_free K Lc a ⟨e, he⟩]

theorem phi_Uz_eq (K : Construction N ε) (W0 : LocalAction N c Cj) (Lc : ℕ+)
    (U₀ : Field (Torus (K.fineSide Lc)) (SU N)) (L : Fld K Lc) (a : FE K Lc)
    (B : Field (Torus Lc) (Lie N)) (σ : ℝ) (hL : ∀ e, expSU (L e) = U₀ e)
    (hT : ∀ e, inTreeT K.b e → U₀ e = 1)
    (hB : ∀ e, expSU (Bch (iotaF K Lc a, L) e) = expSU (iotaF K Lc a e) * expSU (L e)) :
    torusPhi K W0 (Uz K Lc U₀ a) (Vs B σ) = Fphi K W0 Lc (Bch (iotaF K Lc a, L), σ • B) := by
  rw [Uz_eq K Lc U₀ L a hL hT hB]
  exact torusPhi_eq_Fphi K W0 Lc _ _

theorem W_Uz_eq (K : Construction N ε) (W : LocalTerms N c Cj) (Lc : ℕ+)
    (U₀ : Field (Torus (K.fineSide Lc)) (SU N)) (L : Fld K Lc) (a : FE K Lc)
    (hL : ∀ e, expSU (L e) = U₀ e) (hT : ∀ e, inTreeT K.b e → U₀ e = 1)
    (hB : ∀ e, expSU (Bch (iotaF K Lc a, L) e) = expSU (iotaF K Lc a e) * expSU (L e)) :
    W.onTorus (Uz K Lc U₀ a) = psiW W (Bch (iotaF K Lc a, L)) := by
  rw [Uz_eq K Lc U₀ L a hL hT hB]
  rfl

/-- `U₀ = Uz 0`. -/
theorem Uz_zero (K : Construction N ε) (Lc : ℕ+) (U₀ : Field (Torus (K.fineSide Lc)) (SU N))
    (hT : ∀ e, inTreeT K.b e → U₀ e = 1) : Uz K Lc U₀ 0 = U₀ := by
  funext e
  show treeExt K.b (K.fineSide Lc) _ e = U₀ e
  by_cases he : inTreeT K.b e
  · simp only [treeExt, dif_pos he, hT e he]
  · simp only [treeExt, dif_neg he, coordE_apply]
    simp [expSU_zero']

theorem psiW_contDiffAt (W : LocalTerms N c Cj) (Lf : ℕ+) (n : ℕ) :
    ContDiffAt ℝ n (psiW (Lf := Lf) W) 0 :=
  psi_contDiffAt_zero W Lf

end YMFlow.M2.Proofs.FixedField.S1
