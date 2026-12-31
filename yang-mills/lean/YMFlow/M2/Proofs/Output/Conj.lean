module

public import YMFlow.M2.Proofs.Output.Coef
public import YMFlow.M1.Statements.Basics
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
import YMFlow.Lib.Misc.Misc19
import YMFlow.Lib.SUChart.RJ1
import YMFlow.Lib.SUChart.SUChart03

/-!
# l.output (i): invariance under conjugation by constants, and `G'_{h,1} = 0`

The constant gauge transformation `U ↦ gUg⁻¹` of the fine torus preserves Haar measure, the tree, the region
and the torus sums; `Q_e` becomes `g Q_e g⁻¹` (part (ii) of Axiom a.average at small fields, `Q_gauge_pointwise`),
and `ρ` is a class function. So the Laplace integral at `Ad_g B` is the one at `B`, `P^Λ_j(Ad_g B) = P^Λ_j(B)`,
and the derivatives and their limits `G'_{h,l}` are invariant. A linear functional invariant under conjugation
is `0` (Statement 2.10, `commutant`, copied), so `G'_{h,1} = 0`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Output

open MeasureTheory Filter Topology Finset

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem torusPj_conj (K : Construction N ε) (hL : _root_.YMFlow.M2.Laplace.Stmt N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (Lc : ℕ+) (g : SU N) (j : ℕ) (B : Field (Torus Lc) (Lie N)) :
    torusPj K W H (K.fineSide Lc) j (fun f => adSU g (B f)) = torusPj K W H (K.fineSide Lc) j B :=
  torusPj_inv K hL W hW H Lc (fun B f => adSU g (B f))
    (fun _ β B hc' hc'δ => Lib.SUChart.laplaceInt_conj K W Lc g hc'.le hc'δ β B) j B

theorem adSU_sum_atLink {R : Type} [CommRing R] [DecidableEq R] {l : ℕ} (g : SU N) (es : Fin l → Link R)
    (Xs : Fin l → Lie N) (t : Fin l → ℝ) :
    (fun f => adSU g ((∑ i, t i • atLink (es i) (Xs i)) f)) =
      ∑ i, t i • atLink (es i) (adSU g (Xs i)) := by
  funext f
  simp only [Finset.sum_apply, Pi.smul_apply]
  change Lib.SUChart.adLIE g _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  congr 1
  by_cases h : f = es i
  · subst h; simp [atLink]; rfl
  · simp [atLink, h]

/-- **`G'_{h,l}` is invariant under conjugation by constants.** -/
theorem gprime_conjInv {K : Construction N ε} (hy : Hyps N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (h l : ℕ) : (GprimeZ K H q (W 0).kernel (actionForms W) h l).ConjInv := by
  intro V es Xs
  refine hy.gprime_eq W hW H h l es es Xs (fun s => adSU V (Xs s)) 0 fun Lc _ => ?_
  exact dirDeriv_comp _ (fun B f => adSU V (B f)) (torusPj_conj K hy.hL W hW H Lc V _) _ _ _ _
    (adSU_sum_atLink V _ Xs)

/-- **`G'_{h,1} = 0`.** -/
theorem gprime_one {K : Construction N ε} (hy : Hyps N ε K) {q : ℕ}
    (W : Fin (q + 1) → LocalAction N c Cj) (hW : ∃ C : ℝ, SecondDerivBounds (W 0).toLocalTerms C)
    (H : HaarChart N) (h : ℕ) : GprimeZ K H q (W 0).kernel (actionForms W) h 1 = 0 := by
  funext es
  set F := GprimeZ K H q (W 0).kernel (actionForms W) h 1 es
  have hinv := gprime_conjInv hy W hW H h 1
  let f : Lie N →L[ℝ] ℝ := (ContinuousMultilinearMap.ofSubsingleton ℝ (Lie N) ℝ (0 : Fin 1)).symm F
  have hf : ∀ X, f X = F (fun _ => X) := fun X => rfl
  have h0 := (Lib.Misc.commutant N).2.2.2 f.toLinearMap fun V X => by
    change f (adSU V X) = f X
    rw [hf, hf]
    exact hinv V es (fun _ => X)
  ext Xs
  have e : Xs = fun _ => Xs 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  rw [e, ← hf]
  have := LinearMap.congr_fun h0 (Xs 0)
  simpa using this

end YMFlow.M2.Proofs.Output
