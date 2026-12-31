module
public import YMFlow.M2.Proofs.FormalTorus.FZ.Maj
public import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Majorant.Majorant04
public import YMFlow.Lib.Majorant.XU1

/-!
# x.formaltorus, helper (copied from x.formalz): the anchored norms of the bracket and of `𝓜_Y`
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.FormalTorus.FZ

open YMFlow YMFlow.M2

variable {N : ℕ} {Fi Co : Type}

/-! ## Splitting a tuple -/

theorem AN_eMG_le (pos : Fi ⊕ Co → Pt ℤ) {ν : ℝ} (hν : 0 ≤ ν) (G Ge : Fi → Fi → ℝ≥0∞) {mG : ℝ≥0∞}
    (hGr : Lib.Majorant.RowBound (pos ∘ Sum.inl) (pos ∘ Sum.inl) ν G mG) (S : Fi ⊕ Co → Fi ⊕ Co → ℝ≥0∞)
    (Ψ Φ : Lib.Majorant.EF Fi Co N) {YB : ℝ≥0∞} (hY : Lib.Majorant.YBound pos ν Ψ YB) (d : ℕ) :
    Lib.Majorant.AN pos ν 0 (eMG G Ge S Ψ Φ d) ≤ ∑ a : Fin (d + 1),
      (∑' q : Fi × LieIdx N, Lib.Majorant.AN pos ν (pdist (pos (Sum.inl q.1)) 0) (Lib.Majorant.ebracket Ge S Φ q.1 q.2 a)) * mG * YB :=
  (Lib.Majorant.AN_esym_le pos ν 0 _).trans (Lib.Majorant.AN_ejoin_le pos hν G hGr (Lib.Majorant.ebracket Ge S Φ) Ψ hY d)

end YMFlow.M2.Proofs.FormalTorus.FZ
