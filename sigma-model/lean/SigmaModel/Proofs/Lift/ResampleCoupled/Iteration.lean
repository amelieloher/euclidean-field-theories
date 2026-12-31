module

public import SigmaModel.Proofs.Lift.ResampleCoupled.PairBounds
public import SigmaModel.Proofs.Lift.ResampleCoupled.Budget

/-! Iterating the rotation coupling and retaining coalesced histories, L3830–L3844. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

/-- A block coupling with contraction at rate one half on the long-mean branch. -/
structure RotateStep (n : ℕ) (G : StepGrid) (b : ℝ) where
  coupling : BlockCoupling n G b
  contract : ∀ q q' d, 0 ≤ d → (∀ x, ‖(q x : Amb n) - q' x‖ ≤ d) →
    Nat.card {x : G.block // q x ≠ q' x} ≤ 18 →
    3 / 4 ≤ ‖liftBlockMean G q‖ → 3 / 4 ≤ ‖liftBlockMean G q'‖ →
    ∀ᵐ z ∂coupling.kernel (q,q'), ‖(z.1 : Amb n) - z.2‖ ≤ (1/2 : ℝ) * d

variable {n J : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
  {A : ℕ → ℝ} [IsProbabilityMeasure (sphUnif n)] {H : HistorySetup n J X g b β A}

open Classical in
/-- Uniform bad-event budget over all the prefixes of a half-lag window. -/
@[expose] def WindowBudget (H : HistorySetup n J X g b β A) (l u : ℕ) (δ : ℝ) (ε : ℝ≥0∞) : Prop :=
  ∀ j, l ≤ j → j ≤ l+u → ∀ hj : j < J,
    A 0 * (g j).side * δ ≤ 1/4 ∧
    ∀ (P : PairData H j hj.le) (S : Finset (X.Grp j)), S.card ≤ 18 →
      P.law (PairData.badEdges (X := X) (g := g) (j := j) (n := n)
        (S.image (parent X (g j) j (H.regular j hj).1.lawful (H.compatible j hj))) δ) ≤ ε

/-- The chained rotations retain the affected set bound and contract the initial offset. -/
theorem rotate_window (l u : ℕ) (hlu : l+u < J)
    (P₀ : PairData H l (by omega)) (S₀ : Finset (X.Grp l)) (hS₀ : S₀.card ≤ 18)
    (hs₀ : P₀.supported S₀) (d ε : ℝ≥0∞) (hd : P₀.expectedChord ≤ d)
    (δ : ℝ) (hδ : 0 ≤ δ) (hw : WindowBudget H l u δ ε)
    (rot : ∀ j, j < J → RotateStep n (g j) (b j)) :
    ∃ (P : PairData H (l+u) hlu.le) (S : Finset (X.Grp (l+u))),
      S.card ≤ 18 ∧ P.supported S ∧ P.expectedChord ≤ (1/2:ℝ≥0∞)^u*d + 4*ε := by
  classical
  have build (r : ℕ) (hr : r ≤ u) :
      ∃ (P : PairData H (l+r) (by omega)) (S : Finset (X.Grp (l+r))),
        S.card ≤ 18 ∧ P.supported S ∧ P.expectedChord ≤ (1/2:ℝ≥0∞)^r*d + 4*ε := by
    induction r with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      exact ⟨P₀,S₀,hS₀,hs₀,hd.trans (le_add_right le_rfl)⟩
    | succ r ih =>
      obtain ⟨P,S,hS,hs,hd'⟩ := ih (by omega)
      let hj : l+r < J := by omega
      let K := rot (l+r) hj
      let T := S.image (parent X (g (l+r)) (l+r) (H.regular _ hj).1.lawful
        (H.compatible _ hj))
      obtain ⟨hsmall,hbad⟩ := hw (l+r) (by omega) (by omega) hj
      have hcontract := P.append_contract hj K.coupling S hS hs δ hδ hsmall K.contract
      have hbad' := hbad P S hS
      have he : (P.append hj K.coupling).expectedChord ≤ (1/2:ℝ≥0∞)^(r+1)*d+4*ε :=
        calc
          _ ≤ (1/2:ℝ≥0∞)*P.expectedChord + 2*P.law (PairData.badEdges T δ) := hcontract
          _ ≤ (1/2:ℝ≥0∞)*((1/2:ℝ≥0∞)^r*d+4*ε) + 2*ε := by gcongr
          _ = _ := half_contract_budget r d ε
      exact ⟨P.append hj K.coupling,T,Finset.card_image_le.trans hS,
        P.append_supported hj K.coupling S hs,he⟩
  exact build u le_rfl

/-- Extend a coalesced pair to the full history. The probability of any future
disagreement is controlled by the probability at the merging level. -/
theorem extend_pair (l : ℕ) (hl : l ≤ J) (P₀ : PairData H l hl)
    (ε : ℝ≥0∞)
    (hbad : P₀.law (PairData.disagreement (X := X) (j := l) (n := n) l) ≤ ε)
    (rot : ∀ j, j < J → RotateStep n (g j) (b j)) :
    ∃ P : PairData H J le_rfl,
      P.law (PairData.disagreement (X := X) (j := J) (n := n) l) ≤ ε := by
  have build (i : ℕ) (hi : l ≤ i) (hi' : i ≤ J) :
      ∃ P : PairData H i hi',
        P.law (PairData.disagreement (X := X) (j := i) (n := n) l) ≤ ε := by
    induction i, hi using Nat.le_induction with
    | base => exact ⟨P₀,hbad⟩
    | succ i hi ih =>
      obtain ⟨P,hP⟩ := ih (by omega)
      have hJ : i < J := by omega
      exact ⟨P.append hJ (rot i hJ).coupling,
        (P.append_disagreement_le hJ (rot i hJ).coupling l hi).trans hP⟩
  exact build J hl le_rfl

end SigmaModel.ResampleCoupled
