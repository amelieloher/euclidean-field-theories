module

public import SigmaModel.Proofs.Lift.ResampleCoupled.Iteration

/-! Contract, merge, and retain agreement at all later levels (L3830–L3844). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ResampleCoupled

variable {n J : ℕ} {X : TorusChain} {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
  {A : ℕ → ℝ} [IsProbabilityMeasure (sphUnif n)] {H : HistorySetup n J X g b β A}

/-- A maximal block step has the total variation bound in the long-mean branch. -/
structure MergeStep (n : ℕ) (G : StepGrid) (b : ℝ) (c : ℝ) where
  coupling : BlockCoupling n G b
  bound : ∀ q q' d, 0 ≤ d → (∀ x, ‖(q x : Amb n) - q' x‖ ≤ d) →
    Nat.card {x : G.block // q x ≠ q' x} ≤ 18 →
    3 / 4 ≤ ‖liftBlockMean G q‖ → 3 / 4 ≤ ‖liftBlockMean G q'‖ →
    coupling.kernel (q,q') {z | z.1 ≠ z.2} ≤ ENNReal.ofReal (c*d)

/-- The history-level probability estimate from the first moment and the length tests. -/
theorem merge_history (l k : ℕ) (hlk : l ≤ k) (hk : k < J) (hgap : 4 ≤ k-l)
    (P₀ : PairData H l (by omega)) (S₀ : Finset (X.Grp l))
    (hS₀ : S₀.card ≤ 18) (hs₀ : P₀.supported S₀)
    (a C₀ C₁ E D Cg B c : ℝ) (ha : 0 < a) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁) (hE : 0 ≤ E) (hD : 0 < D) (hB : 1 ≤ B) (hc : 0 ≤ c)
    (hc' : c ≤ 2*C₁*Real.sqrt B)
    (hscale : 1+((k-l:ℕ):ℝ) ≤ D*B)
    (hgeom : (1/2:ℝ)^((k-l)/2) ≤ Cg*(1+((k-l:ℕ):ℝ))^(-a))
    (hd : P₀.expectedChord ≤ ENNReal.ofReal (C₀*B^(-(1/2:ℝ))))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hw : WindowBudget H l ((k-l)/2) δ (ENNReal.ofReal (E*B^(-(a+1)))))
    (rot : ∀ j, j < J → RotateStep n (g j) (b j))
    (merge : MergeStep n (g (l+(k-l)/2)) (b (l+(k-l)/2)) c) :
    ∃ P : PairData H J le_rfl,
      P.law (PairData.disagreement (X := X) (j := J) (n := n) k) ≤
        ENNReal.ofReal ((36*C₁*C₀*Cg+(144*C₁*E+E)*D^a)*(1+((k-l:ℕ):ℝ))^(-a)) := by
  classical
  let u := (k-l)/2
  let m := l+u
  have hm : m < J := by dsimp [m,u]; omega
  have hmk : m+1 ≤ k := by dsimp [m,u]; omega
  let d := ENNReal.ofReal (C₀*B^(-(1/2:ℝ)))
  let ε := ENNReal.ofReal (E*B^(-(a+1)))
  obtain ⟨P,S,hS,hs,hD'⟩ := rotate_window l u hm P₀ S₀ hS₀ hs₀ d ε hd δ hδ hw rot
  obtain ⟨hsmall,hbad⟩ := hw m (by dsimp [m]; omega) le_rfl hm
  let Q := P.append hm merge.coupling
  let R := ENNReal.ofReal ((36*C₁*C₀*Cg+(144*C₁*E+E)*D^a)*(1+((k-l:ℕ):ℝ))^(-a))
  have hprob : Q.law (PairData.disagreement (X := X) (j := m+1) (n := n) (m+1)) ≤ R := by
    refine (P.append_merge hm merge.coupling S hS hs δ hδ hsmall c hc merge.bound).trans ?_
    calc
      _ ≤ ENNReal.ofReal (18*c)*((1/2:ℝ≥0∞)^u*d+4*ε)+ε := by
        gcongr
        exact hbad P S hS
      _ ≤ R := merge_budget a C₀ C₁ E D Cg B c (k-l) ha hC₀ hC₁ hE hD hB hc hc'
        hscale hgeom
  obtain ⟨V,hV⟩ := extend_pair (m+1) (by omega) Q R hprob rot
  exact ⟨V, (measure_mono (PairData.disagreement_mono hmk)).trans hV⟩

end SigmaModel.ResampleCoupled
