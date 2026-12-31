module

public import SigmaModel.Proofs.Cost.PathMoments.Apply

/-!
# Short-depth angular inputs on a fixed history (L5055–L5059)
-/

public section

open MeasureTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator
open Classical

namespace SigmaModel.CostPathMoments

open CostPathLength CostPathLength.HistoryPath

/-- The two angular bounds, specialized to one history and auxiliary moment. -/
structure AngularInputs {n J : ℕ} (X : TorusChain) (g : ℕ → StepGrid)
    (B : ℕ → ℝ) (μ : Measure (X.LocHistory J n)) (k : ℕ) (m T K : ℝ) : Prop where
  tensor : ∀ (l h : ℕ) (hk : l + h ≤ J), l + h ≤ k →
    (h : ℝ) ≤ 2 * B (l + h) ^ (2 / 3 : ℝ) →
    ∀ y : X.Grp (l + h),
      let S := Finset.univ.filter (fun x => X.liftAncestor g l h x = y)
      let α := B (l + h) / B l
      eLpNorm (fun v =>
        let e : Amb n := v ⟨l + h, Nat.lt_succ_of_le hk⟩ y
        let P : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.vecMulVec e e
        let M := (S.card : ℝ)⁻¹ • ∑ x ∈ S,
          let u : Amb n := v ⟨l, by omega⟩ x
          Matrix.vecMulVec u u
        P * M * P - ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • P)
        (ENNReal.ofReal m) μ ≤
          ENNReal.ofReal (T * (1 + Real.log (B (l + h))) ^ 2 / B (l + h))
  chord : ∀ (l h : ℕ) (hk : l + h ≤ J), l + h ≤ k →
    (h : ℝ) ≤ 2 * B (l + h) ^ (2 / 3 : ℝ) →
    ∀ y : X.Grp l,
      eLpNorm (fun v => (v ⟨l, by omega⟩ y : Amb n) -
        v ⟨l + h, Nat.lt_succ_of_le hk⟩ (X.liftAncestor g l h y))
        (ENNReal.ofReal (4 * m)) μ ≤
          ENNReal.ofReal (K * Real.sqrt (h / B (l + h)))

theorem angularSteps_of_inputs {n J : ℕ} {X : TorusChain} (W : HistoryPath X n J)
    [IsProbabilityMeasure W.μ] {m T K γ : ℝ} (hm : 1 ≤ m) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hγ : 0 ≤ γ) (hB : ∀ k ≤ W.m, 1 ≤ W.B k)
    (hrat : ∀ k ≤ W.m,
      let l := costNextLevel W.B k
      1 / 2 ≤ W.B k / W.B l ∧ W.B k / W.B l ≤ 1 ∧
        1 - W.B k / W.B l ≤ 4 * γ * W.B k ^ (-(1 / 3 : ℝ)) ∧ W.B l ≤ 2 * W.B k)
    (input : AngularInputs X W.g W.B W.μ W.m m T K) :
    AngularSteps W m (49 * T + (4 * γ) ^ 2 + 4 * K ^ 4) := by
  refine ⟨hB, fun k hk => ⟨(hrat k hk).1, (hrat k hk).2.1, (hrat k hk).2.2.2⟩, ?_⟩
  intro l h hJ hk hl x
  have hrat' := hrat (l + h) hk
  rw [← hl] at hrat'
  have hdep := next_depth (hB (l + h) hk)
  rw [← hl, show l + h - l = h by omega] at hdep
  exact W.cellError_bound l h hJ m T K γ hm hT hK hγ (hB (l + h) hk)
    hrat'.2.1 hrat'.2.2.1 hdep (input.tensor l h hJ hk hdep)
    (input.chord l h hJ hk hdep) x

/-- The concrete rectangle uses its decidable equality, while the abstract
history uses classical decidability. The filtered fibres agree. -/
theorem angularInputs_rect {n J : ℕ} (t : ℕ → ℕ) [∀ i, NeZero (t i)]
    (g : ℕ → StepGrid) (b B : ℕ → ℝ) (β m Ct Cc : ℝ) (m₀ : ℕ)
    (htensor : ∀ (l h : ℕ) (hk : l + h ≤ J), l + h ≤ m₀ →
      (h : ℝ) ≤ 2 * B (l + h) ^ (2 / 3 : ℝ) → ∀ y : (rectChain t t).Grp (l + h),
      let X := rectChain t t
      let S := Finset.univ.filter (fun x => X.liftAncestor g l h x = y)
      let μ := X.locHistoryLaw (n := n) g b β J
      let α := B (l + h) / B l
      eLpNorm (fun v =>
        let e : Amb n := v ⟨l + h, Nat.lt_succ_of_le hk⟩ y
        let proj : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.vecMulVec e e
        let M := (S.card : ℝ)⁻¹ • ∑ x ∈ S,
          let u : Amb n := v ⟨l, by omega⟩ x
          Matrix.vecMulVec u u
        proj * M * proj - ((1 - α ^ ((n : ℝ) / ((n : ℝ) - 2))) / n) • proj)
        (ENNReal.ofReal m) μ ≤ ENNReal.ofReal (Ct * (1 + Real.log (B (l + h))) ^ 2 / B (l + h)))
    (hchord : ∀ (l h : ℕ) (hk : l+h ≤ J), l+h ≤ m₀ →
      (h : ℝ) ≤ 2 * B (l+h) ^ (2 / 3 : ℝ) → ∀ y : (rectChain t t).Grp l,
      eLpNorm (fun v => (v ⟨l, by omega⟩ y : Amb n) -
        v ⟨l+h, Nat.lt_succ_of_le hk⟩ ((rectChain t t).liftAncestor g l h y))
        (ENNReal.ofReal (4 * m)) ((rectChain t t).locHistoryLaw (n := n) g b β J) ≤
          ENNReal.ofReal (Cc * Real.sqrt (h / B (l+h)))) :
    AngularInputs (rectChain t t) g B ((rectChain t t).locHistoryLaw (n := n) g b β J)
      m₀ m Ct Cc := by
  constructor
  · intro l h hj hk hd y
    have hh := htensor l h hj hk hd y
    dsimp only at hh ⊢
    convert hh using 1
    congr!
  · exact hchord

end SigmaModel.CostPathMoments

