module

public import SigmaModel.Statements.Cost.Separation
public import SigmaModel.Statements.Screen.Inverse

/-!
# Decrease of the rotation cost
p.scr.decrease, e.scr.amplitude, u.s1415.interior and u.s1415.commbounds,
L5991–L6079. The hypotheses refer to finite box costs and allow unbounded box sides.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel

open FormCalc Bg

/-- e.scr.amplitude, L6003–L6009. Uses FormCalc.CostSub.Stmt and
ScreenTraceMaximum.Stmt. The dyadic coefficients come from successive tile means.
Bg.FibreMeasurable.Stmt supplies measurability; the zero trial gives integrability. -/
def ScreenAmplitude.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ K G : ℝ, 0 < K → 0 ≤ G →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ), IsScreenScaleData n L J K β B →
    ∀ (t w k : ℕ), J ≤ k → IsScreenBox t w (L ^ k) →
    ∀ (a : Site t w) (A : Fin n × Fin n), A ∈ planes n →
    let X := square a (L ^ k)
    let r₀ := L ^ J
    ∀ (s : ℝ), (r₀ : ℝ) ≤ s →
    ∀ (T : Finset (Finset (Site t w))) (g : Site t w → ℝ), T ⊆ screenTiles X a r₀ →
    (∀ x ∈ X, |g x| ≤ 1 ∧ (x ∉ T.biUnion id → g x = 0)) →
    (∀ x ∈ X, ∀ y ∈ X, siteDist x y = 1 → |g x - g y| ≤ G / r₀) →
    ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      μ.bind (condUpdate β X) = μ →
      let M := screenTraceBound L r₀ J β B X μ
      M < ⊤ →
      let V := rotArr g (fun _ => planeGen A.1 A.2)
      (∫ η, ‖boxPair β s X V η‖ ^ 2 ∂μ) ≤ C * M.toReal * (T.biUnion id).card / β

/-- u.s1415.interior, L6010–L6022. Uses ScreenAmplitude.Stmt, Bg.LocalisationPair.Stmt
FormCalc.HodgeDifference.Stmt and Bg.LawInstances.Stmt. The cutoff pair is unique.
Bg.FibreLabelsMeasurable.Stmt gives measurable site pairings for its norm and
Bg.FibreMeasurable.Stmt handles the boundary-strip pairing. -/
def ScreenInterior.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ K : ℝ, 0 < K →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ), IsScreenScaleData n L J K β B →
    ∀ (t w k : ℕ), J ≤ k → IsScreenBox t w (L ^ k) →
    ∀ (a : Site t w) (A : Fin n × Fin n), A ∈ planes n →
    let X := square a (L ^ k)
    let r₀ := L ^ J
    let h := √((r₀ : ℝ) * (L : ℝ) ^ k)
    let χ := screenInteriorCutoff X h
    let U := rotArr (𝕜 := ℝ) (fun _ : Site t w => 1) (fun _ => planeGen A.1 A.2)
    ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      μ.bind (condUpdate β X) = μ →
      let M := screenTraceBound L r₀ J β B X μ
      M < ⊤ →
      let M₀ := M.toReal * X.card / β
      let Y := fun η => (boxPair β h X U η).fst
      let W := fun η => condLaw β X η
      let m := ∫ η, ‖boxPair β h X U η‖ ^ 2 ∂μ
      Integrable (fun η => ‖boxPair β h X U η‖ ^ 2) μ ∧ m ≤ C * M₀ ∧
      ∀ (Y' : ∀ η, FormSp ℝ (W η) 1) (D : ∀ η, PairSp ℝ (W η) 0),
        (∀ η, IsLabelMul (fun l : Fin 1 → X => χ (l 0)) (Y η) (Y' η)) →
        (∀ η, WithLp.toLp 2 (Y' η, D η) ∈ hodgeGraph ℝ (W η) (fun _ => h / √β) 0) →
        Integrable (fun η => ‖Y' η‖ ^ 2 + ‖D η‖ ^ 2) μ ∧
        (∫ η, ‖Y' η‖ ^ 2 + ‖D η‖ ^ 2 ∂μ) ≤ C * M₀ ∧
        Integrable (fun η => ⟪boxCls β X U η, Y η - Y' η⟫_ℝ) μ ∧
        |∫ η, ⟪boxCls β X U η, Y η - Y' η⟫_ℝ ∂μ| ≤
          C * √(m * M₀ * h / (L : ℝ) ^ k)

/-- u.s1415.commbounds, the two-form estimate at L6034–L6042.
Uses ScreenPairWedge.Stmt, ScreenProfile.Stmt, CostLevelPartition.Stmt and CostLevelCount.Stmt.
Take `S = L ^ k` in Cost. `IsScreenBox` gives both period bounds, including period zero.
ScreenInverseMeasurable.Stmt applies after extending the field by zero on labels off X.
The unresolved site pairs use the trivial L² bound. -/
def ScreenCommTwoBound.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ (K : ℝ) (χ : Amb 2 → ℝ), 0 < K → IsScreenCutoff χ →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ), IsScreenScaleData n L J K β B →
    ∀ (t w k : ℕ), J ≤ k → IsScreenBox t w (L ^ k) →
    ∀ (a : Site t w) (A : Fin n × Fin n), A ∈ planes n →
    let X := square a (L ^ k)
    let r₀ := L ^ J
    let u := screenProfileInner r₀ (1 / 100)
    ∀ (v : ℝ), Real.exp 1 * u ≤ v →
    ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      μ.bind (condUpdate β X) = μ →
      let M := screenTraceBound L r₀ J β B X μ
      M < ⊤ →
      let f := fun x y : Site t w => screenProfileAt (screenProfile χ u v) y x
      let V := fun η => cls (condLaw β X η) fun q I =>
        (screenCommForm (fun x y : X => f x y) (planeGen A.1 A.2) q I : ℂ)
      (∫ η, screenInverseSq (fun _ => (r₀ : ℝ) / √β) (V η) ∂μ) ≤
        C * M.toReal * X.card * v ^ 2 / β ^ 2

open Classical in
/-- u.s1415.commbounds, the interior score estimate at L6044–L6049.
Uses ScreenPairScore.Stmt and ScreenProfile.Stmt. Successive tile centres give
differences of translates. The restriction to retained labels is part of the source.
ScreenInverseMeasurable.Stmt supplies integrability of its continuous source's inverse norm. -/
def ScreenCommOneBound.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ (K : ℝ) (χ : Amb 2 → ℝ), 0 < K → IsScreenCutoff χ →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ), IsScreenScaleData n L J K β B →
    ∀ (t w k : ℕ), J ≤ k → IsScreenBox t w (L ^ k) →
    ∀ (a : Site t w) (A : Fin n × Fin n), A ∈ planes n →
    let X := square a (L ^ k)
    let r₀ := L ^ J
    let u := screenProfileInner r₀ (1 / 100)
    ∀ (v : ℝ), Real.exp 1 * u ≤ v →
    ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      μ.bind (condUpdate β X) = μ →
      let M := screenTraceBound L r₀ J β B X μ
      M < ⊤ →
      let f := fun x y : Site t w => screenProfileAt (screenProfile χ u v) y x
      let T := (screenTiles X a r₀).filter fun D =>
        ∀ y ∈ D, ∀ x ∉ X, 4 * v + 10 ≤ siteDist y x
      let V := fun q (I : Idx (Site t w) n 1) =>
        (↑(if (I 0).1 ∈ T.biUnion id then ∑ b ∈ planes n,
          let A' := planeGen b.1 b.2
          screenBoxScore β X A' (fun x => f x (I 0).1) q *
            rotField (screenComm (planeGen A.1 A.2) A') q (I 0).1 (I 0).2 else 0) : ℂ)
      (∫ η, screenBoxInverse β r₀ X V η ∂μ) ≤
        C * M.toReal * X.card / (β * screenProfileLog u v)

/-- p.scr.decrease, L5991–L6079. Uses ScreenInterior.Stmt,
ScreenCommTwoBound.Stmt, ScreenCommOneBound.Stmt, ScreenBracket.Stmt,
ScreenWaveFilter.Stmt and ScreenWave.Stmt. Bg.LawInstances.Stmt identifies the law.
Bg.CostSmooth.Stmt supplies
measurability and the zero trial supplies integrability. The corrected statement is supplied by
IsScreenScaleData from entry; the corrected statement by IsScreenBox. -/
def ScreenDecrease.Stmt : Prop :=
  ∀ (n L : ℕ), 3 ≤ n → 2 ≤ L → ∀ K : ℝ, 0 < K →
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ), IsScreenScaleData n L J K β B →
    ∀ (t w k : ℕ), J ≤ k → IsScreenBox t w (L ^ k) →
    ∀ (a : Site t w) (h : ℝ),
      let X := square a (L ^ k)
      let r₀ := L ^ J
      √((r₀ : ℝ) * (L : ℝ) ^ k) ≤ h →
      ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
        μ.bind (condUpdate β X) = μ →
        let M := screenTraceBound L r₀ J β B X μ
        M < ⊤ →
        (∫ η, β * traceCost (condLaw β X η) (β / h ^ 2) ∂μ) ≤
          C * M.toReal / (1 + Real.log ((L : ℝ) ^ k / r₀))

end SigmaModel

