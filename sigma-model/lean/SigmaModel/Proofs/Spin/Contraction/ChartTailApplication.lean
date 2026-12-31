module

public import SigmaModel.Proofs.Spin.ChartTail.Tail
public import SigmaModel.Proofs.Spin.ChartShift.Chart
public import SigmaModel.Proofs.Spin.Contraction.RealizedCovariance

/-!
# Applying the Gaussian chart tail to the realized tilted law

L3445 and L3456. A small reduced potential gives a bounded change of law,
and the site tail estimate controls both the cutoff event and the
clipping plateau.
-/

public section

namespace SigmaModel.SpinContraction

open MeasureTheory Bg
open scoped ENNReal

/-- The potential estimate gives comparison by the fixed factor exp(2). -/
theorem chart_law_comparison {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℝ) (m : I → ℝ) (W : (I → ℝ) → ℝ)
    (hP : P.PosDef) (hW : Measurable W) (hsmall : ∀ z, |W z| ≤ 1 / 2) :
    IsProbabilityMeasure (spinChartLaw P m W) ∧
      spinChartLaw P m W ≤ ENNReal.ofReal (Real.exp 2) • gaussianCoords m P := by
  have hosc (z : I → ℝ) : |W z - W 0| ≤ 1 :=
    (abs_sub _ _).trans ((add_le_add (hsmall z) (hsmall 0)).trans_eq (by norm_num))
  obtain ⟨hprob, hdom, _⟩ := SpinChartComparison.proof P m W 1 hP zero_le_one hW hosc
  exact ⟨hprob, by simpa only [mul_one] using hdom⟩

/-- The good event of the chart tail is the one used by the source derivative formula. -/
theorem realized_chart_tail (n : ℕ) (hn : 3 ≤ n) (K : ℝ) (hK : 0 < K) :
    ∃ C c b₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 < b₀ ∧
      ∀ b σ : ℝ, b₀ ≤ b → 1 + Real.log b / 2 ≤ σ → σ ≤ 2 * (1 + Real.log b) →
      ∀ (o : Lattice), let S := spinWindow o (spinRadius 1 b)
      ∀ {X : Type} [Fintype X] [DecidableEq X] (ι : S → X) (e : Sph n)
        (P : Matrix (X × Fin n) (X × Fin n) ℝ) (m : X × Fin n → ℝ)
        (W : (X × Fin n → ℝ) → ℝ),
        (Fintype.card X : ℝ) ≤ K * σ ^ 20 → P.PosDef →
        (∀ x j, P (x,j) (x,j) ≤ K ∧ |m (x,j)| ≤ K * σ ^ 12) →
        (∀ d ∈ spinBonds S,
          ‖(WithLp.toLp 2 fun j : Fin n => m (ι d.2,j) - m (ι d.1,j) : Amb n)‖ ≤
            Real.log b ^ 2 / 3) →
        Measurable W → (∀ z, |W z| ≤ 1 / 2) →
        let μ := spinChartLaw P m W
        let q := fun z y => spinChartReadAmbient e (spinNoise b) σ z (ι y)
        let bad := {z : X × Fin n → ℝ |
          (∃ x : X, ‖(WithLp.toLp 2 fun j : Fin n => z (x,j) : Amb n)‖ > σ ^ 18) ∨
            ¬ spinGood b 1 (q z)}
        IsProbabilityMeasure μ ∧ μ ≤ ENNReal.ofReal (Real.exp 2) • gaussianCoords m P ∧
        MeasurableSet bad ∧ μ bad ≤ ENNReal.ofReal (C * Real.exp (-c * σ ^ 4)) := by
  obtain ⟨C, c, b₀, hC, hc, hb₀, H⟩ := SpinChartTail.proof n hn 1 K le_rfl hK
  refine ⟨C, c, b₀, hC, hc, hb₀, ?_⟩
  intro b σ hb hσ hσ' o S X _ _ ι e P m W hcard hP hDiag hMean hW hsmall μ q bad
  obtain ⟨hp, hdom⟩ := chart_law_comparison P m W hP hW hsmall
  have hosc (z : X × Fin n → ℝ) : |W z - W 0| ≤ 1 :=
    (abs_sub _ _).trans ((add_le_add (hsmall z) (hsmall 0)).trans_eq (by norm_num))
  obtain ⟨hb, _, hB⟩ := H b σ hb hσ hσ' o ι e P m W hcard hP hDiag hMean hW hosc
  exact ⟨hp, hdom, hb, hB⟩

end SigmaModel.SpinContraction
