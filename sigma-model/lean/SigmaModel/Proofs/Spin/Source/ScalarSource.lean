module

public import SigmaModel.Proofs.Spin.Source.SourceActionEstimate
public import SigmaModel.Proofs.Spin.Source.PointJointBounds
public import SigmaModel.Proofs.Spin.Source.FreeComparison
public import SigmaModel.Proofs.Spin.Source.DeterministicReadout

/-!
# Scalar source estimate in the three coordinate arrays
L3472–L3500. The fine free chart, auxiliary fixed output, and full output
window obey the connected-insertion and harmonic Taylor estimates.
-/

public section

namespace SigmaModel.SpinSource

open Bg MeasureTheory SpinContraction

/-- The action expansion and bounded score at one fixed-pole displacement. -/
structure SourceActionData {I J : Type} [Fintype I] [Fintype J]
    (dist : I ⊕ J → I ⊕ J → ℝ) (h : I → ℝ) (w v : J → ℝ) (g σ K η : ℝ) (d : ℕ) where
  two : (Fin 2 → I ⊕ J) → ℝ
  four : (Fin 4 → I ⊕ J) → ℝ
  twoBound : ∀ i, spinWickIncident dist η i two ≤ K
  fourBound : ∀ i, spinWickIncident dist η i four ≤ K
  W : (I → ℝ) → ℝ
  s : (I → ℝ) → ℝ
  Wcont : Continuous W
  scont : Continuous s
  smallW : ∀ z, |W z| ≤ g
  smallS : ∀ z, |s z| ≤ g
  global : ∀ z, |W z| + |s z| ≤ K * σ ^ d
  localBound : ∀ z, ‖z‖ ≤ σ ^ 16 →
    |W z - g ^ 2 * (spinWickEval two (Sum.elim z w) + spinWickEval four (Sum.elim z w))| +
    |s z - g ^ 2 * (fderiv ℝ (spinWickEval two) (Sum.elim z w) (Sum.elim h v) +
      fderiv ℝ (spinWickEval four) (Sum.elim z w) (Sum.elim h v))| ≤ K * g ^ 4 * σ ^ d

/-- The row comparison at a single output and its derivative. -/
structure SourceRowComparison {X Y : Type} [Fintype X] [Fintype Y] {n l : ℕ}
    (e : Sph n) (p : X → ℝ) (q : Y → ℝ) (C : X → X → ℝ)
    (u h : X × Fin n → ℝ) (w v : Y × Fin n → ℝ) (g M K κ : ℝ) : Prop where
  meanBound : ‖projectedRowCLM e p u‖ ≤ K * M
  dirBound : ‖projectedRowCLM e p h‖ ≤ K * M
  outBound : ‖projectedRowCLM e q w‖ ≤ K * M
  outDirBound : ‖projectedRowCLM e q v‖ ≤ K * M
  meanMatch : ‖projectedRowCLM e p u - projectedRowCLM e q w‖ ≤ g ^ 4
  dirMatch : ‖projectedRowCLM e p h - projectedRowCLM e q v‖ ≤ g ^ 4
  variance : |κ - (∑ x, ∑ y, p x * C x y * p y) * spinEigenvalue n l / 2| ≤ g ^ 2
  factor : |κ| ≤ K

/-- Uniform scalar source and fixed-pole derivative estimates. -/
theorem scalar_source_estimate (n l : ℕ) (hn : 3 ≤ n) (hl : 1 ≤ l)
    (K η : ℝ) (hK : 1 ≤ K) (hη : 0 < η) (d : ℕ) :
    ∃ C' b₀ : ℝ, 0 < C' ∧ 1 < b₀ ∧
      ∀ b σ : ℝ, b₀ ≤ b → 1 + Real.log b / 2 ≤ σ → 1 < σ →
        σ ≤ 2 * (1 + Real.log b) → (n : ℝ) ≤ σ ^ 2 →
        |spinNoise b| * (2 * σ ^ 20) ≤ 1 / 2 →
        ∀ {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
          [Fintype Z] [DecidableEq Z] (e : Sph n) (p : X → ℝ) (q : Y → ℝ)
          (L : Tensor n l →L[ℝ] ℝ), (∑ x, p x) = 1 → (∑ y, q y) = 1 →
          (∑ x, |p x|) ≤ K → (∑ y, |q y|) ≤ K → ‖L‖ ≤ 1 →
          ∀ (J : ScalarChartJet e σ p L) (J' : ScalarChartJet e σ q L)
            (dist : (X × Fin n) ⊕ Z → (X × Fin n) ⊕ Z → ℝ) (o : X × Fin n)
            (dist' : Y × Fin n → Y × Fin n → ℝ) (o' : Y × Fin n),
            (∀ m, spinWickAnchor (fun i j => dist (Sum.inl i) (Sum.inl j)) η o (J.scalar m) ≤ K) →
            (∀ m, spinWickAnchor dist' η o' (J'.scalar m) ≤ K) →
          ∀ (C : X → X → ℝ) (u h : X × Fin n → ℝ) (w v : Z → ℝ)
            (w' v' : Y × Fin n → ℝ) (M κ : ℝ), 1 ≤ M →
            SourceJointBounds dist o (spinCovCoords n C) u h w v K M σ η →
            ReadoutChartBounds 0 w' v' dist' o' σ K M →
            SourceRowComparison (l := l) e p q C u h w' v' (spinNoise b) M K κ →
          ∀ (A : SourceActionData dist h w v (spinNoise b) σ K η d) (r : Fin 5),
            r = 1 ∨ r = 2 →
            (r = 2 → ∀ x, L x = inner ℝ x (harmonic l (e : Amb n))) →
            let g := spinNoise b
            let F := fun z => L (spinLinear (n := n) l p
              (fun x => spinChartReadAmbient e g σ z x))
            let F' := fun z => L (spinLinear (n := n) l q
              (fun x => spinChartReadAmbient e g σ z x))
            let H := L (harmonic l (e : Amb n))
            let f := fun z => F z - H
            let df := fun z => fderiv ℝ F z h
            let ν := (gaussianCoords u (spinCovCoords n C)).tilted (fun z => -A.W z)
            let a := 1 - κ * g ^ 2
            |(∫ z, f z ∂ν) - (a * F' w' - H)| ≤ C' * g ^ (r.val + 2) * M ^ 6 ∧
            |((∫ z, df z ∂ν) - ((∫ z, A.s z * f z ∂ν) -
              (∫ z, A.s z ∂ν) * (∫ z, f z ∂ν))) - a * fderiv ℝ F' w' v'| ≤
                C' * g ^ (r.val + 2) * M ^ 6 := by
  obtain ⟨Ct, bt, hCt, hbt, Ht⟩ := uniform_chart_budget n l hn hl η K hη hK
  obtain ⟨Ca₁, ba₁, hCa₁, hba₁, Ha₁⟩ := source_action_estimate 1 d (by decide) (by decide) K η hK hη
  obtain ⟨Ca₂, ba₂, hCa₂, hba₂, Ha₂⟩ := source_action_estimate 2 d (by decide) (by decide) K η hK hη
  obtain ⟨D, hD, HD⟩ := harmonic_leading_bounds n l (by omega) hl
  let K' := K + D
  let Ct' := 1 + Ct + K' + 4 * K' ^ 2 + 1
  let C' := 3 * Ct' + Ct' ^ 2 + Ca₁ + Ca₂
  have hK' : 1 ≤ K' := by dsimp only [K']; linarith
  have hCt' : 1 ≤ Ct' := by
    dsimp only [Ct']
    nlinarith only [hCt, hK', sq_nonneg K']
  have hC' : 1 ≤ C' := by
    dsimp only [C']
    nlinarith only [hCt', sq_nonneg Ct', hCa₁, hCa₂]
  let b₀ := max bt (max ba₁ ba₂)
  refine ⟨485 * C', b₀, by positivity, hbt.trans_le (le_max_left _ _), ?_⟩
  intro b σ hb hσ hσ₁ hσ' hnσ hclip X Y Z _ _ _ _ _ _ e p q L hp hq hpabs hqabs hL J J'
    dist o dist' o' hJ hJ' C u h w v w' v' M κ hM B B' R A r hr hlong g F F' H f df ν a
  have hbpos : 0 < b := by linarith [hbt.trans_le ((le_max_left _ _).trans hb)]
  have hg : 0 < g := by unfold g spinNoise; positivity
  have hg' : g ≤ 1 := by
    unfold g spinNoise
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by
      linarith [hbt.trans_le ((le_max_left _ _).trans hb)]))
  let μ := gaussianCoords u (spinCovCoords n C)
  let μ' := gaussianCoords w' (0 : Matrix (Y × Fin n) (Y × Fin n) ℝ)
  let : IsProbabilityMeasure μ := by unfold μ gaussianCoords; infer_instance
  obtain ⟨_, Hfine⟩ := Ht b σ ((le_max_left _ _).trans hb) hσ hσ₁ hσ' hnσ hclip
    e p L hp hpabs hL J _ o hJ _ u h M hM B.toReadout r hr hlong
  obtain ⟨_, Hout⟩ := Ht b σ ((le_max_left _ _).trans hb) hσ hσ₁ hσ' hnσ hclip
    e q L hq hqabs hL J' dist' o' hJ' 0 w' v' M hM B' r hr hlong
  have hCtC : Ct ≤ Ct' := by dsimp only [Ct']; nlinarith only [hK', sq_nonneg K']
  have hKt : K ≤ Ct' := by dsimp only [Ct', K']; nlinarith only [hCt, hD, sq_nonneg (K + D)]
  have hKK' : K ≤ K' := by dsimp only [K']; linarith
  have hD' : D ≤ K' := by dsimp only [K']; linarith
  have hR := free_leading_comparison J J' (by omega) hl (by linarith) hp hq hL K' M g κ
    hK' hM hg.le hg' ((HD e).1.trans hD') ((HD e).2.trans hD') u h w' v'
    (R.meanBound.trans (by gcongr)) (R.dirBound.trans (by gcongr))
    (R.outBound.trans (by gcongr)) (R.outDirBound.trans (by gcongr))
    R.meanMatch R.dirMatch C B.covariance R.variance
  have hpower : g ^ 4 ≤ g ^ (r.val + 2) := pow_le_pow_of_le_one hg.le hg' (by
    rcases hr with rfl | rfl <;> decide)
  have hcomp : (K' + 4 * K' ^ 2 + 1) * g ^ 4 * M ^ 4 ≤ Ct' * g ^ (r.val + 2) * M ^ 4 := by
    gcongr
    dsimp only [Ct']
    linarith
  have Hout' := Hout.mono hCtC hg.le (by linarith)
  rw [gaussianCoords_zero_covariance] at Hout'
  have Hfine' := Hfine.mono hCtC hg.le (by linarith)
  have hbase := scalar_base_errors μ w' _ _ _ _ _ _ _ _ _ _ _ _
    g M Ct' κ H r.val hM (by linarith) hg.le (R.factor.trans hKt)
    Hfine' Hout' (hR.1.trans hcomp) (hR.2.trans hcomp)
  have hCC : Ct' ≤ C' := by
    dsimp only [C']
    nlinarith only [hCt', sq_nonneg Ct', hCa₁, hCa₂]
  have hCC' : 3 * Ct' + Ct' ^ 2 ≤ C' := by dsimp only [C']; linarith
  have hCa (m : Fin 5) (hm : m = 1 ∨ m = 2) :
      |scalarCov μ A.W (spinWickEval (J.scalar m))| ≤ C' * g ^ 2 * M ^ 6 ∧
      |scalarCov μ A.W (fun z => fderiv ℝ (spinWickEval (J.scalar m)) z h)| ≤ C' * g ^ 2 * M ^ 6 ∧
      |scalarCov μ A.s (spinWickEval (J.scalar m))| ≤ C' * g ^ 2 * M ^ 6 := by
    have hle (T : ℝ) (hT : T ≤ C') : T * g ^ 2 * M ^ 6 ≤ C' * g ^ 2 * M ^ 6 := by gcongr
    rcases hm with rfl | rfl
    · have HH := Ha₁ b σ ((le_max_left _ _).trans ((le_max_right _ _).trans hb)) hσ hσ'
        dist o (spinCovCoords n C) u h w v M hM B _ A.two A.four (hJ 1)
        A.twoBound A.fourBound A.W A.s A.Wcont A.scont A.global A.localBound
      have hle' := hle Ca₁ (by dsimp only [C']; nlinarith only [hCt', sq_nonneg Ct', hCa₂])
      exact ⟨HH.1.trans hle', HH.2.1.trans hle', HH.2.2.trans hle'⟩
    · have HH := Ha₂ b σ ((le_max_right _ _).trans ((le_max_right _ _).trans hb)) hσ hσ'
        dist o (spinCovCoords n C) u h w v M hM B _ A.two A.four (hJ 2)
        A.twoBound A.fourBound A.W A.s A.Wcont A.scont A.global A.localBound
      have hle' := hle Ca₂ (by dsimp only [C']; nlinarith only [hCt', sq_nonneg Ct', hCa₁])
      exact ⟨HH.1.trans hle', HH.2.1.trans hle', HH.2.2.trans hle'⟩
  have hscaled (s U : (X × Fin n → ℝ) → ℝ) (hU : |scalarCov μ s U| ≤ C' * g ^ 2 * M ^ 6) :
      |scalarCov μ s (fun z => g ^ r.val * U z)| ≤ C' * g ^ (r.val + 2) * M ^ 6 := by
    rw [scalarCov_scale_right, abs_mul, abs_of_nonneg (pow_nonneg hg.le _)]
    refine (mul_le_mul_of_nonneg_left hU (pow_nonneg hg.le _)).trans_eq ?_
    rw [pow_add]
    ring
  have hbase' : |(∫ z, f z ∂μ) - (a * F' w' - H)| ≤ C' * g ^ (r.val + 2) * M ^ 6 := by
    have H' := hbase.1
    change |(∫ z, f z ∂μ) - (a * (F' w' - H + H) - H)| ≤ _ at H'
    rw [sub_add_cancel] at H'
    exact H'.trans (by gcongr)
  have hder' : |(∫ z, df z ∂μ) - a * fderiv ℝ F' w' v'| ≤ C' * g ^ (r.val + 2) * M ^ 6 :=
    hbase.2.trans (by gcongr)
  have HC := hCa r hr
  have Htilt := scalar_source_of_readout μ A.W A.s f df _ _ _ _ g M C' r.val hg.le hg' hM hC'
    A.Wcont.measurable A.scont.measurable A.smallW A.smallS
    (Hfine'.mono hCC hg.le (by linarith)) (a * F' w' - H) (a * fderiv ℝ F' w' v')
    hbase' hder' (hscaled _ _ HC.1) (hscaled _ _ HC.2.1) (hscaled _ _ HC.2.2)
  exact ⟨Htilt.1.trans (by gcongr; linarith), Htilt.2⟩

end SigmaModel.SpinSource
