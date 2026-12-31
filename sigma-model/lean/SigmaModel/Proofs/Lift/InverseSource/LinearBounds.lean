module

public import SigmaModel.Proofs.Lift.InverseSource.ChartParameter
public import SigmaModel.Proofs.Lift.InverseSource.MatrixJets
public import SigmaModel.Proofs.Lift.InverseSource.CovarianceMatrix
public import SigmaModel.Proofs.Lift.InverseSource.MeanWeights
public import SigmaModel.Proofs.Lift.Flat.Linear
public import SigmaModel.Proofs.Lift.Chart.Precision

/-!
# Linear common-frame bounds for the inverse

L3883–L3890, L4036–L4039. The constant covariance uses the precision at
zero output; the comparison to it follows from the flat linear estimate.
-/

public section

open scoped Matrix Matrix.Norms.Elementwise

namespace SigmaModel.LiftInverseSource

open Bg LiftFlatScore

noncomputable section

/-- The flat drift has the site-count-free row bound of its kinetic kernel
and tangent projection. -/
theorem flatDrift_jet {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (D : LiftChart X Y n) (e : Sph n) (K : Matrix X X ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hK : ∀ x, ∑ y, |K x y| ≤ B) (r : ℕ)
    (w : LiftChart.Coord Y n → ℝ) :
    JetAt r (D.flatDrift e K) w ((n : ℝ) * B * max 1 ‖w‖) := by
  let T := D.tangent (fun _ => e)
  let M := Matrix.of (spinCovCoords n K)
  let C := copyMatrix (n := n) D.parent
  let A := T * M * C
  have hT (i : LiftChart.Coord X n) : ∑ j, |T i j| * (fun _ => (1 : ℝ)) j ≤ n * 1 := by
    exact tangent_weight D e (fun _ => 1) (fun _ => zero_le_one) i
  have hM (i : LiftChart.Coord X n) : ∑ j, |M i j| * (fun _ => (1 : ℝ)) j ≤ B * 1 := by
    change (∑ j, |spinCovCoords n K i j| * (fun _ : X => (1 : ℝ)) j.1) ≤ B * 1
    calc
      _ = ∑ y, |K i.1 y| * (1 : ℝ) := spinCovCoords_weight K (fun _ => 1) i
      _ ≤ _ := by simpa using hK i.1
  have hC (i : LiftChart.Coord X n) : ∑ j, |C i j| * (fun _ => (1 : ℝ)) j ≤ 1 * 1 := by
    change (∑ j, |copyMatrix D.parent i j| * (fun _ => (1 : ℝ)) j) ≤ 1 * 1
    rw [copyMatrix_weight]
    norm_num
  have h₁ := anchor_row_mul T M (fun _ => 1) (fun _ => 1) (fun _ => 1) n B
    (fun _ => zero_le_one) hB hT hM
  have h₂ := anchor_row_mul (T * M) C (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (n * B) 1 (fun _ => zero_le_one) zero_le_one h₁ hC
  let L := matrixVector A
  have hL : ‖L‖ ≤ n * B := matrixVector_row_norm A (by positivity)
    (fun i => by simpa [A] using h₂ i)
  refine ((JetAt.linear (r := r) L w).mono
    (mul_le_mul_of_nonneg_right hL (by positivity))).congr ?_
  exact Filter.Eventually.of_forall fun y => by
    change D.flatDrift e K y = matrixVector A y
    refine Eq.trans ?_ (matrixVector_apply A y).symm
    simp only [A, T, M, C, LiftChart.flatDrift, ← Matrix.mulVec_mulVec, copyMatrix_mulVec]

/-- The operator spectral bound implies an entrywise matrix bound. -/
theorem spectral_entry_norm {I : Type} [Fintype I] [DecidableEq I]
    {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (H : Matrix I I ℝ)
    (hH : MatrixInSpectralInterval c C H) : ‖H‖ ≤ C := by
  have h := (LiftGaussianCompareAnalysis.matrixOperator_spectrum hc hcC hH).1
  have hh := (matrixEntries (I := I)).le_opNorm (LiftGaussianCompareAnalysis.matrixOperator H)
  rw [matrixEntries_operator] at hh
  exact hh.trans ((mul_le_of_le_one_left (norm_nonneg _) matrixEntries_norm_le).trans h)

variable {n L : ℕ} [NeZero L]

/-- Moderate linear jets and their small differences on the coherent output
box. The larger box containing the smooth parameter clip lies in the chart. -/
theorem common_linear_bounds (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ)
    (A : ℕ → ℝ) (F : FormClass) (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C) :
    ∃ B b₀ : ℝ, ∃ d : ℕ, 1 ≤ B ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.grid = ordinaryGrid φ L →
      D.grid.IsRegular A → IsForm F D.form → D.grid.IsCovariance D.form D.covariance →
      (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ (e : Sph n),
        let s := Real.log D.strength
        let H₀ := D.chart.precision (fun _ => e)
        let H := commonPrecision D.chart e
        let l := commonLinear D.chart e
        let l₀ := D.chart.flatDrift e D.fullKinetic
        |spinNoise D.strength| * (n : ℝ) * (s ^ 45 + 2) < 1 ∧
        ∀ w : D.OutputCoord → ℝ, ‖w‖ ≤ s ^ 45 →
          JetAt 2 H w (B * s ^ d) ∧
          JetAt 2 (fun _ => H₀) w (B * s ^ d) ∧
          JetAt 2 (fun w => H w - H₀) w (B * D.strength⁻¹ * s ^ d) ∧
          JetAt 2 l w (B * s ^ d) ∧ JetAt 2 l₀ w (B * s ^ d) ∧
          JetAt 2 (fun w => l w - l₀ w) w (B * D.strength⁻¹ * s ^ d) := by
  obtain ⟨K₀, b₁, d₀, hK₀, hb₁, hflat⟩ := LiftFlatLinear.proof n hn φ A F L hL
  obtain ⟨_, _, _, _, b₂, _, _, _, _, hb₂, hchart⟩ := LiftChart.proof n hn φ A F L hL
  let b₀ := max b₁ (max b₂ (Real.exp (n + 2)))
  let K := max 1 F.upper
  let B := 1 + C + 2 * K₀ + (n : ℝ) * K
  let d := max d₀ 45
  have hC := hc.trans_le hcC
  have hK : 1 ≤ K := le_max_left _ _
  have hnK : 0 ≤ (n : ℝ) * K := by positivity
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith
  refine ⟨B, b₀, d, hB, hb₁.trans_le (le_max_left _ _), ?_⟩
  intro D hD hgrid hreg hform hfree hspec e s H₀ H l l₀
  have hb : 0 < D.strength := (Real.exp_pos _).trans_le ((le_max_right _ _).trans
    ((le_max_right _ _).trans hD))
  have hsN : (n : ℝ) + 2 ≤ s := (Real.le_log_iff_exp_le hb).mpr
    ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
  have hs : 1 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb₁' : b₁ ≤ D.strength := (le_max_left _ _).trans hD
  have hb₂' : b₂ ≤ D.strength := (le_max_left _ _).trans ((le_max_right _ _).trans hD)
  have hclip := (hchart D hb₂' hgrid hreg hform hfree).2.1
  have hg : 0 ≤ spinNoise D.strength := by unfold spinNoise; positivity
  have hsmall : |spinNoise D.strength| * (n : ℝ) * (s ^ 45 + 2) < 1 := by
    rw [abs_of_nonneg hg]
    have hpow : s ^ 45 + 2 ≤ 3 * s ^ 45 := by linarith [one_le_pow₀ (n := 45) hs]
    have hprod : (n : ℝ) * (s ^ 45 + 2) ≤ 3 * s ^ 60 := by
      calc
        _ ≤ s * (3 * s ^ 45) := by gcongr; linarith
        _ = 3 * s ^ 46 := by ring
        _ ≤ _ := by gcongr; norm_num
    have h := mul_le_mul_of_nonneg_left hprod hg
    nlinarith
  refine ⟨hsmall, ?_⟩
  intro w hw
  have hdom : w ∈ outputDomain D.chart e :=
    outputDomain_of_norm D.chart e (hw.trans (by linarith)) hsmall
  have hs45 : 1 ≤ s ^ 45 := one_le_pow₀ hs
  have hzero : (0 : D.OutputCoord → ℝ) ∈ {w | ‖w‖ ≤ s ^ 45} := by simp; positivity
  obtain ⟨hprec, hlin⟩ := hflat D hb₁' hgrid hreg hform hfree e
  let ε := K₀ * D.strength⁻¹ * s ^ d₀
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hH : JetAt 2 (fun y => H y - D.chart.flatPrecision e D.fullKinetic) w ε := by
    exact ⟨((commonPrecision_smooth_at D.chart e hdom).of_le (by simp)).sub
      contDiffAt_const, fun j hj => hprec.2 j (hj.trans (by decide)) w hw⟩
  have hH₀ : ‖H₀ - D.chart.flatPrecision e D.fullKinetic‖ ≤ ε := by
    have h := hprec.2 0 (by decide) 0 hzero
    change ‖iteratedFDeriv ℝ 0 (fun y => H y - D.chart.flatPrecision e D.fullKinetic) 0‖ ≤ ε at h
    simpa only [norm_iteratedFDeriv_zero, H, commonPrecision_zero, H₀] using h
  have hHdiff : JetAt 2 (fun y => H y - H₀) w (2 * ε) := by
    refine ((hH.sub (JetAt.const 2 (H₀ - D.chart.flatPrecision e D.fullKinetic) w)).mono
      (by linarith)).congr ?_
    exact Filter.Eventually.of_forall fun y => by abel
  have hHval : ‖H₀‖ ≤ C := spectral_entry_norm hc hcC _ (hspec _)
  have hHjet : JetAt 2 H w (2 * ε + C) := by
    refine ((hHdiff.add ((JetAt.const 2 H₀ w).mono hHval))).congr ?_
    exact Filter.Eventually.of_forall fun y => by simp
  have hKkin : ∀ x, ∑ y, |D.fullKinetic x y| ≤ K := by
    intro x
    have h := kernelLe_mono (Tools.dist_nonneg ((liftAux L D.strength).per 0))
      F.rate_pos.le (le_max_right 1 F.upper) (le_max_right 1 F.upper)
      (fullKinetic_weighted D hform)
    simpa only [tsum_fintype, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] using (h.1 x).2
  have hl₀ : JetAt 2 l₀ w (n * K * s ^ 45) :=
    (flatDrift_jet D.chart e D.fullKinetic (zero_le_one.trans (le_max_left _ _)) hKkin 2 w).mono
      (mul_le_mul_of_nonneg_left (max_le hs45 hw) (by positivity))
  have hlinDiff : JetAt 2 (fun y => l y - l₀ y) w ε :=
    ⟨((commonLinear_smooth_at D.chart e hdom).of_le (by simp)).sub hl₀.smooth,
      fun j hj => hlin.2 j (hj.trans (by decide)) w hw⟩
  have hlj : JetAt 2 l w (ε + n * K * s ^ 45) := by
    refine (hlinDiff.add hl₀).congr (Filter.Eventually.of_forall fun y => by simp)
  have hpow : s ^ d₀ ≤ s ^ d := pow_le_pow_right₀ hs (le_max_left _ _)
  have hpow' : s ^ 45 ≤ s ^ d := pow_le_pow_right₀ hs (le_max_right _ _)
  have hinv : D.strength⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans (hb₁.le.trans hb₁'))
  have hε' : ε ≤ K₀ * s ^ d := by dsimp [ε]; calc
    _ ≤ K₀ * 1 * s ^ d₀ := by gcongr
    _ ≤ _ := by rw [mul_one]; gcongr
  have hC' : C ≤ C * s ^ d := le_mul_of_one_le_right hC.le (one_le_pow₀ hs)
  have hdiff' : 2 * ε ≤ B * D.strength⁻¹ * s ^ d := by
    dsimp [ε, B]
    calc
      _ = (2 * K₀) * D.strength⁻¹ * s ^ d₀ := by ring
      _ ≤ _ := by gcongr; linarith
  refine ⟨hHjet.mono ?_, (JetAt.const 2 H₀ w).mono ?_, hHdiff.mono hdiff',
    hlj.mono ?_, hl₀.mono ?_, hlinDiff.mono ?_⟩
  · dsimp [B]; nlinarith
  · exact hHval.trans (by dsimp [B]; nlinarith)
  · dsimp [B]; nlinarith [mul_le_mul_of_nonneg_left hpow' (show 0 ≤ n * K by positivity)]
  · dsimp [B]; nlinarith [mul_le_mul_of_nonneg_left hpow' (show 0 ≤ n * K by positivity)]
  · linarith

end

end SigmaModel.LiftInverseSource
