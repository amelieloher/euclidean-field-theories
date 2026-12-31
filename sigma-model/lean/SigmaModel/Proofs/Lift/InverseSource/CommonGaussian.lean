module

public import SigmaModel.Proofs.Lift.InverseSource.GaussianData
public import SigmaModel.Proofs.Lift.InverseSource.PolynomialData
public import SigmaModel.Proofs.Loc.Score.Scales

/-!
# Common Gaussian parameter budgets

L3958–L3979 and L4036–L4039. The fixed-power parameter jets and the
coordinate sup bound on the mean retain the uniformity of the chart.
-/

public section

open Filter
open scoped Matrix Matrix.Norms.Elementwise

namespace SigmaModel.LiftInverseSource

open Bg LiftFlatScore Tools

noncomputable section

variable {n L : ℕ} [NeZero L]

@[expose] def commonCovariance (D : LiftStepData n L) (e : Sph n) (C : ℝ)
    (w : D.OutputCoord → ℝ) : Matrix D.InputCoord D.InputCoord ℝ :=
  liftGaussianCov (Real.log D.strength) C (commonPrecision D.chart e w)

@[expose] def commonMean (D : LiftStepData n L) (e : Sph n) (C : ℝ)
    (w : D.OutputCoord → ℝ) : D.InputCoord → ℝ :=
  liftGaussianMean (commonCovariance D e C w) (commonLinear D.chart e w)

@[expose] def flatMean (D : LiftStepData n L) (e : Sph n) (C : ℝ)
    (w : D.OutputCoord → ℝ) : D.InputCoord → ℝ :=
  liftGaussianMean (flatCovariance D e C) (D.chart.flatDrift e D.fullKinetic w)

private theorem mean_sup {I : Type*} [Fintype I]
    (P : Matrix I I ℝ) (v : I → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i, ∑ j, |P i j| ≤ B) :
    ‖liftGaussianMean P v‖ ≤ B * ‖v‖ := by
  unfold liftGaussianMean
  rw [norm_neg]
  calc
    ‖P *ᵥ v‖ = ‖matrixVector P v‖ := congrArg norm (matrixVector_apply P v).symm
    _ ≤ ‖matrixVector P‖ * ‖v‖ := (matrixVector P).le_opNorm v
    _ ≤ _ := mul_le_mul_of_nonneg_right (matrixVector_row_norm P hB hrow) (norm_nonneg _)

/-- The common covariance and mean differ from the frozen polynomial data by
one inverse strength; the unweighted mean is on the coherent output scale. -/
theorem common_gaussian_bounds (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (A : ℕ → ℝ)
    (F : FormClass) (L : ℕ) [NeZero L] (hL : 2 ≤ L) (c C : ℝ)
    (hc : 0 < c) (hcC : c ≤ C) :
    ∃ K b₀ : ℝ, ∃ d : ℕ, 1 ≤ K ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.grid = ordinaryGrid φ L →
      D.grid.IsRegular A → IsForm F D.form → D.grid.IsCovariance D.form D.covariance →
      (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ (e : Sph n),
        let s := Real.log D.strength
        let P := commonCovariance D e C
        let P₀ := flatCovariance D e C
        let m := commonMean D e C
        let m₀ := flatMean D e C
        let R := fun w => gaussianSampleFactor c⁻¹ (P w)
        (Fintype.card D.InputCoord : ℝ) ≤ K * s ^ 80 ∧
        |spinNoise D.strength| * (n : ℝ) * (s ^ 45 + 2) < 1 ∧
        ∀ w : D.OutputCoord → ℝ, ‖w‖ ≤ s ^ 45 →
          MatrixInSpectralInterval C⁻¹ c⁻¹ (P w) ∧ MatrixInSpectralInterval C⁻¹ c⁻¹ P₀ ∧
          ‖m w‖ ≤ K * s ^ 45 ∧
          JetAt 2 P w (K * s ^ d) ∧ JetAt 2 (fun _ => P₀) w (K * s ^ d) ∧
          JetAt 2 (fun y => P y - P₀) w (D.strength⁻¹ * K * s ^ d) ∧
          JetAt 2 m w (K * s ^ d) ∧ JetAt 2 m₀ w (K * s ^ d) ∧
          JetAt 2 (fun y => m y - m₀ y) w (D.strength⁻¹ * K * s ^ d) ∧
          JetAt 2 R w (K * s ^ d) := by
  obtain ⟨B, b₁, d₁, hB, hb₁, hlin⟩ := common_linear_bounds n hn φ A F L hL c C hc hcC
  obtain ⟨_, _, a, Kc, b₂, _, _, ha, hKc, hb₂, hchart⟩ := LiftChart.proof n hn φ A F L hL
  obtain ⟨Kg, hKg, hdata⟩ := gaussian_data_jets c C hc hcC
  obtain ⟨aC, KC, _, haC, hKC, _, hCov⟩ :=
    LiftGaussianCovBounds.proof c C a Kc (16 * n + 1) hc hcC ha hKc (by positivity)
  let Kkin := max 1 F.upper
  let E := (160 + d₁) * 8
  let M := Kg * (Kc ^ 2 * B) ^ 8
  let K := 1 + M + Kc + KC * n * Kkin
  have hM : 0 < M := by dsimp [M]; positivity
  have hKkin : 1 ≤ Kkin := le_max_left _ _
  have hKCkin : 0 ≤ KC * n * Kkin := by positivity
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith
  obtain ⟨b₃, hb₃⟩ := eventually_atTop.mp
    (LocScore.logPower_eventually_le (E : ℝ) (a := 1) (ε := M⁻¹) zero_lt_one (inv_pos.mpr hM))
  let b₀ := max b₁ (max b₂ b₃)
  refine ⟨K, b₀, E, hK, hb₁.trans_le (le_max_left _ _), ?_⟩
  intro D hD hgrid hreg hform hfree hspec e s P P₀ m m₀ R
  let X := liftAux L D.strength
  have hD₁ : b₁ ≤ D.strength := (le_max_left _ _).trans hD
  have hD₂ : b₂ ≤ D.strength := (le_max_left _ _).trans ((le_max_right _ _).trans hD)
  have hb : 0 < D.strength := (Real.exp_pos 1).trans (hb₁.trans_le hD₁)
  have hs : 1 ≤ s := (Real.le_log_iff_exp_le hb).mpr (hb₁.le.trans hD₁)
  have hb₀ : 0 ≤ D.strength⁻¹ := inv_nonneg.mpr hb.le
  have hb₁' : D.strength⁻¹ ≤ 1 := inv_le_one_of_one_le₀
    ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans (hb₁.le.trans hD₁))
  obtain ⟨hcard, _, hchart'⟩ := hchart D hD₂ hgrid hreg hform hfree
  obtain ⟨hsmall, hlin'⟩ := hlin D hD₁ hgrid hreg hform hfree hspec e
  have hcard' : (Fintype.card D.InputCoord : ℝ) ≤ Kc * s ^ 80 := hcard
  have hKcK : Kc ≤ K := by dsimp [K]; nlinarith [hM, show 0 ≤ KC * n * Kkin by positivity]
  refine ⟨hcard'.trans (mul_le_mul_of_nonneg_right hKcK (by positivity)), hsmall, ?_⟩
  intro w hw
  have hdom : w ∈ outputDomain D.chart e :=
    outputDomain_of_norm D.chart e (hw.trans (by linarith)) hsmall
  have hH := commonPrecision_spectrum D.chart e hspec hdom
  have hH₀ := hspec (fun _ => e)
  have hPs := covariance_spectrum hc hcC _ hH s
  have hP₀s := covariance_spectrum hc hcC _ hH₀ s
  let H := commonPrecision D.chart e
  let H₀ := D.chart.precision (fun _ => e)
  let l := commonLinear D.chart e
  let l₀ := D.chart.flatDrift e D.fullKinetic
  obtain ⟨hHj, hH₀j, hHd, hl, hl₀, hld⟩ := hlin' w hw
  have hN : Nonempty D.InputCoord := ⟨(0, ⟨0, by omega⟩)⟩
  let _ := hN
  have hj := hdata s (B * s ^ d₁) D.strength⁻¹ H H₀ l l₀ w
    (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hs)) hb₀ hb₁' hH hH₀ hHj hH₀j
    (hHd.mono (by ring_nf; exact le_rfl)) hl hl₀ (hld.mono (by ring_nf; exact le_rfl))
  let W := (Fintype.card D.InputCoord : ℝ) ^ 2 * (B * s ^ d₁)
  have hW : Kg * W ^ 8 ≤ M * s ^ E := by
    calc
      _ ≤ Kg * ((Kc * s ^ 80) ^ 2 * (B * s ^ d₁)) ^ 8 := by dsimp [W]; gcongr
      _ = _ := by dsimp [M, E]; simp only [mul_pow, pow_mul, pow_add]; ring
  obtain ⟨hp, hp₀, hpd, hm, hm₀, hmd, hr⟩ := hj
  have hmd' : JetAt 2 (fun y => m y - m₀ y) w (D.strength⁻¹ * M * s ^ E) :=
    hmd.mono (by rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hW hb₀)
  have hsmallMean : D.strength⁻¹ * M * s ^ E ≤ 1 := by
    have hh := hb₃ D.strength ((le_max_right _ _).trans ((le_max_right _ _).trans hD))
    simp only [Real.rpow_natCast, Real.rpow_one] at hh
    have h := mul_le_mul_of_nonneg_left hh (mul_nonneg hb₀ hM.le)
    change D.strength⁻¹ * M * s ^ E ≤ 1
    calc
      _ ≤ D.strength⁻¹ * M * (M⁻¹ * D.strength) := h
      _ = 1 := by field_simp
  have hKinRow (x : X.Grp 0) : ∑ y, |D.fullKinetic x y| ≤ Kkin := by
    have h := kernelLe_mono (Tools.dist_nonneg (X.per 0)) F.rate_pos.le
      (le_max_right 1 F.upper) (le_max_right 1 F.upper) (fullKinetic_weighted D hform)
    simpa only [tsum_fintype, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] using (h.1 x).2
  have hl₀val : ‖l₀ w‖ ≤ n * Kkin * s ^ 45 := by
    have h := (flatDrift_jet D.chart e D.fullKinetic (zero_le_one.trans (le_max_left _ _))
      hKinRow 0 w).norm_le 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (max_le (one_le_pow₀ hs) hw) (by positivity))
  let dist₀ := fun i j : D.InputCoord => (X.per 0).dist i.1 j.1
  obtain ⟨_, hP₀ker, _⟩ := hCov dist₀ H₀
    (fun i j => ⟨Tools.dist_nonneg _ _ _, Tools.dist_symm _ _ _⟩)
    (fun i => le_antisymm
      ((ObsTorus.dist_le (X.per 0) (z := 0) (by simp)).trans_eq (by simp [euclNorm]))
      (Tools.dist_nonneg _ _ _))
    (fun i j k => Tools.dist_triangle _ _ _ _)
    (fun i r => (coord_ball_count (X.per 0) n i r).trans (by gcongr; linarith))
    hH₀ (hchart' _).2 s hs
  have hP₀row (i : D.InputCoord) : ∑ j, |P₀ i j| ≤ KC := by
    change (∑ j, |liftGaussianCov s C H₀ i j|) ≤ KC
    have h := kernelLe_mono (fun i j => Tools.dist_nonneg _ _ _) haC.le le_rfl le_rfl hP₀ker
    simpa only [tsum_fintype, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] using (h.1 i).2
  have hm₀val : ‖m₀ w‖ ≤ KC * (n * Kkin * s ^ 45) :=
    (mean_sup P₀ (l₀ w) hKC.le hP₀row).trans
      (mul_le_mul_of_nonneg_left hl₀val hKC.le)
  have hmval : ‖m w‖ ≤ K * s ^ 45 := by
    have hd := hmd'.norm_le 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at hd
    calc
      _ ≤ ‖m w - m₀ w‖ + ‖m₀ w‖ := by
        simpa using norm_add_le (m w - m₀ w) (m₀ w)
      _ ≤ 1 + KC * (n * Kkin * s ^ 45) := add_le_add (hd.trans hsmallMean) hm₀val
      _ ≤ _ := by dsimp [K]; nlinarith [one_le_pow₀ (n := 45) hs,
        mul_nonneg (add_nonneg hM.le hKc.le) (pow_nonneg (zero_le_one.trans hs) 45)]
  have hMK : M ≤ K := by dsimp [K]; nlinarith [show 0 ≤ KC * n * Kkin by positivity]
  have hW' := hW.trans (mul_le_mul_of_nonneg_right hMK (by positivity))
  refine ⟨hPs, hP₀s, hmval, hp.mono hW', hp₀.mono hW', hpd.mono ?_, hm.mono hW',
    hm₀.mono hW', hmd.mono ?_, hr.mono hW'⟩ <;>
    rw [mul_assoc, mul_assoc] <;> exact mul_le_mul_of_nonneg_left hW' hb₀

end

end SigmaModel.LiftInverseSource
