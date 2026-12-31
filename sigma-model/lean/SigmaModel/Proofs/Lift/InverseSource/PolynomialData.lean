module

public import SigmaModel.Proofs.Lift.InverseSource.MeanWeights
public import SigmaModel.Proofs.Lift.InverseSource.Polynomial
public import SigmaModel.Proofs.Lift.Chart.Precision

/-!
# Flat Gaussian polynomial data for LiftInverseSourceExpansion

L4038–L4042. Freeze the finite covariance at constant output, and use the
flat linear drift. The covariance still has the uniform weighted kernel bound,
so the degree and coefficient estimates precede the order of the perturbed inverse.
-/

public section

open scoped Matrix

namespace SigmaModel.LiftInverseSource

open Bg

noncomputable section

variable {n L : ℕ} [NeZero L]

/-- The polynomial covariance at a constant output, in the common frame. -/
@[expose] def flatCovariance (D : LiftStepData n L) (e : Sph n) (C : ℝ) :
    Matrix D.InputCoord D.InputCoord ℝ :=
  liftGaussianCov (Real.log D.strength) C (D.chart.precision (fun _ => e))

/-- Compatible periods for the auxiliary chart. -/
theorem auxiliary_compatible (D : LiftStepData n L) {φ : ℝ → ℝ}
    (hgrid : D.grid = ordinaryGrid φ L) :
    ((liftAux L D.strength).per 0).IsCoarse D.grid ((liftAux L D.strength).per 1) := by
  rw [hgrid]
  let t := towerSide L (liftAuxSide D.strength) 1
  exact rectChain_isCompatible φ L t t 1 (fun _ hi => towerSide_eq_mul _ _ hi)
    (fun _ hi => towerSide_eq_mul _ _ hi) 0 Nat.zero_lt_one

theorem polyWeight_one_le (D : LiftStepData n L) {a : ℝ} (ha : 0 ≤ a)
    (Y : (liftAux L D.strength).Grp 1) (i : D.InputCoord ⊕ D.OutputCoord) :
    1 ≤ D.polyWeight a Y i := by
  cases i with
  | inl i =>
    exact Real.one_le_exp (mul_nonneg ha (Tools.parentDist_nonneg _ _ _ _ _))
  | inr i =>
    exact Real.one_le_exp (mul_nonneg (mul_nonneg ha (Nat.cast_nonneg _))
      (Tools.dist_nonneg _ _ _))

theorem polyWeight_mono (D : LiftStepData n L) {a a' : ℝ} (h : a ≤ a')
    (Y : (liftAux L D.strength).Grp 1) (i : D.InputCoord ⊕ D.OutputCoord) :
    D.polyWeight a Y i ≤ D.polyWeight a' Y i := by
  cases i with
  | inl i =>
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h
      (Tools.parentDist_nonneg _ _ _ _ _))
  | inr i =>
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) (Tools.dist_nonneg _ _ _))

/-- Obtain the polynomial part of the inverse with uniform weighted coefficients,
using the same fixed covariance at constant output for both source degrees. -/
theorem flat_polynomial_data (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (A : ℕ → ℝ)
    (F : FormClass) (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (a₀ B₀ c C : ℝ) (ha₀ : 0 < a₀) (hB₀ : 0 < B₀) (hc : 0 < c) (hcC : c ≤ C) :
    ∃ a B b₀ : ℝ, 0 < a ∧ 0 < B ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.grid = ordinaryGrid φ L →
      D.grid.IsRegular A → IsForm F D.form → D.grid.IsCovariance D.form D.covariance →
      (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ (e : Sph n) (Y : (liftAux L D.strength).Grp 1)
        (f₀ f₁ : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ),
        f₀.totalDegree ≤ 2 → f₁.totalDegree ≤ 3 →
        liftPolyNorm (D.polyWeight a₀ Y) f₀ + liftPolyNorm (D.polyWeight a₀ Y) f₁ ≤ B₀ →
        ∃ P₁ P₂ : D.InputCoord → MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ,
          (∀ i, (P₁ i).totalDegree ≤ 1 ∧ (P₂ i).totalDegree ≤ 2) ∧
          (∑ i, D.polyWeight a Y (.inl i) *
            (liftPolyNorm (D.polyWeight a Y) (P₁ i) +
              liftPolyNorm (D.polyWeight a Y) (P₂ i))) ≤ B ∧
          (∀ p : D.CommonCoords, ∀ i,
            gaussianG0 (flatCovariance D e C)
              (liftGaussianMean (flatCovariance D e C) (D.chart.flatDrift e D.fullKinetic p.1))
              (fun z => D.evalCommon f₀ (p.1, z)) p.2 i = D.evalCommon (P₁ i) p) ∧
          ∀ p : D.CommonCoords, ∀ i,
            gaussianG0 (flatCovariance D e C)
              (liftGaussianMean (flatCovariance D e C) (D.chart.flatDrift e D.fullKinetic p.1))
              (fun z => D.evalCommon f₁ (p.1, z)) p.2 i = D.evalCommon (P₂ i) p := by
  obtain ⟨c', C', a', K', b₀, _, _, ha', hK', hb₀, hchart⟩ :=
    LiftChart.proof n hn φ A F L hL
  obtain ⟨aC, KC, _, haC, hKC, _, hCov⟩ :=
    LiftGaussianCovBounds.proof c C a' K' (16 * n + 1) hc hcC ha' hK' (by positivity)
  let a := min a₀ (min F.rate aC)
  have ha : 0 < a := lt_min ha₀ (lt_min F.rate_pos haC)
  let Kkin := max 1 F.upper
  let K := max 1 (max KC (KC * n * Kkin * Real.exp (a * L)))
  obtain ⟨B, hB, hpoly⟩ := polynomial_inverse (K := K) (le_max_left _ _)
  refine ⟨a, B * B₀, b₀, ha, mul_pos hB hB₀, hb₀, ?_⟩
  intro D hD hgrid hreg hform hfree hspec e Y f₀ f₁ hd₀ hd₁ hsrc
  let X := liftAux L D.strength
  let s := Real.log D.strength
  have hb : 0 < D.strength := (Real.exp_pos 1).trans (hb₀.trans_le hD)
  have hs : 1 ≤ s := (Real.le_log_iff_exp_le hb).mpr (hb₀.le.trans hD)
  have hT := auxiliary_compatible D hgrid
  obtain ⟨_, _, hprec⟩ := hchart D hD hgrid hreg hform hfree
  let d := fun i j : D.InputCoord => (X.per 0).dist i.1 j.1
  let H := D.chart.precision (fun _ => e)
  let P := flatCovariance D e C
  obtain ⟨hP, hker, _⟩ := hCov d H
    (fun i j => ⟨Tools.dist_nonneg _ _ _, Tools.dist_symm _ _ _⟩)
    (fun i => le_antisymm
      ((ObsTorus.dist_le (X.per 0) (z := 0) (by simp)).trans_eq (by simp [euclNorm]))
      (Tools.dist_nonneg _ _ _))
    (fun i j k => Tools.dist_triangle _ _ _ _)
    (fun i r => (coord_ball_count (X.per 0) n i r).trans (by gcongr; linarith))
    (hspec _) (hprec _).2 s hs
  have haC' : a ≤ aC := (min_le_right _ _).trans (min_le_right _ _)
  have haF : a ≤ F.rate := (min_le_right _ _).trans (min_le_left _ _)
  have hker' : KernelLe d a P KC KC :=
    kernelLe_mono (fun i j => Tools.dist_nonneg _ _ _) haC' le_rfl le_rfl hker
  have hKin : KernelLe (X.per 0).dist a D.fullKinetic Kkin Kkin :=
    kernelLe_mono (Tools.dist_nonneg (X.per 0)) haF (le_max_right _ _) (le_max_right _ _)
      (fullKinetic_weighted D hform)
  let u : D.InputCoord → ℝ := fun i => D.polyWeight a Y (.inl i)
  let v : D.OutputCoord → ℝ := fun j => D.polyWeight a Y (.inr j)
  have hu (i : D.InputCoord) : 1 ≤ u i := polyWeight_one_le D ha.le Y _
  have hv (j : D.OutputCoord) : 1 ≤ v j := polyWeight_one_le D ha.le Y _
  have hcol (j : D.InputCoord) : ∑ i, u i * |P i j| ≤ K * u j :=
    (anchor_column P d a KC u (fun i => zero_le_one.trans (hu i))
      (inputWeight_ratio D ha.le hT Y) hker' j).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (zero_le_one.trans (hu j)))
  let M := flatMeanMatrix D.chart e P D.fullKinetic
  have hrow (i : D.InputCoord) : ∑ j, |M i j| * v j ≤ K * u i :=
    (flat_mean_weighted D ha.le (zero_le_one.trans (le_max_left _ _)) hgrid hreg.lawful hT
      P hker' hKin Y e i).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (zero_le_one.trans (hu i)))
  obtain ⟨P₁, P₂, hdeg, hnorm, h₁, h₂⟩ := hpoly P M u v f₀ f₁ hP hu hv hcol hrow hd₀ hd₁
  have hweight : Sum.elim u v = D.polyWeight a Y := by
    funext i
    cases i <;> rfl
  rw [hweight] at hnorm
  have hnorm' := hnorm.trans (mul_le_mul_of_nonneg_left
    ((add_le_add
      (LiftFlat.polyNorm_mono (fun i => zero_le_one.trans (polyWeight_one_le D ha.le Y i))
        (polyWeight_mono D (min_le_left _ _) Y) f₀)
      (LiftFlat.polyNorm_mono (fun i => zero_le_one.trans (polyWeight_one_le D ha.le Y i))
        (polyWeight_mono D (min_le_left _ _) Y) f₁)).trans hsrc) hB.le)
  refine ⟨P₁, P₂, hdeg, hnorm', ?_, ?_⟩
  · intro p i
    rw [← flatMeanMatrix_mulVec]
    exact h₁ p.2 p.1 i
  · intro p i
    rw [← flatMeanMatrix_mulVec]
    exact h₂ p.2 p.1 i

end

end SigmaModel.LiftInverseSource
