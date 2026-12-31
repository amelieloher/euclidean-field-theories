module

public import SigmaModel.Proofs.Lift.SourceExpansion.Spatial
public import SigmaModel.Proofs.Lift.SourceExpansion.KernelBounds
public import SigmaModel.Proofs.Lift.SourceExpansion.Prediction
import SigmaModel.Proofs.Lift.Chart.Kernel
import SigmaModel.Proofs.Lift.Chart.Fourier
import SigmaModel.Proofs.Step.FormalContraction.KernelBounds
import SigmaModel.Proofs.Obs.EdgeLift.Forms

/-!
# Uniform kernels for LiftSourceExpansion (L4003, L4028–L4042)
-/

public section

open scoped Matrix
namespace SigmaModel.LiftSource

open ObsEnergy

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L)

abbrev Fine := (liftAux L D.strength).Grp 0
abbrev Coarse := (liftAux L D.strength).Grp 1

@[expose] def fullPrediction : Matrix (Fine D) (Coarse D) ℝ :=
  foldKernel ((liftAux L D.strength).per 0).lift ((liftAux L D.strength).per 1).proj
    (D.grid.pred D.covariance)

@[expose] def cutPrediction : Matrix (Fine D) (Coarse D) ℝ :=
  foldKernel ((liftAux L D.strength).per 0).lift ((liftAux L D.strength).per 1).proj
    (liftTruncatedPred D.grid D.covariance (Real.log D.strength))

abbrev stepDist := sourceDist (liftAux L D.strength) D.grid 0

@[expose] def stepQuadratic : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ :=
  quadraticPoly (jointTensor (jointQuadratic D.fullKinetic D.chart.avg))

/-- Uniform kernel estimates needed for the source expansion. -/
structure StepKernelBounds (a B ε : ℝ) : Prop where
  symmetric : D.fullKineticᵀ = D.fullKinetic
  normal : (D.fullKinetic + D.chart.avgᵀ * D.chart.avg) * fullPrediction D = D.chart.avgᵀ
  quadRows : ∀ s, ∑ t, Real.exp (a * stepDist D s t) *
    ‖jointQuadratic D.fullKinetic D.chart.avg s t‖ ≤ B
  prediction : ∀ x Y, |fullPrediction D x Y| ≤
    B * Real.exp (-a * stepDist D (Sum.inl x) (Sum.inr Y))
  cut : ∀ x Y, |cutPrediction D x Y - fullPrediction D x Y| ≤ ε
  cutBound : ∀ x Y, |cutPrediction D x Y| ≤ B

private theorem fullKinetic_weighted {F : FormClass} (hform : IsForm F D.form) :
    KernelLe ((liftAux L D.strength).per 0).dist F.rate D.fullKinetic F.upper F.upper := by
  have hsum := summable_of_sum_le
    (fun x => mul_nonneg (Real.exp_pos _).le (abs_nonneg (D.form x))) hform.decay
  exact LiftChartBounds.fold_conv_bound _ F.rate_pos.le hsum
    (Real.tsum_le_of_sum_le (fun _ => by positivity) hform.decay)

private theorem pointwise_of_kernel {X Y : Type} [Fintype Y] {d : X → Y → ℝ}
    {a B C : ℝ} {P : X → Y → ℝ} (hP : KernelLe d a P B C) (x : X) (y : Y) :
    |P x y| ≤ B * Real.exp (-a * d x y) := by
  have hsum := (hP.1 x).2
  rw [tsum_fintype] at hsum
  have hh := (Finset.single_le_sum (fun j _ => (show 0 ≤ Real.exp (a * d x j) * ‖P x j‖ by
    positivity)) (Finset.mem_univ y)).trans hsum
  rw [← Real.norm_eq_abs]
  calc
    _ = (Real.exp (a * d x y) * ‖P x y‖) * Real.exp (-a * d x y) := by
      rw [mul_comm (Real.exp (a * d x y)), mul_assoc, ← Real.exp_add]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le

/-- Uniform step kernel data at any fixed side, with rates up to a common
positive rate determined by the covariance and form classes. -/
theorem stepKernel_estimates (A : ℕ → ℝ) (F : FormClass) (L : ℕ) [NeZero L] :
    ∃ r M : ℝ, 0 < r ∧ 1 ≤ M ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ r → ∃ B : ℝ, 1 ≤ B ∧
      ∀ {n : ℕ} (D : LiftStepData n L) (φ : ℝ → ℝ),
        D.grid = ordinaryGrid φ L → D.grid.IsRegular A → IsForm F D.form →
        D.grid.IsCovariance D.form D.covariance →
        StepKernelBounds D a B (2 * M * Real.exp (-r * Real.log D.strength ^ 6)) := by
  obtain ⟨r₀, M₀, hr₀, hM₀, hpred⟩ := fixed_side_prediction A F L
  let r := min r₀ F.rate
  let M := max 1 M₀
  have hr : 0 < r := lt_min hr₀ F.rate_pos
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨r, M, hr, hM, ?_⟩
  intro a ha har
  let J := max 1 (max F.upper ((1 + (L : ℝ) ^ 2) * Real.exp (a * L)))
  let B := J ^ 2 + 2 * J + 1 + (1 + Real.exp (r * L)) * M + M + 1
  have hJ : 1 ≤ J := le_max_left _ _
  have hJ₀ := zero_le_one.trans hJ
  have hM₁ := zero_le_one.trans hM
  have hB : 1 ≤ B := by
    dsimp [B]
    nlinarith [mul_nonneg (show 0 ≤ 1 + Real.exp (r * L) by positivity) hM₁]
  refine ⟨B, hB, ?_⟩
  intro n D φ hgrid hg hform hc
  let X := liftAux L D.strength
  let T := X.per 0
  let U := X.per 1
  have hside : D.grid.side = L := by rw [hgrid]; rfl
  have hT : T.IsCoarse D.grid U := by rw [hgrid]; exact LiftFlat.auxiliary_compatible φ L _
  have hnormal := folded_normal hg hform hc T U hT
  have hsym : D.fullKineticᵀ = D.fullKinetic := by
    ext x y
    exact LiftChartBounds.fold_conv_symmetric T (ObsEdgeLift.form_even hform) y x
  have hpred₀ := hpred hg hside hform hc
  have hpredr : KernelLe D.grid.centreDist r (D.grid.pred D.covariance) M M :=
    kernel_mono (FormalContraction.kernel_rate_mono hpred₀ (min_le_left _ _)
      (fun _ _ => Real.sqrt_nonneg _)) (le_max_right _ _) (le_max_right _ _)
  have hreg : (ordinaryGrid φ L).IsRegular A := hgrid ▸ hg
  have hcov : (ordinaryGrid φ L).IsCovariance D.form D.covariance := hgrid ▸ hc
  have hTr : T.IsCoarse (ordinaryGrid φ L) U := hgrid ▸ hT
  have hPfull := folded_full_prediction hreg hform hcov hr.le (hgrid ▸ hpredr) X 0 hTr
  have hPcut := folded_compensated_prediction hreg hform hcov hr.le (hgrid ▸ hpredr)
    X 0 hTr (Real.log D.strength)
  have hPfull' : KernelLe (X.liftParentDist D.grid 0) r (fullPrediction D) M ((L : ℝ) ^ 2 * M) := by
    rw [fullPrediction, hgrid]
    exact hPfull
  have hPcut' : KernelLe (X.liftParentDist D.grid 0) r (cutPrediction D)
      ((1 + Real.exp (r * L)) * M) ((L : ℝ) ^ 2 * ((1 + Real.exp (r * L)) * M)) := by
    rw [cutPrediction, hgrid]
    exact hPcut.1
  have hPtail (x : Fine D) : ∑ Y, ‖cutPrediction D x Y - fullPrediction D x Y‖ ≤
      2 * M * Real.exp (-r * Real.log D.strength ^ 6) := by
    rw [cutPrediction, fullPrediction, hgrid]
    exact (hPcut.2 x).trans_eq (by ring)
  have hK₀ := fullKinetic_weighted D hform
  have hK : KernelLe (fun x y => stepDist D (Sum.inl x) (Sum.inl y)) a D.fullKinetic J J := by
    rw [show (fun x y : Fine D => stepDist D (Sum.inl x) (Sum.inl y)) = T.dist from
      funext fun x => funext fun y => sourceDist_fine X D.grid 0 x y]
    exact kernel_mono (FormalContraction.kernel_rate_mono hK₀
      (har.trans (min_le_right _ _)) (fun _ _ => dist_nonneg T _ _))
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _))
  have hQ : KernelLe (fun x Y => stepDist D (Sum.inl x) (Sum.inr Y)) a D.chart.avgᵀ J J := by
    rw [show (fun x : Fine D => fun Y : Coarse D => stepDist D (Sum.inl x) (Sum.inr Y)) =
      X.liftParentDist D.grid 0 from
      funext fun x => funext fun Y => sourceDist_mixed X D.grid 0 hT x Y]
    have hh := folded_avg_weighted hreg ha X 0 hTr
    have he : KernelLe (X.liftParentDist D.grid 0) a D.chart.avgᵀ
        (Real.exp (a * L)) ((L : ℝ) ^ 2 * Real.exp (a * L)) := by
      change KernelLe (X.liftParentDist D.grid 0) a
        (Matrix.of (foldKernel U.lift T.proj D.grid.avg))ᵀ _ _
      rw [hgrid]
      exact hh
    refine kernel_mono he ?_ ?_
    · exact (le_mul_of_one_le_left (Real.exp_pos _).le
        (show 1 ≤ 1 + (L : ℝ) ^ 2 by linarith [sq_nonneg (L : ℝ)])).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · exact (mul_le_mul_of_nonneg_right (by linarith : (L : ℝ) ^ 2 ≤ 1 + (L : ℝ) ^ 2)
        (Real.exp_pos _).le).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hExpM : 0 ≤ (1 + Real.exp (r * L)) * M := by positivity
  have hquad : J ^ 2 + 2 * J + 1 ≤ B := by dsimp [B]; linarith
  have hMle : M ≤ B := by dsimp [B]; linarith [sq_nonneg J]
  have hcutle : (1 + Real.exp (r * L)) * M ≤ B := by dsimp [B]; linarith [sq_nonneg J]
  refine ⟨hsym, hnormal, fun s => (jointQuadratic_row_bound (stepDist D)
    (sourceDist_nonneg X D.grid 0) (sourceDist_symm X D.grid 0) (sourceDist_self X D.grid 0)
    (sourceDist_triangle X D.grid 0) a J ha hJ₀ _ _ hK hQ s).trans hquad, ?_, ?_, ?_⟩
  · intro x Y
    have he := pointwise_of_kernel hPfull' x Y
    change |fullPrediction D x Y| ≤
      B * Real.exp (-a * sourceDist X D.grid 0 (Sum.inl x) (Sum.inr Y))
    rw [sourceDist_mixed X D.grid 0 hT]
    refine he.trans ?_
    apply mul_le_mul hMle _ (Real.exp_pos _).le (zero_le_one.trans hB)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg har)
      (Tools.parentDist_nonneg X D.grid 0 _ _))
  · intro x Y
    exact (by simpa only [Real.norm_eq_abs] using (Finset.single_le_sum
      (fun Z _ => norm_nonneg (cutPrediction D x Z - fullPrediction D x Z))
      (Finset.mem_univ Y)).trans (hPtail x))
  · intro x Y
    have hsum := (hPcut'.1 x).2
    rw [tsum_fintype] at hsum
    have hh := (Finset.single_le_sum (fun Z _ => norm_nonneg (cutPrediction D x Z))
      (Finset.mem_univ Y)).trans (Finset.sum_le_sum fun Z _ =>
        le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp
          (mul_nonneg hr.le (Tools.parentDist_nonneg X D.grid 0 x Z))))
    exact (by simpa only [Real.norm_eq_abs] using hh.trans (hsum.trans hcutle))

end
end SigmaModel.LiftSource


