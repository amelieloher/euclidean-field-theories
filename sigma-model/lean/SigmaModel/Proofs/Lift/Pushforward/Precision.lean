module

public import SigmaModel.Proofs.Lift.Pushforward.ParentChart
public import SigmaModel.Proofs.Lift.Chart.Fourier
public import SigmaModel.Proofs.Spin.Smoothing.Kernel

/-! Tangency and symmetry of the precision and covariance in L3875–L3877 and L4050. -/

public section

open scoped Matrix
open Matrix
namespace SigmaModel.LiftPushforward

open Bg Classical

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
variable (D : LiftChart X Y n) (V : Config Y n)

private theorem precision_eq :
    D.precision V = D.tangent V *
      Matrix.of (spinCovCoords n (D.kinetic + D.avgᵀ * D.avg)) * D.tangent V +
      (1 - D.tangent V) := by
  ext i j
  by_cases h : i = j <;> simp [LiftChart.precision, h]

theorem precision_commutes : Commute (D.tangent V) (D.precision V) := by
  rw [precision_eq]
  change _ * _ = _ * _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul]
  congr 1
  calc
    _ = D.tangent V * (Matrix.of (spinCovCoords n (D.kinetic + D.avgᵀ * D.avg))) *
        D.tangent V := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, tangent_idem]
    _ = _ := by rw [Matrix.mul_assoc _ (D.tangent V) (D.tangent V), tangent_idem]

theorem precision_symmetric (hK : D.kineticᵀ = D.kinetic) :
    (D.precision V)ᵀ = D.precision V := by
  let M := D.kinetic + D.avgᵀ * D.avg
  have hM : Mᵀ = M := by simp [M, hK]
  have hA : (Matrix.of (spinCovCoords n M))ᵀ = Matrix.of (spinCovCoords n M) := by
    ext ⟨x,i⟩ ⟨y,j⟩
    have hh := congrFun (congrFun hM x) y
    change (if j = i then M y x else 0) = if i = j then M x y else 0
    change M y x = M x y at hh
    by_cases hij : i = j
    · simp [hij, hh]
    · simp [hij, Ne.symm hij]
  rw [precision_eq, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, tangent_symm D V]
  change D.tangent V * ((Matrix.of (spinCovCoords n M))ᵀ * D.tangent V) + _ = _
  rw [hA]
  simp [Matrix.mul_assoc, M]

omit [Fintype Y] in
theorem drift_projected : D.tangent V *ᵥ D.drift V = D.drift V := by
  unfold LiftChart.drift
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, tangent_idem D V]

private theorem polynomial_cov_commutes {I : Type} [Fintype I] [DecidableEq I]
    (T H : Matrix I I ℝ) (h : Commute T H) (s C : ℝ) :
    Commute T (liftGaussianCov s C H) := by
  have hb : Commute T (1 - C⁻¹ • H) := (Commute.one_right T).sub_right (h.smul_right _)
  have hr : Commute T (Bg.invSqrtMatrix C ⌈s ^ 2⌉₊ H) := by
    unfold Bg.invSqrtMatrix
    exact Commute.sum_right _ _ _ fun j _ => (hb.pow_right j).smul_right _
  exact hr.mul_right hr

theorem covariance_commutes [DecidableEq (X × Fin n)] (C : ℝ) :
    Commute (D.tangent V) (liftGaussianCov (scale D) C (D.precision V)) :=
  polynomial_cov_commutes _ _ (precision_commutes D V) _ _

theorem perturbation_projected (z : Coords X n) :
    D.perturbation V (D.tangent V *ᵥ z) = D.perturbation V z := by
  simp only [LiftChart.perturbation, clip_projected, read_projected]

theorem kinetic_symmetric {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (S : ChartScale D.chart) {F : FormClass} (hF : IsForm F D.form) :
    D.chart.kineticᵀ = D.chart.kinetic := by
  obtain ⟨a,C,ha,hC,h⟩ := SpinActionKernelSpec.proof F
  have he := (h D.form hF (1 + Real.log D.strength) (by
    have hs := S.log_pos
    change 1 < Real.log D.strength at hs
    linarith)).1
  ext x y
  exact LiftChartBounds.fold_conv_symmetric ((liftAux L D.strength).per 0) he y x

end
end SigmaModel.LiftPushforward
