module

public import Phi44Eps.Statements.Foundations.FndB.Diffusion
public import Phi44Eps.Statements.S16.Facts
import Phi44Eps.Proofs.Foundations.GaussianParts.Standard
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S16.Laws.Density
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.Windows.Bounds

/-!
# The law of `η` and the mobility, for the form domain

Paper `paper/phi44eps.tex`, lines 6030, 6042 and 6126–6144. The law of `η` is `e^{-U}` with a smooth function `U` (`exists_etaLaw_eq_gibbsMeasure`). The mobility `Σ_R` is positive definite with `Σ_R ≤ 1`,
so the matrix `B = θ Σ_R^{1/2}` is invertible with `Bᵀ B = θ² Σ_R`, and `|Σ_R v|² ≤ ⟨v, Σ_R v⟩`.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix MatrixOrder ContDiff

namespace Phi44Eps.Proofs.ObsForm

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

theorem isProbabilityMeasure_etaLaw (hM : M.IsAdmissible) (R : ℝ≥0∞) (h : M.Fld) : IsProbabilityMeasure (M.etaLaw R h) :=
  ObsLaws.isProbabilityMeasure_obsLaw hM.param.1 M.s₀ R h

/-- The law of `η` is `e^{-U}` with a smooth function `U`. -/
theorem exists_etaLaw_eq_gibbsMeasure (hM : M.IsAdmissible) (hb : M.IsBase R h) : ∃ U : M.Fld → ℝ, ContDiff ℝ 2 U ∧ M.etaLaw R h = gibbsMeasure U := by
  obtain ⟨hZ, hZ₀, c, hc, e⟩ := obsEtaDensity M hM R h hb
  let q : M.Fld → ℝ := fun η => 1 / 2 * ((η - h) ⬝ᵥ ((M.θ • M.mobility R)⁻¹ *ᵥ (η - h)))
  have hq : ContDiff ℝ 2 q := by
    simp only [q, dotProduct, Matrix.mulVec, Pi.sub_apply]
    fun_prop
  refine ⟨fun η => q η - Real.log (torusZ M.N M.ε M.g M.lam M.s₀ η) - Real.log c, (hq.sub ((hZ.of_le (by simp)).log fun η => (hZ₀ η).ne')).sub contDiff_const, ?_⟩
  rw [e, gibbsMeasure]
  congr 1
  funext η
  have e₁ : -(q η - Real.log (torusZ M.N M.ε M.g M.lam M.s₀ η) - Real.log c) = Real.log c + (Real.log (torusZ M.N M.ε M.g M.lam M.s₀ η) + -q η) := by ring
  rw [e₁, Real.exp_add, Real.exp_add, Real.exp_log hc, Real.exp_log (hZ₀ η)]

/-! ### The mobility -/

theorem θ_pos (hM : M.IsAdmissible) : 0 < M.θ := ObsLaws.θ_pos hM

theorem mobility_posDef (hM : M.IsAdmissible) (hb : M.IsBase R h) : (M.mobility R).PosDef :=
  (ObsEnergy.torusWindowMatrix_posDef hM.ε_nonneg (by linarith [hM.ε_le]) hM.s₀_pos hb.lt).smul (inv_pos.2 (θ_pos hM))

/-- `⟨v, K_s v⟩ ≤ |v|²`: the kernel of `K_s` is nonnegative with the sum one. -/
private theorem smooth_form_le {N : ℕ} [NeZero N] (s : ℝ) (v : TorusField N) : v ⬝ᵥ (smoothMatrix N s *ᵥ v) ≤ v ⬝ᵥ v := by
  have hk (x : TorusSite N) : 0 ≤ torusSmoothingKernel N s x := Kernels.torusHeatKernel_nonneg N (sq_nonneg s) x
  have h₁ (x : TorusSite N) : ∑ y, torusSmoothingKernel N s (x - y) = 1 :=
    ((Equiv.subLeft x).sum_comp (torusSmoothingKernel N s)).trans (Kernels.sum_torusHeatKernel N (s ^ 2))
  have h₂ (y : TorusSite N) : ∑ x, torusSmoothingKernel N s (x - y) = 1 :=
    ((Equiv.subRight y).sum_comp (torusSmoothingKernel N s)).trans (Kernels.sum_torusHeatKernel N (s ^ 2))
  have a₁ : ∑ x, ∑ y, torusSmoothingKernel N s (x - y) * v x ^ 2 = ∑ x, v x ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, h₁, one_mul]
  have a₂ : ∑ x, ∑ y, torusSmoothingKernel N s (x - y) * v y ^ 2 = ∑ y, v y ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, h₂, one_mul]
  calc v ⬝ᵥ (smoothMatrix N s *ᵥ v) = ∑ x, ∑ y, torusSmoothingKernel N s (x - y) * (v x * v y) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, smoothMatrix, Matrix.circulant_apply]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ x, ∑ y, (torusSmoothingKernel N s (x - y) * v x ^ 2 + torusSmoothingKernel N s (x - y) * v y ^ 2) / 2 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        have := mul_nonneg (hk (x - y)) (sq_nonneg (v x - v y))
        linarith only [this]
    _ = v ⬝ᵥ v := by
        simp only [← Finset.sum_div, Finset.sum_add_distrib, a₁, a₂, dotProduct, ← pow_two]
        ring

/-- `Σ_R ≤ 1` as a quadratic form (line 6042). -/
theorem mobility_form_le (hM : M.IsAdmissible) (hb : M.IsBase R h) (v : M.Fld) : v ⬝ᵥ (M.mobility R *ᵥ v) ≤ v ⬝ᵥ v := by
  have h₀ := hM.s₀_pos
  have hθ := θ_pos hM
  have h₁ := (obsWindowBounds M hM (M.s₀ / 2) M.s₀ R (by positivity) (by linarith only [h₀]) hb.lt.le).2.1
  have h₂ := (Matrix.le_iff.1 h₁).dotProduct_mulVec_nonneg v
  change 0 ≤ v ⬝ᵥ ((M.θ • smoothMatrix M.N M.s₀ - M.window M.s₀ R) *ᵥ v) at h₂
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at h₂
  rw [ObsModel.mobility, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ hθ]
  exact h₂.trans (mul_le_mul_of_nonneg_left (smooth_form_le _ v) hθ.le)

theorem mobilityRoot_mul_self (hM : M.IsAdmissible) (hb : M.IsBase R h) : M.mobilityRoot R * M.mobilityRoot R = M.mobility R :=
  GaussianParts.sqrt_mul_sqrt (mobility_posDef hM hb).posSemidef

theorem mobilityRoot_transpose (M : ObsModel) (R : ℝ≥0∞) : (M.mobilityRoot R)ᵀ = M.mobilityRoot R := GaussianParts.sqrt_transpose _

theorem isUnit_det_mobilityRoot (hM : M.IsAdmissible) (hb : M.IsBase R h) : IsUnit (M.mobilityRoot R).det := by
  have h₁ := ObsLaws.isUnit_det (mobility_posDef hM hb)
  rw [← mobilityRoot_mul_self hM hb, Matrix.det_mul] at h₁
  exact isUnit_of_mul_isUnit_left h₁

theorem isUnit_det_energyRoot (hM : M.IsAdmissible) (hb : M.IsBase R h) : IsUnit (M.energyRoot R).det := by
  rw [ObsModel.energyRoot, Matrix.det_smul]
  exact (((θ_pos hM).ne'.isUnit).pow _).mul (isUnit_det_mobilityRoot hM hb)

/-- `⟨B v, B w⟩ = θ² ⟨v, Σ_R w⟩`. -/
theorem energyRoot_dotProduct (hM : M.IsAdmissible) (hb : M.IsBase R h) (v w : M.Fld) :
    (M.energyRoot R *ᵥ v) ⬝ᵥ (M.energyRoot R *ᵥ w) = (M.θ • v) ⬝ᵥ (M.mobility R *ᵥ (M.θ • w)) := by
  rw [ObsModel.energyRoot, Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    mobilityRoot_transpose, Matrix.mulVec_mulVec, mobilityRoot_mul_self hM hb, dotProduct_comm]

theorem mobility_symm (hM : M.IsAdmissible) (hb : M.IsBase R h) (v w : M.Fld) : v ⬝ᵥ (M.mobility R *ᵥ w) = w ⬝ᵥ (M.mobility R *ᵥ v) := by
  have e : (M.mobility R)ᵀ = M.mobility R := by simpa using (mobility_posDef hM hb).isHermitian.eq
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, e, dotProduct_comm]

/-- `|Σ_R v|² ≤ ⟨v, Σ_R v⟩`, since `0 ≤ Σ_R ≤ 1` (line 6176). -/
theorem sqNorm_mobility_le (hM : M.IsAdmissible) (hb : M.IsBase R h) (v : M.Fld) : sqNorm (M.mobility R *ᵥ v) ≤ v ⬝ᵥ (M.mobility R *ᵥ v) := by
  have e (a b : M.Fld) : (M.mobilityRoot R *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (M.mobilityRoot R *ᵥ b) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, mobilityRoot_transpose, dotProduct_comm]
  have e₂ : M.mobility R *ᵥ v = M.mobilityRoot R *ᵥ (M.mobilityRoot R *ᵥ v) := by rw [Matrix.mulVec_mulVec, mobilityRoot_mul_self hM hb]
  have h₁ := mobility_form_le hM hb (M.mobilityRoot R *ᵥ v)
  have h₂ : sqNorm (M.mobility R *ᵥ v) = (M.mobility R *ᵥ v) ⬝ᵥ (M.mobility R *ᵥ v) := by simp only [sqNorm, dotProduct, pow_two]
  have h₃ : (M.mobility R *ᵥ v) ⬝ᵥ (M.mobility R *ᵥ v) = (M.mobilityRoot R *ᵥ v) ⬝ᵥ (M.mobility R *ᵥ (M.mobilityRoot R *ᵥ v)) := by
    have c : M.mobilityRoot R *ᵥ (M.mobility R *ᵥ v) = M.mobility R *ᵥ (M.mobilityRoot R *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← mobilityRoot_mul_self hM hb, Matrix.mul_assoc]
    rw [← c, ← e, ← e₂]
  rw [h₂, h₃]
  exact h₁.trans_eq (by rw [e, ← e₂])

end Phi44Eps.Proofs.ObsForm
