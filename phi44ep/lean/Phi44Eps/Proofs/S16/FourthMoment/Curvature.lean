module

public import Phi44Eps.Statements.Foundations.FndB.Energies
public import Phi44Eps.Defs.S16.Response
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Main
import Phi44Eps.Proofs.S16.Form.Law
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Laws.Matrices
import Phi44Eps.Proofs.S16.MobilityBounds.Convolution
import Phi44Eps.Proofs.S16.SmoothGradient.Form

/-!
# The curvature of the energy of the observation

Paper `paper/phi44eps.tex`, lines 6588–6592. The energy of `η` has the second derivative `D⁻¹ - G_{s₀}(η)` with `D = θΣ_R`, and the mobility of the diffusion is `Bᵀ B = θ²Σ_R`. Since `Σ_R ≤ 1` and
`G_{s₀}(η) ≤ χ_{s₀}` as quadratic forms, `θχ_{s₀} ≤ 2` gives `∂²U ≥ -θ (Bᵀ B)⁻¹`. This is the hypothesis of `DiffusionRegularises.Stmt` with `K = θ`. The paper has the smaller number `K = Cḡθ`; at times up
to `θ⁻¹` the difference is a constant factor.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder

namespace Phi44Eps.Proofs.SlowFourth

open ObsForm

variable {M : ObsModel} {R : ℝ≥0∞} {h : M.Fld}

private theorem fieldCov_comm {X : Type*} (μ : Measure (X → ℝ)) (x y : X) : fieldCov μ x y = fieldCov μ y x := covariance_comm _ _

private theorem covAt_isHermitian (R : ℝ≥0∞) (k : M.Fld) : (M.covAt R k).IsHermitian :=
  Matrix.IsHermitian.ext fun x y => fieldCov_comm (M.spinLaw R k) y x

/-- `⟨v, G_s(k) v⟩ ≤ χ_s |v|²` for every observation `k`. -/
private theorem covAt_form_le (hM : M.IsAdmissible) {s : ℝ} (hs : 0 < s) (k v : M.Fld) : v ⬝ᵥ (M.covAt (.ofReal s) k *ᵥ v) ≤ M.chi (.ofReal s) * (v ⬝ᵥ v) := by
  have h0 (x y : TorusSite M.N) := SmoothGrad.covAt_bounds hM hs k x y
  let w : M.Fld := fun x => |v x|
  have h1 : v ⬝ᵥ (M.covAt (.ofReal s) k *ᵥ v) ≤ w ⬝ᵥ (M.cov (.ofReal s) *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    calc v x * (M.covAt (.ofReal s) k x y * v y) = M.covAt (.ofReal s) k x y * (v x * v y) := by ring
      _ ≤ M.covAt (.ofReal s) k x y * (w x * w y) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_mul _ _)) (h0 x y).1
      _ ≤ M.cov (.ofReal s) x y * (w x * w y) := mul_le_mul_of_nonneg_right (h0 x y).2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = w x * (M.cov (.ofReal s) x y * w y) := by ring
  have h2 := (MobilityBounds.isConv_cov M (.ofReal s)).le_smul_one (covAt_isHermitian _ 0) (L := M.chi (.ofReal s))
    (Finset.sum_congr rfl fun x _ => abs_of_nonneg ((h0 x 0).1.trans (h0 x 0).2)).le
  have h3 := (Matrix.le_iff.1 h2).dotProduct_mulVec_nonneg w
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at h3
  have h4 : w ⬝ᵥ w = v ⬝ᵥ v := Finset.sum_congr rfl fun x _ => abs_mul_abs_self (v x)
  rw [h4] at h3
  linarith only [h1, h3]

/-- `|v|² ≤ ⟨v, Σ_R⁻¹ v⟩`, since `0 < Σ_R ≤ 1`. -/
private theorem le_mobility_inv_form (hM : M.IsAdmissible) (hb : M.IsBase R h) (v : M.Fld) : v ⬝ᵥ v ≤ v ⬝ᵥ ((M.mobility R)⁻¹ *ᵥ v) := by
  have hS := mobility_posDef hM hb
  set w := (M.mobility R)⁻¹ *ᵥ v with hw
  have e : M.mobility R *ᵥ w = v := by rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (ObsLaws.isUnit_det hS), Matrix.one_mulVec]
  have h1 := hS.posSemidef.dotProduct_mulVec_nonneg (w - v)
  rw [star_trivial, Matrix.mulVec_sub, e, sub_dotProduct, dotProduct_sub, dotProduct_sub, mobility_symm hM hb w v, e, dotProduct_comm w v] at h1
  linarith only [h1, mobility_form_le hM hb v]

/-- The mobility of the diffusion is `θ² Σ_R`. -/
private theorem energyRoot_sq (hM : M.IsAdmissible) (hb : M.IsBase R h) : (M.energyRoot R)ᵀ * M.energyRoot R = (M.θ * M.θ) • M.mobility R := by
  rw [ObsModel.energyRoot, Matrix.transpose_smul, mobilityRoot_transpose, Matrix.smul_mul, Matrix.mul_smul, mobilityRoot_mul_self hM hb, smul_smul]

private theorem inv_smul_of_isUnit {A : M.Mat} (hA : IsUnit A.det) {c : ℝ} (hc : c ≠ 0) : (c • A)⁻¹ = c⁻¹ • A⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.mul_nonsing_inv _ hA])

/-- The law of `η` is `e^{-U}` with an energy `U` with `∂²U ≥ -θ (Bᵀ B)⁻¹`, if `θ χ_{s₀} ≤ 2`. -/
theorem exists_energy (hM : M.IsAdmissible) (hb : M.IsBase R h) (hχ : M.θ * M.chi (.ofReal M.s₀) ≤ 2) :
    ∃ U : M.Fld → ℝ, IsGibbsEnergy U ∧ M.etaLaw R h = gibbsMeasure U ∧ HessianBoundedBelow (-M.θ • ((M.energyRoot R)ᵀ * M.energyRoot R)⁻¹) U := by
  obtain ⟨-, -, hU, -, hlaw, hk⟩ := Phi44Eps.Proofs.observationEnergy M.N M.ε M.g M.lam R h M.s₀ hM.ε_nonneg hM.ε_le hM.param hb.chain hM.s₀_pos hb.lt
  refine ⟨_, hU, hlaw, fun k => ?_⟩
  have hθ := θ_pos hM
  have hu := ObsLaws.isUnit_det (mobility_posDef hM hb)
  have hS : ((M.mobility R)⁻¹).IsHermitian := (mobility_posDef hM hb).isHermitian.inv
  have e1 : (torusWindowMatrix M.N M.ε M.s₀ R)⁻¹ = M.θ⁻¹ • (M.mobility R)⁻¹ := by
    rw [← inv_smul_of_isUnit hu hθ.ne', M.θ_smul_mobility hθ.ne']
    rfl
  have e2 : (Matrix.of (fieldCov (torusCutLaw M.N M.ε M.g M.lam M.s₀ k)) : M.Mat) = M.covAt (.ofReal M.s₀) k := by
    rw [ObsModel.covAt, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal hM.s₀_pos]
    rfl
  have e3 : M.θ • ((M.energyRoot R)ᵀ * M.energyRoot R)⁻¹ = M.θ⁻¹ • (M.mobility R)⁻¹ := by
    rw [energyRoot_sq hM hb, inv_smul_of_isUnit hu (mul_pos hθ hθ).ne', smul_smul, mul_inv, mul_inv_cancel_left₀ hθ.ne']
  rw [(hk k).2.1, e1, e2, neg_smul, e3, sub_neg_eq_add]
  have hS' : (M.θ⁻¹ • (M.mobility R)⁻¹).IsHermitian := hS.smul (IsSelfAdjoint.all _)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ((hS'.sub (covAt_isHermitian _ k)).add hS') fun v => ?_
  rw [star_trivial, Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (le_mobility_inv_form hM hb v) (inv_pos.2 hθ).le
  have h2 := covAt_form_le hM hM.s₀_pos k v
  have h3 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun x _ => mul_self_nonneg (v x)
  have h4 : M.chi (.ofReal M.s₀) ≤ 2 * M.θ⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀' hθ]; exact hχ
  have h5 := mul_le_mul_of_nonneg_right h4 h3
  linarith only [h1, h2, h5]

end Phi44Eps.Proofs.SlowFourth
