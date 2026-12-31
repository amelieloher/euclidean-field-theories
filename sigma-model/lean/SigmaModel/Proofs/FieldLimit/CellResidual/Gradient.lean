module

public import SigmaModel.Proofs.Mob.Residual.Trial
public import SigmaModel.Proofs.Mob.Residual.Conditional
public import SigmaModel.Proofs.FieldLimit.CellResidual.Rotation
public import SigmaModel.Proofs.FieldLimit.LiftSums.FibreProjection
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
public import SigmaModel.Proofs.FormCalc.Subdivision.Integral
public import SigmaModel.Proofs.Tools.SphereBasics.Fibres

/-! The trial gradient comparison for FieldLiftCellResidual, L8016–L8023. -/

public section

open MeasureTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace SigmaModel.FieldCellResidual

open FormCalc MobResidualProof

/-- Components of a smooth scalar gradient are continuous. -/
theorem continuous_gradArray {ι : Type} [Fintype ι] {n : ℕ}
    (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    Continuous (gradArray F) :=
  continuous_pi fun I => Bg.Codifferential.continuous_frameDeriv hF (I 0)

/-- Smooth scalar gradient arrays are square-integrable under a finite spin law. -/
theorem gradArray_memLp {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    MemLp (fun q => arr (gradArray F q)) 2 ν :=
  FormCalc.Subdivision.class_memLp (gradient_closed ν F hF).1

/-- For a smooth vector read, the gradient class of a scalar component is linear
in the testing vector. -/
theorem gradClass_sub {ι : Type} [Fintype ι] {n : ℕ}
    (ν : Measure (Config ι n)) [IsFiniteMeasure ν]
    (y : (ι → Amb n) → Amb n) (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) (v u : Amb n) :
    cls ν (gradArray fun q => ⟪v, y q⟫_ℝ) - cls ν (gradArray fun q => ⟪u, y q⟫_ℝ) =
      cls ν (gradArray fun q => ⟪v - u, y q⟫_ℝ) := by
  let F := fun q => ⟪v, y q⟫_ℝ
  let H := fun q => ⟪u, y q⟫_ℝ
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F := ContDiff.inner ℝ contDiff_const hy
  have hH : ContDiff ℝ (↑(⊤ : ℕ∞)) H := ContDiff.inner ℝ contDiff_const hy
  rw [← FieldLiftSums.cls_sub (gradArray_memLp ν F hF) (gradArray_memLp ν H hH)]
  congr 1
  funext q I
  change gradArray F q I - gradArray H q I = _
  have he : (fun q => ⟪v - u, y q⟫_ℝ) = F - H := by
    funext q
    exact inner_sub_left _ _ _
  rw [he]
  simp only [gradArray, fderiv_sub (hF.differentiable (by simp) _)
    (hH.differentiable (by simp) _), sub_apply]

/-- The conditional trial difference is bounded by the neighbour chord and the
averaged Gram error. -/
theorem conditional_gradient_difference {R n L : ℕ} [NeZero R] [NeZero L]
    (hn : 0 < n) (ρ : ℝ → ℝ) (c β : ℝ) (B : ℕ → ℝ) (j : ℕ) (a : Site R R)
    (hfit : 2 * L ^ j ≤ R) (hB : 0 ≤ B j / β)
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) (mobDirection (n := n) (L := L) ρ c B j))
    (η : Config (Site R R) n) (he : ‖mobRightDir a (L ^ j) η‖ = 1)
    (u V : Amb n) (hu : ‖u‖ = 1) (hV : ‖V‖ ≤ 1) :
    let Q := square a (L ^ j)
    let ν := condLaw β Q η
    let e := mobRightDir a (L ^ j) η
    let y := mobBoxDirection (L := L) ρ c B j a
    let v := Matrix.toEuclideanLin (Matrix.vecMulVec u V - Matrix.vecMulVec V u) e
    let t := Real.sqrt (B j / β * Q.card)
    let X := ∫ q, ‖mobGram (B j / β) (mobDirection (L := L) ρ c B j)
      (mobCellSpins a (glue Q q η)) - mobProjection e‖ ∂ν
    ‖t • cls ν (gradArray fun q => ⟪v, y q⟫_ℝ) -
      t • cls ν (gradArray fun q => ⟪u, y q⟫_ℝ)‖ ^ 2 ≤ 8 * ‖V - e‖ + 9 * X := by
  intro Q ν e y v t X
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  have hy' : ContDiff ℝ (↑(⊤ : ℕ∞)) y := by
    dsimp [y]
    rw [boxDirection_eq ρ c B j a (by omega : L ^ j ≤ R)]
    exact hy.comp (cellRead a (by omega : L ^ j ≤ R)).contDiff
  let F := fun q => ⟪v - u, y q⟫_ℝ
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F := ContDiff.inner ℝ contDiff_const hy'
  have hclass := (gradient_closed ν F hF).1
  change ‖t • cls ν (gradArray fun q => ⟪v, y q⟫_ℝ) -
    t • cls ν (gradArray fun q => ⟪u, y q⟫_ℝ)‖ ^ 2 ≤ _
  have hsub := smul_sub t (cls ν (gradArray fun q => ⟪v, y q⟫_ℝ))
    (cls ν (gradArray fun q => ⟪u, y q⟫_ℝ))
  rw [← hsub, gradClass_sub ν y hy', norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    show t ^ 2 = B j / β * Q.card from Real.sq_sqrt (by positivity)]
  have hnorm : ‖cls ν (gradArray F)‖ ^ 2 = ∫ q, ∑ I, gradArray F q I ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, one_class_inner hclass hclass]
    simp only [pow_two]
    congr 1
  rw [hnorm, ← integral_const_mul]
  let G := fun q : Config Q n => mobGram (B j / β) (mobDirection (L := L) ρ c B j)
    (mobCellSpins a (glue Q q η))
  have hG : Continuous G :=
    (continuous_mobGram _ _ hy).comp ((continuous_cellSpins a).comp (continuous_glue Q η))
  have hpoint (q : Config Q n) :
      (B j / β * Q.card) * ∑ I, gradArray F q I ^ 2 ≤
        8 * ‖V - e‖ + 9 * ‖G q - mobProjection e‖ := by
    exact (box_gram ρ c B j a (by omega : L ^ j ≤ R) hy η q _ hB (v - u)).le.trans
      (wedge_gram_error u V hu hV
        (⟨e, by simpa [Metric.mem_sphere, dist_zero_right] using he⟩ : Sph n) (G q))
  have h := integral_mono (μ := ν)
    (Tools.integrable_continuous_config (F := fun q =>
      (B j / β * Q.card) * ∑ I, gradArray F q I ^ 2)
      (continuous_const.mul (continuous_finsetSum _ fun I _ =>
        ((continuous_apply I).comp (continuous_gradArray F hF)).pow 2)))
    (Tools.integrable_continuous_config
      (continuous_const.add (continuous_const.mul (hG.sub continuous_const).norm))) hpoint
  change (∫ q, (B j / β * Q.card) * ∑ I, gradArray F q I ^ 2 ∂ν) ≤
    ∫ q, 8 * ‖V - e‖ + 9 * ‖G q - mobProjection e‖ ∂ν at h
  have hI : Integrable (fun q => ‖G q - mobProjection e‖) ν :=
    Tools.integrable_continuous_config (hG.sub continuous_const).norm
  rw [integral_add (integrable_const (8 * ‖V - e‖)) (hI.const_mul 9),
    integral_const] at h
  simp only [integral_const_mul] at h ⊢
  simpa [X, G, Measure.real] using h

end SigmaModel.FieldCellResidual
