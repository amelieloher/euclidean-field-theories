module

public import SigmaModel.Proofs.Mass.Nondegenerate.Rotation
public import SigmaModel.Proofs.Mass.Nondegenerate.Read
public import SigmaModel.Proofs.Mass.Nondegenerate.Graph
public import SigmaModel.Proofs.Mass.Nondegenerate.Geometry

/-! Unnormalized angle test and its differential, L6342–L6353. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MassNondegenerate

open FormCalc Bg

noncomputable section

variable {n R ℓ : ℕ} [NeZero R]

/-- Direction read on one cell of the ambient configuration. -/
def directionRead (y : (MobOffset ℓ → Amb n) → Amb n) (o : Site R R) :
    (Site R R → Amb n) → Amb n := y ∘ readMap (mobSite o)

omit [NeZero R] in
theorem directionRead_spin (y : (MobOffset ℓ → Amb n) → Amb n) (o : Site R R)
    (q : Config (Site R R) n) :
    directionRead y o (ambient q) = y (ambient (mobCellSpins o q)) := by
  unfold directionRead
  apply congrArg y
  funext d
  exact readMap_apply _ _ _

theorem directionRead_smooth {y : (MobOffset ℓ → Amb n) → Amb n}
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) (o : Site R R) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (directionRead y o) :=
  hy.comp (readMap (mobSite o)).contDiff

/-- The angular numerator; the common scaling is applied after the score estimate. -/
def angleNumerator (y : (MobOffset ℓ → Amb n) → Amb n)
    (o o' : Site R R) (a : Fin n × Fin n) (q : Site R R → Amb n) : ℝ :=
  ⟪generator a (directionRead y o q), directionRead y o' q⟫_ℝ

omit [NeZero R] in
theorem angleNumerator_apply (y : (MobOffset ℓ → Amb n) → Amb n)
    (o o' : Site R R) (a : Fin n × Fin n) (q : Site R R → Amb n) :
    angleNumerator y o o' a q =
      ⟪generator a (directionRead y o q), directionRead y o' q⟫_ℝ := by rfl

theorem angleNumerator_smooth {y : (MobOffset ℓ → Amb n) → Amb n}
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) y) (o o' : Site R R) (a : Fin n × Fin n) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (angleNumerator y o o' a) :=
  ContDiff.inner ℝ ((generator a).contDiff.comp (directionRead_smooth hy o))
    (directionRead_smooth hy o')

theorem angleNumerator_derivative {y : (MobOffset ℓ → Amb n) → Amb n}
    (hy : Differentiable ℝ y) (o o' : Site R R) (a : Fin n × Fin n)
    (q v : Site R R → Amb n) :
    fderiv ℝ (angleNumerator y o o' a) q v =
      ⟪generator a (fderiv ℝ (directionRead y o) q v), directionRead y o' q⟫_ℝ +
      ⟪generator a (directionRead y o q), fderiv ℝ (directionRead y o') q v⟫_ℝ := by
  let U := directionRead y o
  let V := directionRead y o'
  have hU : Differentiable ℝ U := hy.comp (readMap (mobSite o)).differentiable
  have hV : Differentiable ℝ V := hy.comp (readMap (mobSite o')).differentiable
  have hAU : Differentiable ℝ ((generator a) ∘ U) := (generator a).differentiable.comp hU
  change fderiv ℝ (fun t => ⟪((generator a) ∘ U) t, V t⟫_ℝ) q v = _
  rw [fderiv_inner_apply ℝ (hAU q) (hV q)]
  have hd : fderiv ℝ ((generator a) ∘ U) q =
      (generator a).comp (fderiv ℝ U q) :=
    ((generator a).hasFDerivAt.comp q (hU q).hasFDerivAt).fderiv
  rw [hd, ContinuousLinearMap.comp_apply, add_comm]
  rfl

/-- The sum of squared frame derivatives of the numerator is bounded by
the two direction Jacobian sums. -/
theorem angleNumerator_gradient {y : (MobOffset ℓ → Amb n) → Amb n}
    (hy : Differentiable ℝ y) (hb : ∀ s : Config (MobOffset ℓ) n, ‖y (ambient s)‖ ≤ 1)
    (hℓ : ℓ ≤ R) (o o' : Site R R) {a : Fin n × Fin n} (ha : a ∈ planes n)
    (q : Config (Site R R) n) :
    ∑ d : Site R R × Fin n,
      (fderiv ℝ (angleNumerator y o o' a) (ambient q) (frame q d)) ^ 2 ≤
      8 * ((∑ i : Fin n, ∑ d : MobOffset ℓ × Fin n,
        (mobJacobian y (mobCellSpins o q) i d) ^ 2) +
        ∑ i : Fin n, ∑ d : MobOffset ℓ × Fin n,
        (mobJacobian y (mobCellSpins o' q) i d) ^ 2) := by
  let U := directionRead y o
  let V := directionRead y o'
  have hu : ‖U (ambient q)‖ ≤ 1 := by
    change ‖directionRead y o (ambient q)‖ ≤ 1
    rw [directionRead_spin]
    exact hb _
  have hv : ‖V (ambient q)‖ ≤ 1 := by
    change ‖directionRead y o' (ambient q)‖ ≤ 1
    rw [directionRead_spin]
    exact hb _
  have hOp (v : Amb n) : ‖generator a v‖ ≤ 2 * ‖v‖ :=
    ((generator a).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (generator_bound ha) (norm_nonneg _))
  have hpoint (d : Site R R × Fin n) :
      (fderiv ℝ (angleNumerator y o o' a) (ambient q) (frame q d)) ^ 2 ≤
        8 * (‖fderiv ℝ U (ambient q) (frame q d)‖ ^ 2 +
          ‖fderiv ℝ V (ambient q) (frame q d)‖ ^ 2) := by
    rw [angleNumerator_derivative hy]
    change (⟪generator a (fderiv ℝ U (ambient q) (frame q d)), V (ambient q)⟫_ℝ +
      ⟪generator a (U (ambient q)), fderiv ℝ V (ambient q) (frame q d)⟫_ℝ) ^ 2 ≤ _
    have h1 := abs_real_inner_le_norm (generator a (fderiv ℝ U (ambient q) (frame q d)))
      (V (ambient q))
    have h2 := abs_real_inner_le_norm (generator a (U (ambient q)))
      (fderiv ℝ V (ambient q) (frame q d))
    have h3 := (mul_le_mul (hOp (fderiv ℝ U (ambient q) (frame q d))) hv
      (norm_nonneg _) (by positivity))
    have hOpU : ‖generator a (U (ambient q))‖ ≤ 2 := (hOp _).trans (by linarith)
    have h4 := mul_le_mul_of_nonneg_right hOpU (norm_nonneg
        (fderiv ℝ V (ambient q) (frame q d)))
    have h5 := abs_le.mp (h1.trans (h3.trans_eq (mul_one _)))
    have h6 := abs_le.mp (h2.trans h4)
    nlinarith [sq_nonneg (‖fderiv ℝ U (ambient q) (frame q d)‖ -
      ‖fderiv ℝ V (ambient q) (frame q d)‖)]
  calc
    _ ≤ ∑ d, 8 * (‖fderiv ℝ U (ambient q) (frame q d)‖ ^ 2 +
        ‖fderiv ℝ V (ambient q) (frame q d)‖ ^ 2) := Finset.sum_le_sum fun d _ => hpoint d
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      unfold U V directionRead
      rw [read_jacobian_sq _ (mobSite_injective o hℓ) y hy,
        read_jacobian_sq _ (mobSite_injective o' hℓ) y hy]
      rfl

/-- The coordinate generator agrees with the matrix action on the ambient spins. -/
theorem generator_apply_matrix {a : Fin n × Fin n} (ha : a ∈ planes n) (u : Amb n) :
    generator a u = Matrix.toEuclideanLin (planeGen a.1 a.2) u := by
  let p : RotPlane n := ⟨a, by simpa [planes] using ha⟩
  rw [generator_eq p, neg_apply, FormCalc.Cost.planeGen_eq_neg p]

/-- Rotating the first cell with the long-box profile differentiates the numerator
by rotating its first direction twice. -/
theorem angleNumerator_rotation {y : (MobOffset ℓ → Amb n) → Amb n}
    (hy : Differentiable ℝ y)
    (he : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q,
      y (ambient (rotConfig g q)) = g (y (ambient q)))
    (hℓ : 0 < ℓ) {M : ℕ} (hM : 64 * ℓ ≤ M) (hR : 4 * (M + 2) ≤ R)
    (o : Site R R) {a : Fin n × Fin n} (ha : a ∈ planes n) (q : Config (Site R R) n) :
    let o' := o + ((M : ZMod R), 0)
    fderiv ℝ (angleNumerator y o o' a) (ambient q)
      (fun x => massRotationProfile o ℓ M x • rotField (planeGen a.1 a.2) q x) =
      ⟪generator a (generator a (directionRead y o (ambient q))),
        directionRead y o' (ambient q)⟫_ℝ := by
  dsimp only
  let o' : Site R R := o + ((M : ZMod R), 0)
  let w : Site R R → Amb n :=
    fun x => massRotationProfile o ℓ M x • rotField (planeGen a.1 a.2) q x
  obtain ⟨h₁, h₂⟩ := profile_cells hℓ hM hR o
  have hw₁ : readMap (mobSite (s := ℓ) o) w =
      fun d => generator a ((ambient (mobCellSpins o q)) d) := by
    funext d
    rw [readMap_apply]
    change massRotationProfile o ℓ M (mobSite o d) •
      rotField (planeGen a.1 a.2) q (mobSite o d) = _
    rw [(h₁ d).2, one_smul, generator_apply_matrix ha]
    rfl
  have hw₂ : readMap (mobSite (s := ℓ) o') w = 0 := by
    funext d
    rw [readMap_apply]
    change massRotationProfile o ℓ M (mobSite o' d) •
      rotField (planeGen a.1 a.2) q (mobSite o' d) = 0
    rw [h₂ d, zero_smul]
  have hd (s : Site R R) :
      fderiv ℝ (directionRead y s) (ambient q) =
        (fderiv ℝ y (ambient (mobCellSpins s q))).comp (readMap (mobSite s)) := by
    have hh := (hy (readMap (mobSite s) (ambient q))).hasFDerivAt.comp
      (ambient q) (readMap (mobSite (s := ℓ) s)).hasFDerivAt
    have hread : readMap (mobSite (s := ℓ) s) (ambient q) =
        ambient (mobCellSpins s q) := by
      funext d
      exact readMap_apply _ _ _
    rw [hread] at hh
    exact hh.fderiv
  change fderiv ℝ (angleNumerator y o o' a) (ambient q) w = _
  rw [angleNumerator_derivative hy, hd o, hd o', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hw₁, hw₂, map_zero, inner_zero_right, add_zero,
    equivariant_derivative y hy he (generator a) (generator_skew ha),
    directionRead_spin, directionRead_spin]

end

end SigmaModel.MassNondegenerate

