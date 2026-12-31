module

public import SigmaModel.Proofs.Spin.Output.Precision
public import SigmaModel.Proofs.Spin.Divergence.ProjectedTrace
public import SigmaModel.Proofs.Spin.Divergence.ChartField
public import SigmaModel.Proofs.Spin.Divergence.DensityDivergence

/-!
# The Gaussian score and the auxiliary chart score

L3298–L3302 and L3364. In the inner chart the derivative of the
subtracted quadratic is the Gaussian score, with zero normal component.
-/

public section

open scoped Matrix RealInnerProductSpace Kronecker Topology
open Filter Matrix

namespace SigmaModel.SpinDivergence

open Bg LiftPushforward LiftFlatScore

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

omit [Fintype X] [DecidableEq X] in
private theorem spin_cov_kronecker (n : ℕ) (C : Matrix X X ℝ) :
    spinCovCoords n C = C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases hij : i = j <;> simp [spinCovCoords,hij]

omit [DecidableEq X] in
theorem cov_coords_mul (C H : Matrix X X ℝ) :
    spinCovCoords n C * spinCovCoords n H = spinCovCoords n (C * H) := by
  simp only [spin_cov_kronecker, ← mul_kronecker_mul, Matrix.one_mul]

theorem cov_coords_inverse (C H : Matrix X X ℝ) (h : C * H = 1) :
    (spinCovCoords n C)⁻¹ = spinCovCoords n H := by
  have hp : spinCovCoords n C * spinCovCoords n H = 1 := by
    rw [cov_coords_mul,h,spin_cov_kronecker]
    simp
  exact Matrix.inv_eq_right_inv hp

theorem cov_gram_coords_inverse {L r n : ℕ} [NeZero L]
    (D : SpinAuxiliary L r n)
    (hD : D.ops.IsExact ((spinAux L r).per 0).step ((spinAux L r).per 1).step D.c₀) :
    (spinCovCoords n D.ops.cov)⁻¹ =
      spinCovCoords n (D.ops.gram ((spinAux L r).per 0).step D.c₀) := by
  apply cov_coords_inverse
  ext x y
  have h := congrFun (congrFun hD.cov_left x) y
  change (∑' z, D.ops.cov x z *
    D.ops.gram ((spinAux L r).per 0).step D.c₀ z y) = kerOne x y at h
  rw [tsum_fintype] at h
  change (∑ z, D.ops.cov x z * D.ops.gram ((spinAux L r).per 0).step D.c₀ z y) =
    (1 : Matrix ((spinAux L r).Grp 0) ((spinAux L r).Grp 0) ℝ) x y
  by_cases hxy : x = y <;> simpa only [Matrix.one_apply, kerOne,
    hxy, ite_true, ite_false] using h

omit [DecidableEq X] in
theorem covariance_site_mulVec (C : Matrix X X ℝ) (z : X × Fin n → ℝ) (x : X) :
    siteVector x (spinCovCoords n C *ᵥ z) = ∑ y, C x y • siteVector y z := by
  ext j
  change siteVector x (spinCovCoords n C *ᵥ z) j = (∑ y, C x y • siteVector y z : Amb n) j
  rw [siteVector_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  simp [spinCovCoords, Finset.sum_apply, siteVector_apply]

omit [DecidableEq X] in
theorem covariance_tangent (e : Sph n) (C : Matrix X X ℝ) (z : X × Fin n → ℝ)
    (hz : ∀ x, inner ℝ (e : Amb n) (siteVector x z) = 0) :
    ∀ x, inner ℝ (e : Amb n) (siteVector x (spinCovCoords n C *ᵥ z)) = 0 := by
  intro x
  rw [covariance_site_mulVec, inner_sum]
  simp [real_inner_smul_right, hz]

omit [DecidableEq X] in
theorem coords_sub_tangent (e : Sph n) (z w : X × Fin n → ℝ)
    (hz : ∀ x, inner ℝ (e : Amb n) (siteVector x z) = 0)
    (hw : ∀ x, inner ℝ (e : Amb n) (siteVector x w) = 0) :
    ∀ x, inner ℝ (e : Amb n) (siteVector x (z - w)) = 0 := by
  intro x
  rw [map_sub, inner_sub_right, hz, hw, sub_self]

theorem auxiliary_mean_tangent {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (V : Config ((spinAux L r).Grp 1) n) (x : (spinAux L r).Grp 0) :
    inner ℝ (SpinAuxiliary.pole V : Amb n) (siteVector x (D.mean V)) = 0 := by
  have he : siteVector x (D.mean V) = ∑ y, D.ops.pred x y • D.coords V y := by
    ext j
    change siteVector x (D.mean V) j = (∑ y, D.ops.pred x y • D.coords V y : Amb n) j
    simp [siteVector_apply, SpinAuxiliary.mean, Finset.sum_apply]
  rw [he, inner_sum]
  apply Finset.sum_eq_zero
  intro y _
  rw [real_inner_smul_right, SpinAuxiliary.coords, real_inner_smul_right]
  have h := ambientProj_inner (SpinAuxiliary.pole V) (V y)
  rw [ambientProj_apply] at h
  rw [h,mul_zero,mul_zero]

theorem gaussian_score_tangent {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (hD : D.ops.IsExact ((spinAux L r).per 0).step ((spinAux L r).per 1).step D.c₀)
    (V : Config ((spinAux L r).Grp 1) n)
    (z : (spinAux L r).Grp 0 × Fin n → ℝ)
    (hz : ∀ x, inner ℝ (SpinAuxiliary.pole V : Amb n) (siteVector x z) = 0) :
    ∀ x, inner ℝ (SpinAuxiliary.pole V : Amb n)
      (siteVector x (gaussianScore (D.mean V) (spinCovCoords n D.ops.cov) z)) = 0 := by
  rw [gaussianScore, cov_gram_coords_inverse D hD]
  exact covariance_tangent _ _ _ (coords_sub_tangent _ _ _ hz (auxiliary_mean_tangent D V))

private theorem siteVector_embed (x y : X) (v : Amb n) :
    siteVector y (siteEmbed x v) = if y = x then v else 0 := by
  ext j
  by_cases h : y = x <;> simp [siteVector_apply, siteEmbed, h]

theorem spinChartProject_normal_translate (e : Sph n) (x y : X)
    (z : X × Fin n → ℝ) (t : ℝ) :
    spinChartProject e (z + t • siteEmbed x (e : Amb n)) y = spinChartProject e z y := by
  apply Subtype.ext
  have he (w : X × Fin n → ℝ) :
      (spinChartProject e w y : Amb n) = ambientProj e (siteVector y w) := by
    rw [ambientProj_apply]
    change spinProj e (WithLp.toLp 2 fun j => w (y,j)) = _
    congr 1
    ext j
    exact (siteVector_apply y w j).symm
  rw [he,he,map_add,map_smul,map_add,map_smul,siteVector_embed]
  by_cases h : y = x <;> simp [h,ambientProj_pole]

theorem chart_potential_normal_translate {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (g : StepGrid) (V : Config ((spinAux L r).Grp 1) n) (x : (spinAux L r).Grp 0)
    (z : (spinAux L r).Grp 0 × Fin n → ℝ) (t : ℝ) :
    D.potential g V (z + t • siteEmbed x (SpinAuxiliary.pole V : Amb n)) =
      D.potential g V z := by
  have hr : spinChartReadAmbient (SpinAuxiliary.pole V) (spinNoise D.b) D.σ
      (z + t • siteEmbed x (SpinAuxiliary.pole V : Amb n)) =
      spinChartReadAmbient (SpinAuxiliary.pole V) (spinNoise D.b) D.σ z := by
    funext y
    simp only [spinChartReadAmbient, spinChartProject_normal_translate]
  simp only [SpinAuxiliary.potential, spinChartPotentialAmbient, hr,
    spinChartProject_normal_translate]

omit [DecidableEq X] in
theorem read_normal_translate (e : Sph n) (g σ : ℝ) (x : X)
    (z : X × Fin n → ℝ) (t : ℝ) [DecidableEq X] :
    spinChartReadAmbient e g σ (z + t • siteEmbed x (e : Amb n)) =
      spinChartReadAmbient e g σ z := by
  funext y
  simp only [spinChartReadAmbient, spinChartProject_normal_translate]

/-- A score of a differentiable normal-translation invariant scalar is tangent. -/
theorem normal_invariant_score (e : Sph n) (W : (X × Fin n → ℝ) → ℝ)
    (hW : Differentiable ℝ W)
    (h : ∀ x z (t : ℝ), W (z + t • siteEmbed x (e : Amb n)) = W z)
    (z : X × Fin n → ℝ) (x : X) :
    inner ℝ (e : Amb n) (siteVector x (fun i => coordDeriv i W z)) = 0 := by
  let a := siteEmbed x (e : Amb n)
  have ha : HasDerivAt (fun t : ℝ => z + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z
  have hd := (hW (z + (0 : ℝ) • a)).hasFDerivAt.comp_hasDerivAt 0 ha
  simp only [zero_smul, add_zero] at hd
  change HasDerivAt (fun t => W (z + t • a)) _ 0 at hd
  simp_rw [show ∀ t : ℝ, W (z + t • a) = W z from h x z] at hd
  have hzero := hd.unique (hasDerivAt_const (0 : ℝ) (W z))
  rw [GaussianInverse.fderiv_eq_coord_sum, Fintype.sum_prod_type] at hzero
  rw [PiLp.inner_apply]
  rw [← hzero]
  rw [Finset.sum_eq_single x]
  · simp [RCLike.inner_apply, siteVector_apply, a, siteEmbed]
  · intro y _ hy
    simp [a, siteEmbed, hy]
  · simp

/-- Centering the auxiliary quadratic adds only an output-dependent constant. -/
theorem chart_quadratic_centered {I : Type} [Fintype I]
    (H : Matrix I I ℝ) (hH : Hᵀ = H) (m z : I → ℝ) :
    spinChartQuadratic H (H *ᵥ m) z =
      ((z - m) ⬝ᵥ (H *ᵥ (z - m))) / 2 - (m ⬝ᵥ (H *ᵥ m)) / 2 := by
  have he : m ⬝ᵥ (H *ᵥ z) = z ⬝ᵥ (H *ᵥ m) := by
    rw [← dotProduct_transpose_mulVec H z m, hH, dotProduct_comm]
  have hq : (∑ i, ∑ j, z i * H i j * z j) = z ⬝ᵥ (H *ᵥ z) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [spinChartQuadratic, hq, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
    sub_dotProduct, he]
  change _ / 2 - z ⬝ᵥ (H *ᵥ m) = _
  ring

omit [DecidableEq X] in
theorem projected_coords_fixed (e : Sph n) (z : X × Fin n → ℝ)
    (hz : ∀ x, inner ℝ (e : Amb n) (siteVector x z) = 0) :
    projectedCoords e z = z := by
  funext ⟨x,j⟩
  rw [projected_coords_apply, hz, zero_mul, sub_zero]

omit [DecidableEq X] in
/-- On the inner region the clipped and ordinary projected coordinates agree
in a neighbourhood, including their derivatives. -/
theorem clipped_coords_eventually (e : Sph n) (σ : ℝ) (hσ : 0 < σ)
    (z : X × Fin n → ℝ) (hz : ∀ x, ‖siteVector x z‖ < σ ^ 20) :
    (fun w i => ((spinChartClip σ (spinChartProject e w i.1) : SpinTangent e) :
      Amb n) i.2) =ᶠ[𝓝 z] fun w => projectedCoords e w := by
  have hn : ∀ᶠ w in 𝓝 z, ∀ x, ‖siteVector x w‖ < σ ^ 20 := by
    apply Filter.eventually_all.mpr
    intro x
    exact (siteVector x).continuous.norm.continuousAt.eventually_lt
      continuousAt_const (hz x)
  filter_upwards [hn] with w hw
  funext ⟨x,j⟩
  have he : (spinChartProject e w x : Amb n) = ambientProj e (siteVector x w) := by
    rw [ambientProj_apply]
    change spinProj e (WithLp.toLp 2 fun k => w (x,k)) = _
    congr 1
    ext k
    exact (siteVector_apply x w k).symm
  have hc : ‖spinChartProject e w x‖ ≤ ‖siteVector x w‖ := by
    change ‖(spinChartProject e w x : Amb n)‖ ≤ _
    rw [he]
    exact SpinOutput.project_norm_le e _
  change (spinChartClip σ (spinChartProject e w x) : Amb n) j = _
  rw [(SpinOutput.clip_properties e hσ).2.2 _ (hc.trans (hw x).le), he]
  rw [projected_coords_apply, ambientProj_apply]
  simp [spinProj, siteVector_apply]

/-- The clipped quadratic carries precisely the Gaussian score at a tangent
coordinate vector inside the clipping plateau. -/
theorem clipped_quadratic_score (e : Sph n) (σ : ℝ) (hσ : 0 < σ)
    (H : Matrix (X × Fin n) (X × Fin n) ℝ) (hH : Hᵀ = H)
    (m z : X × Fin n → ℝ)
    (hz : ∀ x, inner ℝ (e : Amb n) (siteVector x z) = 0)
    (hsize : ∀ x, ‖siteVector x z‖ < σ ^ 20)
    (ht : ∀ x, inner ℝ (e : Amb n) (siteVector x (H *ᵥ (z - m))) = 0)
    (i : X × Fin n) :
    coordDeriv i (fun w => spinChartQuadratic H (H *ᵥ m)
      (fun k => (spinChartClip σ (spinChartProject e w k.1) : Amb n) k.2)) z =
      (H *ᵥ (z - m)) i := by
  let Q := fun w => spinChartQuadratic H (H *ᵥ m) w
  have he : (fun w => Q (fun k => (spinChartClip σ
      (spinChartProject e w k.1) : Amb n) k.2)) =ᶠ[𝓝 z] Q ∘ projectedCoords e :=
    (clipped_coords_eventually e σ hσ z hsize).fun_comp Q
  have hQ : Differentiable ℝ Q := by
    unfold Q spinChartQuadratic
    fun_prop
  have hgrad (i : X × Fin n) : coordDeriv i Q z = (H *ᵥ (z - m)) i := by
    unfold Q
    simp_rw [chart_quadratic_centered H hH m]
    rw [coordDeriv, fderiv_sub_const]
    exact quadratic_coordDeriv H hH m z i
  change coordDeriv i (fun w => Q _) z = _
  rw [coordDeriv, he.fderiv_eq, fderiv_comp z (hQ _)
    (projectedCoords e).differentiableAt, projected_coords_fixed e z hz,
    (projectedCoords e).fderiv, ContinuousLinearMap.comp_apply,
    GaussianInverse.fderiv_eq_coord_sum]
  simp_rw [hgrad]
  rw [projected_score_pairing e _ ht]
  simp [Pi.single_apply]
  
theorem auxiliary_quadratic_source {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (hD : D.ops.IsExact ((spinAux L r).per 0).step ((spinAux L r).per 1).step D.c₀)
    (V : Config ((spinAux L r).Grp 1) n) :
    spinCovCoords n (D.ops.gram ((spinAux L r).per 0).step D.c₀) *ᵥ D.mean V =
      fun i => ∑ y, D.ops.avg y i.1 * D.coords V y i.2 := by
  let P := spinCovCoords n D.ops.cov
  let H := spinCovCoords n (D.ops.gram ((spinAux L r).per 0).step D.c₀)
  have hP := SpinOutput.covariance_coords_posDef (SpinOutput.covariance_posDef hD) n
  have hH : P⁻¹ = H := cov_gram_coords_inverse D hD
  have hmul : H * P = 1 := by
    rw [← hH, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)]
  rw [SpinOutput.auxiliary_mean_eq D hD]
  change H *ᵥ (P *ᵥ _) = _
  rw [mulVec_mulVec, hmul, one_mulVec]
  funext ⟨x,j⟩
  exact SpinOutput.sourceMatrix_mulVec n D.ops.avg _ x j

/-- The chart density score agrees with the Gaussian plus the perturbation
on the support of the transfer cutoff. -/
theorem auxiliary_score_eq {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (g : StepGrid) (V : Config ((spinAux L r).Grp 1) n)
    (hD : D.ops.IsExact ((spinAux L r).per 0).step ((spinAux L r).per 1).step D.c₀)
    (hσ : 0 < D.σ)
    (A Q : ((spinAux L r).Grp 0 × Fin n → ℝ) → ℝ)
    (hA : Differentiable ℝ A) (hQ : Differentiable ℝ Q)
    (he : ∀ z, D.potential g V z = A z - Q z)
    (hQeq : ∀ z, Q z = spinChartQuadratic
      (spinCovCoords n (D.ops.gram ((spinAux L r).per 0).step D.c₀))
      (fun i => ∑ y, D.ops.avg y i.1 * D.coords V y i.2)
      (fun k => (spinChartClip D.σ (spinChartProject (SpinAuxiliary.pole V) z k.1) :
        Amb n) k.2))
    (z : (spinAux L r).Grp 0 × Fin n → ℝ)
    (hz : ∀ x, inner ℝ (SpinAuxiliary.pole V : Amb n) (siteVector x z) = 0)
    (hsize : ∀ x, ‖siteVector x z‖ < D.σ ^ 20)
    (i : (spinAux L r).Grp 0 × Fin n) :
    coordDeriv i A z =
      gaussianScore (D.mean V) (spinCovCoords n D.ops.cov) z i +
        coordDeriv i (D.potential g V) z := by
  let H := spinCovCoords n (D.ops.gram ((spinAux L r).per 0).step D.c₀)
  have hP := SpinOutput.covariance_coords_posDef (SpinOutput.covariance_posDef hD) n
  have hH : (spinCovCoords n D.ops.cov)⁻¹ = H := cov_gram_coords_inverse D hD
  have hHs : Hᵀ = H := by
    rw [← hH]
    simpa using hP.inv.isHermitian.eq
  have ht : ∀ x, inner ℝ (SpinAuxiliary.pole V : Amb n)
      (siteVector x (H *ᵥ (z - D.mean V))) = 0 :=
    covariance_tangent _ _ _ (coords_sub_tangent _ _ _ hz (auxiliary_mean_tangent D V))
  have hQ' : coordDeriv i Q z = (H *ᵥ (z - D.mean V)) i := by
    rw [funext hQeq, ← auxiliary_quadratic_source D hD V]
    exact clipped_quadratic_score _ _ hσ H hHs _ _ hz hsize ht i
  rw [funext he]
  simp only [coordDeriv, fderiv_fun_sub (hA z) (hQ z), _root_.sub_apply]
  change coordDeriv i A z = gaussianScore _ _ z i +
    (coordDeriv i A z - coordDeriv i Q z)
  rw [hQ', gaussianScore, hH]
  ring

end

end SigmaModel.SpinDivergence
