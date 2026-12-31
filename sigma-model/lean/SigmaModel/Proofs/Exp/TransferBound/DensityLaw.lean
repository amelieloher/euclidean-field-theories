module

public import SigmaModel.Proofs.Exp.TransferBound.Marginal
public import SigmaModel.Proofs.Bg.Gauss.Measure.Density
public import SigmaModel.Proofs.Bg.Gauss.Measure.Quadratic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Ambient Gaussian density and reference volume for DensityTransferBound (L1509–L1514)
-/

public section

namespace SigmaModel.DensityTransferBound

open Matrix MeasureTheory GaussianCoordinates Bg
open scoped Matrix ENNReal
noncomputable section

variable {ι : Type} [Fintype ι] {n : ℕ}

private theorem curry_preserves_volume {α β : Type} [Fintype α] [Fintype β] :
    MeasurePreserving (MeasurableEquiv.curry α β ℝ) volume volume := by
  let e := MeasurableEquiv.curry α β ℝ
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable,
    (Measure.pi_eq (μ := fun _ : α × β => volume) fun s _ => ?_).symm⟩
  rw [e.symm.map_apply]
  have he : e.symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : α => Set.univ.pi (fun j : β => s (i, j))) := by
    ext f
    simp [e, Prod.forall]
  rw [he]
  change Measure.pi (fun _ : α => volume) _ = _
  rw [Measure.pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

/-- Product coordinate flattening preserves the ordinary Lebesgue measures. -/
theorem unflatten_preserves_volume :
    MeasurePreserving (unflatten (ι := ι) (n := n)) volume volume := by
  let e := (MeasurableEquiv.curry ι (Fin n) ℝ).trans
    (MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.toLp 2 (Fin n → ℝ))
  have h : MeasurePreserving e :=
    (curry_preserves_volume (α := ι) (β := Fin n)).trans
      (volume_preserving_pi fun _ => PiLp.volume_preserving_toLp _)
  exact h

/-- The normalizing constant that is independent of the moving covariance. -/
def gaussianScale (d : ℕ) (g : ℝ) : ℝ :=
  (√((g ^ 2) ^ d) * (2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹

theorem gaussianScale_pos (d : ℕ) {g : ℝ} (hg : 0 < g) : 0 < gaussianScale d g := by
  unfold gaussianScale
  positivity

variable [DecidableEq ι]

private theorem scaled_cov_inverse {A : Matrix ι ι ℝ} (hA : A.PosDef) {g : ℝ} (hg : 0 < g) :
    ((g ^ 2) • A)⁻¹ = (g ^ 2)⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 2 hg.ne'), one_smul]

/-- The Lebesgue density separates its constant scale from the normalized log density. -/
theorem scaled_gaussian_density (G : Matrix ι ι ℝ) (hG : G.PosDef) (m : ι → ℝ)
    (g : ℝ) (hg : 0 < g) :
    gaussianCoords m ((g ^ 2) • G) = volume.withDensity (fun v =>
      let y := g⁻¹ • (v - m)
      ENNReal.ofReal (gaussianScale (Fintype.card ι) g *
        Real.exp (-(1 / 2 : ℝ) * (Real.log G.det + y ⬝ᵥ (G⁻¹ *ᵥ y))))) := by
  rw [GaussianDensity.proof m _ (hG.smul (pow_pos hg 2))]
  congr 1
  funext v
  dsimp only
  rw [Matrix.det_smul, Real.sqrt_mul (by positivity), scaled_cov_inverse hG hg,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have he : Real.exp (-(1 / 2 : ℝ) * Real.log G.det) = (√G.det)⁻¹ := by
    rw [mul_comm, ← Real.rpow_def_of_pos hG.det_pos, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hG.det_pos.le]
  have hq : (g ^ 2)⁻¹ = g⁻¹ * g⁻¹ := by rw [← mul_inv, pow_two]
  rw [hq]
  rw [mul_add, Real.exp_add, he]
  unfold gaussianScale
  congr 1
  ring_nf


/-- An added radial Gaussian leaves the law of tangent coordinates invariant. -/
theorem augmented_projection_law (P S : Matrix ι ι ℝ)
    (hP : P.IsHermitian) (hPP : P * P = P) (hS : S.PosSemidef)
    (m : ι → ℝ) (g : ℝ) :
    let G := P * S * P + (1 - P)
    (gaussianCoords m ((g ^ 2) • G)).map (fun v => P *ᵥ v) =
      (gaussianCoords m ((g ^ 2) • S)).map (fun v => P *ᵥ v) := by
  intro G
  have hP' : Pᵀ = P := by simpa only [conjTranspose_eq_transpose_of_trivial] using hP.eq
  have hQ : (1 - P : Matrix ι ι ℝ).PosSemidef := by
    let Q := (1 : Matrix ι ι ℝ) - P
    have hQQ : Q * Qᵀ = Q := by
      unfold Q
      simp only [Matrix.transpose_sub, Matrix.transpose_one, hP', Matrix.mul_sub,
        Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hPP]
      abel
    change Q.PosSemidef
    rw [← hQQ]
    exact Matrix.posSemidef_self_mul_conjTranspose Q
  have hG : G.PosSemidef := by
    have h := hS.mul_mul_conjTranspose_same P
    rw [conjTranspose_eq_transpose_of_trivial, hP'] at h
    exact h.add hQ
  have hl := affine_gaussian_coords m (0 : ι → ℝ) _ (hG.smul (sq_nonneg g)) P
  have hr := affine_gaussian_coords m (0 : ι → ℝ) _ (hS.smul (sq_nonneg g)) P
  simp only [zero_add] at hl hr
  rw [hl, hr, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hP']
  have he : P * G * P = P * S * P := by
    unfold G
    have hQ' : P * (1 - P) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
    rw [Matrix.mul_add, hQ', add_zero, ← Matrix.mul_assoc P (P * S) P,
      ← Matrix.mul_assoc P P S, hPP, Matrix.mul_assoc (P * S), hPP]
  rw [he]


/-- A wide Gaussian in the product sup norm is integrable for every positive rate. -/
theorem integrable_ambient_gauss (a : ℝ) (ha : 0 < a) :
    Integrable (fun v : ι → Amb n => Real.exp (-a * ‖v‖ ^ 2)) := by
  classical
  let d : ℝ := max 1 (Fintype.card (AmbientIndex ι n))
  have hd : 0 < d := by dsimp [d]; positivity
  let A : Matrix (AmbientIndex ι n) (AmbientIndex ι n) ℝ := (2 * a / d) • 1
  have hA : A.PosDef := Matrix.PosDef.one.smul (by dsimp [d]; positivity)
  have hi := (GaussianQuadraticIntegral.proof A 0 hA).1
  have hi' : Integrable (fun v : AmbientIndex ι n → ℝ =>
      Real.exp (-(a / d) * ∑ i, v i ^ 2)) := by
    refine hi.congr (Filter.Eventually.of_forall fun v => ?_)
    change Real.exp (-(v ⬝ᵥ (A *ᵥ v)) / 2 + 0 ⬝ᵥ v) = _
    congr 1
    rw [show A = (2 * a / d) • 1 by rfl, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul,
      zero_dotProduct, add_zero]
    simp only [dotProduct, pow_two]
    ring
  have hmap : MeasurePreserving (unflatten (ι := ι) (n := n)) volume volume :=
    unflatten_preserves_volume
  have hf : Continuous (fun v : ι → Amb n => Real.exp (-a * ‖v‖ ^ 2)) := by fun_prop
  rw [← hmap.map_eq]
  apply (integrable_map_measure hf.measurable.aestronglyMeasurable hmap.measurable.aemeasurable).mpr
  refine hi'.mono' (hf.measurable.comp hmap.measurable).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun v => ?_
  rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have hcoord (p : AmbientIndex ι n) : |v p| ≤ ‖unflatten v‖ := by
    have h := norm_inner_le_norm (𝕜 := ℝ)
      (EuclideanSpace.single p.2 (1 : ℝ) : Amb n) (unflatten v p.1)
    rw [EuclideanSpace.inner_single_left] at h
    have h' : |v p| ≤ ‖unflatten v p.1‖ := by
      simpa [unflatten, PiLp.norm_single, Real.norm_eq_abs] using h
    exact h'.trans (norm_le_pi_norm _ _)
  have hsum : (∑ p, v p ^ 2) ≤ d * ‖unflatten v‖ ^ 2 := calc
    _ ≤ ∑ _ : AmbientIndex ι n, ‖unflatten v‖ ^ 2 :=
      Finset.sum_le_sum fun p _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord p) _
    _ = Fintype.card (AmbientIndex ι n) * ‖unflatten v‖ ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left hsum (div_nonneg ha.le hd.le)
  have he : a / d * (d * ‖unflatten v‖ ^ 2) = a * ‖unflatten v‖ ^ 2 := by
    field_simp
  rw [he] at h
  linarith


/-- A positive definite inverse has a quadratic lower bound from an entry bound
on the covariance. The dimension factor is allowed in the qualitative domination. -/
theorem inverse_quadratic_lower (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (K : ℝ) (hK : 0 < K) (hEntry : ∀ i j, |A i j| ≤ K) (w : ι → ℝ) :
    (K * (1 + Fintype.card ι : ℝ))⁻¹ * ∑ i, w i ^ 2 ≤ w ⬝ᵥ (A⁻¹ *ᵥ w) := by
  let d := K * (1 + Fintype.card ι : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hupper : w ⬝ᵥ (A *ᵥ w) ≤ d * ∑ i, w i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    calc
      _ ≤ ∑ i : ι, ∑ j : ι, K * (w i ^ 2 + w j ^ 2) / 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hprod : w i * (A i j * w j) ≤ K * (|w i| * |w j|) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul]
          calc
            _ ≤ |w i| * (K * |w j|) := by gcongr; exact hEntry i j
            _ = _ := by ring
        refine hprod.trans ?_
        have hsq : 2 * (|w i| * |w j|) ≤ w i ^ 2 + w j ^ 2 := by
          nlinarith [sq_nonneg (|w i| - |w j|), sq_abs (w i), sq_abs (w j)]
        nlinarith [mul_le_mul_of_nonneg_left hsq hK.le]
      _ = K * Fintype.card ι * ∑ i, w i ^ 2 := by
        simp only [mul_add, add_div, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      _ ≤ _ := by
        have hsum : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rw [← Finset.mul_sum]
        dsimp [d]
        nlinarith [mul_nonneg hK.le hsum]
  let u := A⁻¹ *ᵥ w
  have hAu : A *ᵥ u = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit), Matrix.one_mulVec]
  have hsym : Aᵀ = A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hcross : u ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ w := by
    rw [← hsym, dotProduct_transpose_mulVec, hAu]
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 (u - d⁻¹ • w)
  simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hAu, hcross] at h
  rw [dotProduct_comm u w] at h
  have hnorm : w ⬝ᵥ w = ∑ i, w i ^ 2 := by simp [dotProduct, pow_two]
  rw [hnorm] at h
  have hh := mul_le_mul_of_nonneg_left hupper (sq_nonneg d⁻¹)
  have hcancel : d⁻¹ ^ 2 * (d * ∑ i, w i ^ 2) = d⁻¹ * ∑ i, w i ^ 2 := by field_simp
  rw [hcancel] at hh
  change d⁻¹ * ∑ i, w i ^ 2 ≤ w ⬝ᵥ u
  nlinarith only [h, hh]

end

end SigmaModel.DensityTransferBound

