module

public import SigmaModel.Proofs.Exp.TransferBound.MovingLaw
public import SigmaModel.Proofs.Exp.TransferBound.Marginal
public import SigmaModel.Proofs.Exp.TransferBound.DensityLaw

/-! `mixed_gaussian_integral` for test functions which also read the coordinates of the Gaussian
field at the sites which are not held. -/

public section

namespace SigmaModel.DensityTransferBound

open GaussianCoordinates MeasureTheory Matrix Bg

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem mixed_gaussian_integral_coords {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    (T : ι → Sph n) (S : Finset ι) (R : ι → Amb n ≃ₗᵢ[ℝ] Amb n) (m : ι → Amb n)
    (g : ℝ) (hg : 0 < g) (C : Matrix ι ι ℝ) (hC : C.PosDef)
    (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hcl : (C - γ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hR : ∀ i ∈ S, ‖R i (T i : Amb n) - T i‖ < 1 / 8)
    (Φ : Config ι n → (ι → Amb n) → W) (hΦ : Measurable (Function.uncurry Φ))
    (hinv : ∀ q w w', (∀ i ∉ S, tangL (T i : Amb n) (w i) = tangL (T i : Amb n) (w' i)) →
      Φ q w = Φ q w')
    (hcap : ∀ q w, Φ q w ≠ 0 → ∀ i ∈ S, ‖(q i : Amb n) - R i (T i : Amb n)‖ ≤ 1 / 8) :
    (∫ Z, Φ (movedSample T R m g Z) (fun i => (R i).symm (m i + g • unflatten Z i))
      ∂Bg.gaussianCoords 0 (componentwise n C)) =
      gaussianScale (Fintype.card (AmbientIndex ι n)) g •
        ∫ v in transportDomain T S,
          (Real.exp (movingExponent T S R m g C v) *
            |(fderiv ℝ (transportField T S R) v).det|) • Φ (heldRead T S R v) v := by
  let α := AmbientIndex ι n
  let M := inverseRotationMatrix R
  let P := projectionMatrix T
  let C' := inverseRotationCov R C
  let G := extendedCov T R C
  let b := flatten (frameMean R m)
  let F : (ι → Amb n) → W := fun w => Φ (rotateRead T R w) w
  let f : (α → ℝ) → W := fun z => F (unflatten z)
  let L : (α → ℝ) → α → ℝ := fun z => b + (g • M) *ᵥ z
  have hF : Measurable F := hΦ.comp ((rotateRead_measurable T R).prodMk measurable_id)
  have hf : Measurable f := hF.comp unflatten_preserves_volume.measurable
  have hC' : C'.PosSemidef :=
    by simpa only [C', inverseRotationCov, M, conjTranspose_eq_transpose_of_trivial] using
      (componentwise_posDef (n := n) hC).posSemidef.mul_mul_conjTranspose_same M
  have hL : Measurable L := by unfold L Matrix.mulVec dotProduct; fun_prop
  have hmap := affine_gaussian_coords 0 b (componentwise n C)
    (componentwise_posDef (n := n) hC).posSemidef (g • M)
  simp only [Matrix.mulVec_zero, add_zero, Matrix.transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← pow_two] at hmap
  have hraw (z : α → ℝ) : (fun i => (R i).symm (m i + g • unflatten z i)) = unflatten (L z) := by
    have h : L z = flatten (fun i => (R i).symm (m i + g • unflatten z i)) := by
      unfold L
      rw [Matrix.smul_mulVec]
      conv_lhs => rw [← flatten_unflatten z]
      unfold M inverseRotationMatrix
      rw [siteMatrix_action]
      funext p
      simp only [b, flatten, unflatten, frameMean, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
      rfl
    rw [h, unflatten_flatten]
  have he (z : α → ℝ) :
      Φ (movedSample T R m g z) (fun i => (R i).symm (m i + g • unflatten z i)) = f (L z) := by
    rw [hraw, movedSample_raw]
  have hproj (z : α → ℝ) : f (P *ᵥ z) = f z := by
    unfold f F P
    rw [rotateRead_projection]
    refine hinv _ _ _ fun i _ => ?_
    conv_lhs => rw [← flatten_unflatten z, projectionMatrix_action, unflatten_flatten]
    exact tangL_idem (T i) _
  have hP : Measurable (fun z : α → ℝ => P *ᵥ z) := by unfold Matrix.mulVec dotProduct; fun_prop
  have hLaw := augmented_projection_law P C' (projectionMatrix_hermitian T)
    (projectionMatrix_idem T) hC' b g
  dsimp only at hLaw
  have hlaw : (∫ z, f (L z) ∂Bg.gaussianCoords 0 (componentwise n C)) =
      ∫ w, F (unflatten w) ∂Bg.gaussianCoords b ((g ^ 2) • G) := by
    calc
      _ = ∫ z, f z ∂Bg.gaussianCoords b ((g ^ 2) • C') := by
        rw [← integral_map hL.aemeasurable hf.aestronglyMeasurable]
        exact congrArg (fun μ => ∫ z, f z ∂μ) hmap
      _ = ∫ z, f (P *ᵥ z) ∂Bg.gaussianCoords b ((g ^ 2) • C') :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => (hproj z).symm)
      _ = ∫ z, f z ∂(Bg.gaussianCoords b ((g ^ 2) • C')).map (fun z => P *ᵥ z) :=
        (integral_map hP.aemeasurable hf.aestronglyMeasurable).symm
      _ = ∫ z, f (P *ᵥ z) ∂Bg.gaussianCoords b ((g ^ 2) • G) := by
        rw [← hLaw, integral_map hP.aemeasurable hf.aestronglyMeasurable]
        rfl
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall hproj)
  have hG := extendedCov_posDef T R C γ hγ hγ₁ hcl
  rw [integral_congr_ae (Filter.Eventually.of_forall he), hlaw,
    ambient_gaussian_density _ hG (frameMean R m) g hg F hF]
  congr 1
  let E : (ι → Amb n) → ℝ := fun v => Real.exp (-(1 / 2 : ℝ) *
    (Real.log G.det + flatten (fun i => g⁻¹ • (v i - frameMean R m i)) ⬝ᵥ
      (G⁻¹ *ᵥ flatten (fun i => g⁻¹ • (v i - frameMean R m i)))))
  change (∫ v, E v • F v) = _
  have hsupp : Function.support (fun v => E v • F v) ⊆
      transportField T S R '' transportDomain T S := by
    intro v hv
    apply transport_coverage_cap T S R v hR
    have hn : Φ (rotateRead T R v) v ≠ 0 := fun hz => hv (by simp [F, hz])
    exact fun i hi => hcap _ _ hn i hi
  rw [transportField_integral T S R (transport_good T S R hR) _ hsupp]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (transportDomain_open T S).measurableSet] with v hv
  have h : F (transportField T S R v) = Φ (heldRead T S R v) v := by
    change Φ (rotateRead T R (transportField T S R v)) (transportField T S R v) = _
    rw [rotateRead_transport T S R v hv hR]
    exact hinv _ _ _ fun i hi => by simp [transportField, hi]
  change _ • (E (transportField T S R v) • F (transportField T S R v)) = _
  rw [h, smul_smul, mul_comm]
  rfl

end SigmaModel.DensityTransferBound
