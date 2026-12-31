module

public import SigmaModel.Proofs.Euclid.Gibbs.IBP
public import SigmaModel.Proofs.Euclid.Gibbs.Normalize
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets

/-!
# GradResponseFormula: integration by parts for a sitewise rotation field
A field `z ↦ (A_x z_x)_x` with skew `A_x` has no divergence, so in a Gibbs measure its pairing
with the gradient of the potential, tested against `f`, is the pairing with the gradient of `f`.
This changes the frame gauge in the covariance identity for the derivative of the regular
average (P2:L3141–3145). General lemmas, without hypotheses of the gradient part.
-/

public section

open MeasureTheory

namespace SigmaModel.GradResponseFormula

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- The coordinates of one site, as a continuous linear map. -/
@[expose] noncomputable def siteCLM (x : ι) : EuclidCoords ι d →L[ℝ] Amb d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (x, k))

omit [Fintype ι] [DecidableEq ι] in
theorem siteCLM_apply (x : ι) (z : EuclidCoords ι d) : siteCLM x z = euclidSite z x := rfl

/-- The sitewise linear vector field `z ↦ (A_x z_x)_x`. -/
@[expose] noncomputable def rotField (A : ι → Amb d →L[ℝ] Amb d) :
    EuclidCoords ι d →L[ℝ] EuclidCoords ι d :=
  ContinuousLinearMap.pi fun c =>
    (PiLp.proj 2 (fun _ : Fin d => ℝ) c.2).comp ((A c.1).comp (siteCLM c.1))

omit [Fintype ι] [DecidableEq ι] in
theorem rotField_apply (A : ι → Amb d →L[ℝ] Amb d) (z : EuclidCoords ι d) (c : EuclidCoord ι d) :
    rotField A z c = A c.1 (euclidSite z c.1) c.2 := rfl

omit [Fintype ι] in
private theorem rotField_diag {A : ι → Amb d →L[ℝ] Amb d}
    (hA : ∀ x u v, inner ℝ (A x u) v = -inner ℝ u (A x v)) (c : EuclidCoord ι d) :
    rotField A (Pi.single c 1) c = 0 := by
  have hs : euclidSite (Pi.single c (1 : ℝ) : EuclidCoords ι d) c.1 =
      EuclideanSpace.single c.2 1 := by
    refine PiLp.ext fun k => ?_
    change (Pi.single c (1 : ℝ) : EuclidCoords ι d) (c.1, k) = _
    rw [PiLp.single_apply, Pi.single_apply]
    exact if_congr ⟨fun h => congrArg Prod.snd h, fun h => by rw [h]⟩ rfl rfl
  have h := hA c.1 (EuclideanSpace.single c.2 1) (EuclideanSpace.single c.2 1)
  rw [real_inner_comm] at h
  have h0 : inner ℝ (EuclideanSpace.single c.2 (1 : ℝ))
      (A c.1 (EuclideanSpace.single c.2 1)) = 0 := by linarith
  rw [EuclideanSpace.inner_single_left, map_one, one_mul] at h0
  rw [rotField_apply, hs, h0]

/-- A continuous linear function has polynomial jets. -/
theorem jets_clm {κ : Type*} [Fintype κ] [DecidableEq κ] (L : (κ → ℝ) →L[ℝ] ℝ) :
    Bg.HasPolynomialJets (fun z => L z) := by
  have he : (fun z => L z) =
      ∑ a : κ, (fun _ : κ → ℝ => L (Pi.single a 1)) * fun z => z a := by
    funext z
    rw [Finset.sum_apply]
    conv_lhs => rw [pi_eq_sum_univ' z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [he]
  exact Bg.Homotopy.jets_sum _ fun a _ =>
    Bg.Homotopy.jets_mul (Bg.Homotopy.jets_const _) (Bg.Homotopy.jets_proj a)

theorem jets_rot (A : ι → Amb d →L[ℝ] Amb d) (c : EuclidCoord ι d) :
    Bg.HasPolynomialJets (fun z => rotField A z c) :=
  jets_clm ((ContinuousLinearMap.proj c).comp (rotField A))

/-- The pairing of a gradient with the rotation field has polynomial jets. -/
theorem jets_grad_rot (A : ι → Amb d →L[ℝ] Amb d) {f : EuclidCoords ι d → ℝ}
    (hf : Bg.HasPolynomialJets f) :
    Bg.HasPolynomialJets (fun z => ∑ c, euclidGrad f z c * rotField A z c) := by
  have he : (fun z => ∑ c, euclidGrad f z c * rotField A z c) =
      ∑ c, (Bg.coordDeriv c f) * fun z => rotField A z c := by
    funext z
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact Bg.Homotopy.jets_sum _ fun c _ =>
    Bg.Homotopy.jets_mul (Bg.Homotopy.jets_coordDeriv hf c) (jets_rot A c)

theorem integrable_of_jets {γ b : ℝ} {W f : EuclidCoords ι d → ℝ} (hb : 0 < b)
    (hW : EuclidPotential W γ) (hf : Bg.HasPolynomialJets f) :
    Integrable f (euclidLaw b W) := by
  have h := (EuclidNormalize.proof d γ b W hb hW).2.2.2 f hf 1
  rw [ENNReal.coe_one, memLp_one_iff_integrable] at h
  exact h

/-- Integration by parts for the rotation field, which has no divergence. -/
theorem integral_grad_rot {γ b : ℝ} {W f : EuclidCoords ι d → ℝ} (hb : 0 < b)
    (hW : EuclidPotential W γ) (hf : Bg.HasPolynomialJets f)
    {A : ι → Amb d →L[ℝ] Amb d} (hA : ∀ x u v, inner ℝ (A x u) v = -inner ℝ u (A x v)) :
    b * ∫ z, f z * (∑ c, euclidGrad W z c * rotField A z c) ∂euclidLaw b W =
      ∫ z, ∑ c, euclidGrad f z c * rotField A z c ∂euclidLaw b W := by
  have hWj : Bg.HasPolynomialJets W := hW.2.1
  have hh (c : EuclidCoord ι d) :
      Bg.HasPolynomialJets (f * fun z => rotField A z c) :=
    Bg.Homotopy.jets_mul hf (jets_rot A c)
  have hterm (c : EuclidCoord ι d) :
      b * ∫ z, f z * (euclidGrad W z c * rotField A z c) ∂euclidLaw b W =
        ∫ z, euclidGrad f z c * rotField A z c ∂euclidLaw b W := by
    have h := (EuclidIBP.proof d γ b W _ hb hW (hh c) c).2.2
    have h1 (z : EuclidCoords ι d) :
        Bg.coordDeriv c (f * fun z => rotField A z c) z =
          euclidGrad f z c * rotField A z c := by
      have hd : DifferentiableAt ℝ f z := hf.1.differentiable (by simp) z
      have hL : HasFDerivAt (fun z => rotField A z c)
          ((ContinuousLinearMap.proj c).comp (rotField A)) z :=
        ((ContinuousLinearMap.proj c).comp (rotField A)).hasFDerivAt
      have hm := hd.hasFDerivAt.mul hL
      rw [Bg.coordDeriv, hm.fderiv]
      change f z * rotField A (Pi.single c 1) c + rotField A z c * fderiv ℝ f z (Pi.single c 1) = _
      rw [rotField_diag hA, mul_zero, zero_add, mul_comm]
      rfl
    rw [show (fun z => Bg.coordDeriv c (f * fun z => rotField A z c) z) =
      fun z => euclidGrad f z c * rotField A z c from funext h1] at h
    rw [h]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    change f z * (euclidGrad W z c * rotField A z c) = f z * rotField A z c * euclidGrad W z c
    ring
  have hi1 (c : EuclidCoord ι d) :
      Integrable (fun z => f z * (euclidGrad W z c * rotField A z c)) (euclidLaw b W) :=
    integrable_of_jets hb hW
      (Bg.Homotopy.jets_mul hf
        (Bg.Homotopy.jets_mul (Bg.Homotopy.jets_coordDeriv hWj c) (jets_rot A c)))
  have hi2 (c : EuclidCoord ι d) :
      Integrable (fun z => euclidGrad f z c * rotField A z c) (euclidLaw b W) :=
    integrable_of_jets hb hW
      (Bg.Homotopy.jets_mul (Bg.Homotopy.jets_coordDeriv hf c) (jets_rot A c))
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun c _ => hi1 c, integral_finsetSum _ fun c _ => hi2 c,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => hterm c

/-- The covariance of a test with the change of the potential under the rotation field. -/
theorem cov_grad_rot {γ b : ℝ} {W f : EuclidCoords ι d → ℝ} (hb : 0 < b)
    (hW : EuclidPotential W γ) (hf : Bg.HasPolynomialJets f)
    {A : ι → Amb d →L[ℝ] Amb d} (hA : ∀ x u v, inner ℝ (A x u) v = -inner ℝ u (A x v)) :
    b * euclidCov (euclidLaw b W) (fun z => ∑ c, euclidGrad W z c * rotField A z c) f =
      ∫ z, ∑ c, euclidGrad f z c * rotField A z c ∂euclidLaw b W := by
  have h0 := integral_grad_rot hb hW (Bg.Homotopy.jets_const 1) hA
  have hz : (∫ z, ∑ c, euclidGrad (fun _ : EuclidCoords ι d => (1 : ℝ)) z c * rotField A z c
      ∂euclidLaw b W) = 0 := by
    have : ∀ z : EuclidCoords ι d, ∑ c, euclidGrad (fun _ : EuclidCoords ι d => (1 : ℝ)) z c *
        rotField A z c = 0 := by
      intro z
      refine Finset.sum_eq_zero fun c _ => ?_
      have : euclidGrad (fun _ : EuclidCoords ι d => (1 : ℝ)) z c = 0 := by
        simp [euclidGrad, Bg.coordDeriv]
      rw [this, zero_mul]
    simp [this]
  simp only [one_mul, hz] at h0
  have h1 := integral_grad_rot hb hW hf hA
  have hc : (∫ z, (∑ c, euclidGrad W z c * rotField A z c) * f z ∂euclidLaw b W) =
      ∫ z, f z * (∑ c, euclidGrad W z c * rotField A z c) ∂euclidLaw b W :=
    integral_congr_ae (Filter.Eventually.of_forall fun z => mul_comm _ _)
  rw [euclidCov, hc, mul_sub, h1, ← mul_assoc, h0, zero_mul, sub_zero]

end SigmaModel.GradResponseFormula
