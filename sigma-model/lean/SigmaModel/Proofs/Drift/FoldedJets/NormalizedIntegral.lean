module

public import SigmaModel.Proofs.Drift.FoldedJets.ParentGaussian
public import SigmaModel.Proofs.Drift.FoldedJets.NoiseMarginal

/-!
# Scaled conditional integral with the common Gaussian normalization,
L2219–2229.
-/

@[expose] public section

namespace SigmaModel.DriftFoldedJets

open MeasureTheory Filter
open scoped Matrix Kronecker

noncomputable section

variable {X R : Type} [Fintype X] [Fintype R] [DecidableEq X] {n : ℕ}

def sampleScaled (T : X → Sph n) (D : Matrix R X ℝ) (C : Matrix X X ℝ)
    (F : R → Amb n) (Z : X × Fin n → ℝ) :=
  tangentSample T (tangentMean D C T F) 1 Z

def affineNorm (D : Matrix R X ℝ) (F : R → Amb n) (w : X → Amb n) : ℝ :=
  ∑ r, ‖affineField D F w r‖^2

def scaledGaussianWeight (T : X → Sph n) (D : Matrix R X ℝ) (C : Matrix X X ℝ)
    (F : R → Amb n) (g : ℝ) (f : (X → Amb n) → ℝ) (w : X → Amb n) : ℝ :=
  let m := tangentMean D C T F
  if ∀ x, ‖g • w x‖ ≤ 1/2 then
    f (graphAmbient T (g • w)) *
      (∏ x, (Real.sqrt (1 - ‖g • w x‖^2))⁻¹) *
      Real.exp ((affineNorm D F w - affineNorm D F m +
        fieldForm (tangentError D C T) w - fieldForm (tangentError D C T) m)/2) *
      Real.sqrt (1 + C * radialError C T).det
  else 0

omit [DecidableEq X] in
theorem tangent_mean_scale (T : X → Sph n) (D : Matrix R X ℝ) (C : Matrix X X ℝ)
    (F : R → Amb n) (g : ℝ) :
    tangentMean D C T (g • F) = g • tangentMean D C T F := by
  funext x
  unfold tangentMean
  simp_rw [Pi.smul_apply, smul_comm _ g, ← Finset.smul_sum, ← GaussianCoordinates.tang_apply,
    map_smul, smul_neg]
  simp_rw [smul_comm _ g, ← Finset.smul_sum, map_smul]

omit [DecidableEq X] in
theorem affine_norm_scale (D : Matrix R X ℝ) (F : R → Amb n)
    (w : X → Amb n) (g : ℝ) :
    affineNorm D (g • F) (g • w) = g^2 * affineNorm D F w := by
  unfold affineNorm affineField
  simp only [Pi.smul_apply]
  simp_rw [smul_comm _ g, ← Finset.smul_sum, ← smul_add, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]

omit [DecidableEq X] in
theorem field_form_scale (E : X → X → Amb n →L[ℝ] Amb n)
    (w : X → Amb n) (g : ℝ) :
    fieldForm E (g • w) = g^2 * fieldForm E w := by
  unfold fieldForm
  simp only [Pi.smul_apply, map_smul, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← pow_two, ← Finset.mul_sum]

/-- The entire scale-dependent Gaussian factor outside the integral is
independent of the selected graph chart. -/
theorem scaled_gaussian_integral_pos (hn : 0 < n)
    (T : X → Sph n) (D : Matrix R X ℝ) (C : Matrix X X ℝ)
    (F : R → Amb n) (g : ℝ) (f : (X → Amb n) → ℝ)
    (hC : C.PosDef) (hD : (Dᵀ * D).PosDef) (hg : 0 < g)
    (hf : Measurable f) (hb : ∃ B, ∀ q, |f q| ≤ B)
    (hs : ∀ q : Config X n, (∃ x, inner ℝ (T x : Amb n) (q x : Amb n) ≤ 0) →
      f (fun x => (q x : Amb n)) = 0)
    (hcap : ∀ z : TangentFields T, (∃ x, 1/2 < ‖z x‖) →
      f (graphAmbient T (fun x => (z x : Amb n))) = 0) :
    let b := (g^2)⁻¹
    let ν := Bg.gaussianCoords 0 (C ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))
    (∫ q, f (fun x => (q x : Amb n)) ∂productUnif X n) =
      chartJ0 n ^ Fintype.card X *
      ((2*Real.pi/b)^(((n:ℝ)-1)*Fintype.card X/2) *
        C.det^(((n:ℝ)-1)/2) *
        ∫ Z, scaledGaussianWeight T D C F g f (sampleScaled T D C F Z) ∂ν) := by
  intro b ν
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hroot : (√b)⁻¹ = g := by
    dsimp [b]
    rw [Real.sqrt_inv, Real.sqrt_sq hg.le, inv_inv]
  have hsample (Z : X × Fin n → ℝ) :
      tangentSample T (tangentMean D C T (g • F)) (√b)⁻¹ Z =
        g • sampleScaled T D C F Z := by
    rw [hroot, tangent_mean_scale]
    funext x
    simp [sampleScaled, tangentSample, smul_add]
  have h := parent_gaussian_integral hn T D C (g • F) b f hC hD hb0 hf hb hs hcap
  dsimp only at h
  rw [h]
  congr 1
  have hg2 : b * g^2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hg.ne')
  simp_rw [hsample, tangent_mean_scale]
  let a := (2*Real.pi/b)^(((n:ℝ)-1)*Fintype.card X/2) * C.det^(((n:ℝ)-1)/2)
  let c := Real.sqrt (1 + C * radialError C T).det
  let m := tangentMean D C T F
  change a * c * Real.exp (-b * affineNorm D (g • F) (g • m)/2) * _ =
    a * (∫ Z, _ ∂ν)
  rw [affine_norm_scale]
  have hcoef (w : X → Amb n) : b * (fieldForm (tangentError D C T) (g • w) -
      fieldForm (tangentError D C T) (g • m)) / 2 =
        (fieldForm (tangentError D C T) w-fieldForm (tangentError D C T) m)/2 := by
    rw [field_form_scale, field_form_scale, ← mul_sub, ← mul_assoc, hg2, one_mul]
  have hcoef' (Z : X × Fin n → ℝ) :
      b * (fieldForm (tangentError D C T) (g • sampleScaled T D C F Z) -
        fieldForm (tangentError D C T) (g • tangentMean D C T F))/2 =
      (fieldForm (tangentError D C T) (sampleScaled T D C F Z) -
        fieldForm (tangentError D C T) m)/2 := hcoef _
  simp_rw [hcoef']
  rw [show -b * (g^2 * affineNorm D F m)/2 = -affineNorm D F m / 2 by
    rw [← mul_assoc, neg_mul, hg2, neg_one_mul]]
  rw [mul_assoc a, mul_assoc a, mul_assoc c, ← integral_const_mul]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with Z
  let w := sampleScaled T D C F Z
  change c * (Real.exp (-affineNorm D F m / 2) *
    (parentTest T D (g • F) b f (g • w) *
      Real.exp ((fieldForm (tangentError D C T) w -
        fieldForm (tangentError D C T) m)/2))) = scaledGaussianWeight T D C F g f w
  unfold parentTest scaledGaussianWeight
  simp only [Pi.smul_apply] at *
  by_cases hw : ∀ x, ‖g • w x‖ ≤ 1/2
  · rw [ite_eq_left hw, ite_eq_left hw]
    let a₀ := Real.exp (-affineNorm D F m / 2)
    let a₁ := f (graphAmbient T (g • w))
    let a₂ := ∏ x, (√(1-‖g • w x‖^2))⁻¹
    let a₃ := Real.exp (b * affineNorm D (g • F) (g • w) / 2)
    let a₄ := Real.exp ((fieldForm (tangentError D C T) w -
      fieldForm (tangentError D C T) m)/2)
    change c * (a₀ * (a₁*a₂*a₃*a₄)) =
      a₁*a₂*Real.exp ((affineNorm D F w - affineNorm D F m +
        fieldForm (tangentError D C T) w - fieldForm (tangentError D C T) m)/2)*c
    rw [show c * (a₀ * (a₁*a₂*a₃*a₄)) = a₁*a₂*(a₀*a₃*a₄)*c by ring]
    have hexp : a₀*a₃*a₄ = Real.exp ((affineNorm D F w - affineNorm D F m +
        fieldForm (tangentError D C T) w - fieldForm (tangentError D C T) m)/2) := by
      dsimp only [a₀,a₃,a₄]
      rw [affine_norm_scale, ← mul_assoc b, hg2, one_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hexp]
  · rw [ite_eq_right hw, ite_eq_right hw]
    ring

end

end SigmaModel.DriftFoldedJets
