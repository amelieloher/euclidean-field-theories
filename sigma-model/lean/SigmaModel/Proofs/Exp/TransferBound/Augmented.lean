module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import SigmaModel.Statements.Bg.Gauss.GaussianMeasure
public import SigmaModel.Proofs.Exp.TransferBound.RelativeDensity

/-!
# Independent radial coordinates for DensityTransferBound (L1509–L1514)

A nonsingular ambient Gaussian can represent the tangent sample by supplying independent
radial coordinates. The radial part of its quadratic exponent is constant in the moving frame.
-/

public section

namespace SigmaModel.DensityTransferBound

open Matrix Filter
open scoped Topology
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The augmented covariance has the same lower bound as its tangent part, capped at one. -/
theorem augmented_lower (P C : Matrix ι ι ℝ) (hP : P.IsHermitian)
    (hPP : P * P = P) (γ : ℝ) (hγ : γ ≤ 1)
    (hC : (C - γ • (1 : Matrix ι ι ℝ)).PosSemidef) :
    (P * C * P + (1 - P) - γ • (1 : Matrix ι ι ℝ)).PosSemidef := by
  let Q := (1 : Matrix ι ι ℝ) - P
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hQQ : Q * Q = Q := by
    unfold Q
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]
    abel
  have hQpos : Q.PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose Q
    rwa [hQ.eq, hQQ] at h
  have h := hC.mul_mul_conjTranspose_same P
  rw [hP.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hPP] at h
  have hQ' := hQpos.smul (sub_nonneg.mpr hγ)
  convert h.add hQ' using 1
  unfold Q
  rw [sub_smul, one_smul, smul_sub]
  abel

/-- The independent normal block is the identity, also after inversion. -/
theorem augmented_inverse_radial (P C : Matrix ι ι ℝ)
    (hPP : P * P = P) (hG : (P * C * P + (1 - P)).PosDef) :
    (P * C * P + (1 - P))⁻¹ * (1 - P) = 1 - P := by
  let Q := (1 : Matrix ι ι ℝ) - P
  let G := P * C * P + Q
  have hPQ : P * Q = 0 := by
    unfold Q
    rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have hQQ : Q * Q = Q := by
    unfold Q
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]
    abel
  have hGQ : G * Q = Q := by
    dsimp only [G]
    rw [Matrix.add_mul, Matrix.mul_assoc (P * C) P Q, hPQ, Matrix.mul_zero, hQQ, zero_add]
  have hInv := Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)
  calc
    _ = G⁻¹ * (G * Q) := by rw [hGQ]
    _ = Q := by rw [← Matrix.mul_assoc, hInv, Matrix.one_mul]

/-- The full ambient exponent splits into the tangent exponent and the fixed radial norm. -/
theorem augmented_quadratic (P C : Matrix ι ι ℝ) (hP : P.IsHermitian) (hPP : P * P = P)
    (hG : (P * C * P + (1 - P)).PosDef) (v : ι → ℝ) :
    let G := P * C * P + (1 - P)
    let t := P *ᵥ v
    let q := (1 - P) *ᵥ v
    v ⬝ᵥ (G⁻¹ *ᵥ v) = t ⬝ᵥ (G⁻¹ *ᵥ t) + q ⬝ᵥ q := by
  intro G t q
  have hInv := augmented_inverse_radial P C hPP hG
  have heq : v = t + q := by simp [t, q, Matrix.sub_mulVec]
  have hq : G⁻¹ *ᵥ q = q := by
    dsimp only [q]
    rw [Matrix.mulVec_mulVec, hInv]
  have htq : t ⬝ᵥ q = 0 := by
    dsimp only [t, q]
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, Matrix.transpose_sub,
      Matrix.transpose_one,
      show Pᵀ = P by simpa only [conjTranspose_eq_transpose_of_trivial] using hP.eq]
    rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self, Matrix.zero_mulVec, dotProduct_zero]
  have hsym : (G⁻¹)ᵀ = G⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hG.inv.isHermitian.eq
  have hcross : q ⬝ᵥ (G⁻¹ *ᵥ t) = 0 := by
    rw [← hsym, Matrix.dotProduct_transpose_mulVec, hq]
    exact htq
  conv_lhs => rw [heq]
  rw [Matrix.mulVec_add, hq, add_dotProduct, dotProduct_add, dotProduct_add, hcross, htq]
  ring


/-- Adding a constant radial displacement to the tangent coordinates does not change the
relative density estimate. The exponent contains the full ambient standardized displacement,
whereas the polynomial majorant needs only its tangent part. -/
theorem relative_augmented_jet (r : ℕ) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {ι : Type} [Fintype ι] [DecidableEq ι]
      (P : Matrix ι ι ℝ) (_hP : P.IsHermitian) (_hPP : P * P = P)
      (S : E → Matrix ι ι ℝ) (v : E → ι → ℝ) (a : E → ℝ)
      (x : E) (γ A : ℝ), 0 < γ → γ ≤ 1 → 0 ≤ A →
      (∀ᶠ z in nhds x, (S z - γ • (1 : Matrix ι ι ℝ)).PosSemidef) →
      (∀ᶠ z in nhds x, (1 - P) *ᵥ v z = (1 - P) *ᵥ v x) →
      let G := fun z => P * S z * P + (1 - P)
      let y := fun (i : ι) z => (P *ᵥ v z) i
      (∀ i j, ContDiffAt ℝ r (fun z => G z i j) x ∧ Bg.jetNorm r (fun z => G z i j) x ≤ A) →
      (∀ i, ContDiffAt ℝ r (y i) x ∧ Bg.jetNorm r (fun z => y i z - y i x) x ≤ A) →
      (ContDiffAt ℝ r a x ∧ Bg.jetNorm r a x ≤ A) →
      let f := fun z => -(1 / 2 : ℝ) * (Real.log (G z).det +
        v z ⬝ᵥ ((G z)⁻¹ *ᵥ v z)) + a z
      ContDiffAt ℝ r f x ∧ Bg.jetNorm r (Real.exp ∘ f) x ≤
        C * Real.exp (f x) * (1 + Fintype.card ι + A + γ⁻¹) ^ p *
          (1 + ∑ i, y i x ^ 2) ^ (2 * r) := by
  obtain ⟨C, p, hC, hrel⟩ := relativeGaussianJet r
  refine ⟨C, p, hC, ?_⟩
  intro E _ _ ι _ _ P hP hPP S v a x γ A hγ hγ₁ hA hS hrad G y hG hy ha f
  have hv (z : E) (hz : (S z - γ • (1 : Matrix ι ι ℝ)).PosSemidef) : (G z).PosDef := by
    have h := augmented_lower P (S z) hP hPP γ hγ₁ hz
    have h' : (γ • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hγ
    convert h'.add_posSemidef h using 1
    dsimp only [G]
    abel
  have hSx : (S x - γ • (1 : Matrix ι ι ℝ)).PosSemidef := hS.self_of_nhds
  have hGx := augmented_lower P (S x) hP hPP γ hγ₁ hSx
  let g : E → ℝ := fun z => -(1 / 2 : ℝ) *
    (Real.log (G z).det + ∑ i, ∑ j, y i z * (G z)⁻¹ i j * y j z) + a z
  obtain ⟨hg, hgb⟩ := hrel G y a x γ A hγ hA hGx hG hy ha
  let q := (1 - P) *ᵥ v x
  let b : ℝ := -(1 / 2 : ℝ) * (q ⬝ᵥ q)
  have he : f =ᶠ[nhds x] fun z => b + g z := by
    filter_upwards [hS, hrad] with z hz hz'
    have hq := augmented_quadratic P (S z) hP hPP (hv z hz) (v z)
    dsimp only at hq
    rw [hz'] at hq
    have hquad : (P *ᵥ v z) ⬝ᵥ ((G z)⁻¹ *ᵥ (P *ᵥ v z)) =
        ∑ i, ∑ j, y i z * (G z)⁻¹ i j * y j z := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc, y]
    change v z ⬝ᵥ ((G z)⁻¹ *ᵥ v z) =
      (P *ᵥ v z) ⬝ᵥ ((G z)⁻¹ *ᵥ (P *ᵥ v z)) + q ⬝ᵥ q at hq
    rw [hquad] at hq
    dsimp only [f, g, b]
    rw [hq]
    ring
  have hf : ContDiffAt ℝ r f x := (contDiffAt_const.add hg).congr_of_eventuallyEq he
  have hex : (Real.exp ∘ f) =ᶠ[nhds x] fun z => Real.exp b * Real.exp (g z) := by
    filter_upwards [he] with z hz
    simp only [Function.comp_apply, hz, Real.exp_add]
  have hjet : Bg.jetNorm r (Real.exp ∘ f) x =
      Bg.jetNorm r (fun z => Real.exp b * Real.exp (g z)) x := by
    unfold Bg.jetNorm Bg.jetNormOver
    exact Finset.sum_congr rfl fun j _ => by rw [(hex.iteratedFDeriv ℝ j).eq_of_nhds]
  refine ⟨hf, ?_⟩
  rw [hjet]
  refine (Bg.JetNormMul.proof r (fun _ => Real.exp b) (Real.exp ∘ g) x
    contDiffAt_const hg.exp).trans ?_
  rw [jetNorm_const, abs_of_pos (Real.exp_pos _)]
  have heq : Real.exp (f x) = Real.exp b * Real.exp (g x) := hex.eq_of_nhds
  rw [heq]
  calc
    _ ≤ Real.exp b * (C * Real.exp (g x) * (1 + Fintype.card ι + A + γ⁻¹) ^ p *
        (1 + ∑ i, y i x ^ 2) ^ (2 * r)) :=
      mul_le_mul_of_nonneg_left hgb (Real.exp_pos _).le
    _ = _ := by ring

end SigmaModel.DensityTransferBound

