module

public import KPZ.Proofs.Sec05.Gauss.Relative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
The divergence estimate in the two relative coordinates of Lemma 5.5.
Positive regularization of the radii makes the vector field smooth at the axes.
-/

open Filter MeasureTheory
open scoped RealInnerProductSpace

namespace KPZ

/-- Smooth positive-radius approximation to the norm when `ε > 0`. -/
@[expose] public noncomputable def gaussContactRadius (ε : ℝ) (z : Plane) : ℝ :=
  Real.sqrt (‖z‖ ^ 2 + ε ^ 2)

private theorem gaussContactRadius_pos {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    0 < gaussContactRadius ε z :=
  Real.sqrt_pos.2 (by positivity)

private theorem gaussContactRadius_sq (ε : ℝ) (z : Plane) :
    gaussContactRadius ε z ^ 2 = ‖z‖ ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem gaussContactRadius_hasFDerivAt {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    HasFDerivAt (gaussContactRadius ε) ((gaussContactRadius ε z)⁻¹ • innerSL ℝ z) z := by
  have hd := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (ε ^ 2)).sqrt
    (by positivity : ‖z‖ ^ 2 + ε ^ 2 ≠ 0)
  have hz := (gaussContactRadius_pos hε z).ne'
  convert hd using 1
  · rfl
  · change _ = (1 / (2 * gaussContactRadius ε z)) • ((2 : ℕ) • innerSL ℝ z)
    rw [two_nsmul, ← two_smul ℝ, smul_smul]
    congr 1
    field_simp

@[expose] public noncomputable def gaussContactDirection (ε : ℝ) (z : Plane) : Plane :=
  (gaussContactRadius ε z)⁻¹ • z

private theorem gaussContactDirection_hasFDerivAt {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    HasFDerivAt (gaussContactDirection ε)
      ((gaussContactRadius ε z)⁻¹ • ContinuousLinearMap.id ℝ Plane +
        ((-(gaussContactRadius ε z) ^ 3)⁻¹ • innerSL ℝ z).smulRight z) z := by
  have hr := gaussContactRadius_hasFDerivAt hε z
  have hz := (gaussContactRadius_pos hε z).ne'
  have hi := (hasDerivAt_inv hz).comp_hasFDerivAt z hr
  have hu := hi.smul (hasFDerivAt_id z)
  convert hu using 1
  · rfl
  · simp only [id_eq, smul_smul, neg_inv]
    congr 3
    field_simp

private theorem gaussContactDirection_trace {ε : ℝ} (hε : 0 < ε) (z : Plane) :
    gaussDivergence (gaussContactDirection ε) z =
      2 / gaussContactRadius ε z - ‖z‖ ^ 2 / gaussContactRadius ε z ^ 3 := by
  rw [gaussDivergence, (gaussContactDirection_hasFDerivAt hε z).fderiv]
  let ρ := gaussContactRadius ε z
  change LinearMap.trace ℝ Plane
      (ρ⁻¹ • LinearMap.id + ((-ρ ^ 3)⁻¹ • (innerSL ℝ z).toLinearMap).smulRight z) =
    2 / ρ - ‖z‖ ^ 2 / ρ ^ 3
  simp only [map_add, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
    LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul]
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hdim]
  push_cast
  ring

/-- The regularized vector field of Step 2 before inserting the cutoffs. -/
@[expose] public noncomputable def gaussTwoContactField (ε : ℝ) (p : Plane × Plane) :
    Plane × Plane :=
  (gaussContactRadius ε p.1 + gaussContactRadius ε p.2)⁻¹ •
    (gaussContactDirection ε p.1, gaussContactDirection ε p.2)

private theorem gauss_twoContact_deriv {ε : ℝ} (hε : 0 < ε) (p : Plane × Plane) :
    HasFDerivAt (gaussTwoContactField ε)
      ((gaussContactRadius ε p.1 + gaussContactRadius ε p.2)⁻¹ •
        ((fderiv ℝ (gaussContactDirection ε) p.1).prodMap
          (fderiv ℝ (gaussContactDirection ε) p.2)) +
        ((-(gaussContactRadius ε p.1 + gaussContactRadius ε p.2) ^ 2)⁻¹ •
          (((gaussContactRadius ε p.1)⁻¹ • innerSL ℝ p.1).comp
            (ContinuousLinearMap.fst ℝ Plane Plane) +
            ((gaussContactRadius ε p.2)⁻¹ • innerSL ℝ p.2).comp
            (ContinuousLinearMap.snd ℝ Plane Plane))).smulRight
          (gaussContactDirection ε p.1, gaussContactDirection ε p.2)) p := by
  have hσ := (gaussContactRadius_hasFDerivAt hε p.1).comp p
    (ContinuousLinearMap.fst ℝ Plane Plane).hasFDerivAt
  have hτ := (gaussContactRadius_hasFDerivAt hε p.2).comp p
    (ContinuousLinearMap.snd ℝ Plane Plane).hasFDerivAt
  have hp := add_pos (gaussContactRadius_pos hε p.1) (gaussContactRadius_pos hε p.2)
  have hD (z : Plane) : DifferentiableAt ℝ (gaussContactDirection ε) z :=
    (gaussContactDirection_hasFDerivAt hε z).differentiableAt
  have hi := (hasDerivAt_inv hp.ne').comp_hasFDerivAt p (hσ.add hτ)
  have h := hi.smul ((hD p.1).hasFDerivAt.prodMap (p := p) (hD p.2).hasFDerivAt)
  have he : ((fun y : ℝ => y⁻¹) ∘
      (gaussContactRadius ε ∘ Prod.fst + gaussContactRadius ε ∘ Prod.snd : Plane × Plane → ℝ)) •
      Prod.map (gaussContactDirection ε) (gaussContactDirection ε) = gaussTwoContactField ε := by
    funext q
    simp only [Pi.smul_apply', Function.comp_apply, Pi.add_apply, Prod.map_def, gaussTwoContactField]
  rw [he] at h
  simpa only [Function.comp_apply, Pi.add_apply, Prod.map_def, neg_inv] using h

/-- The divergence of the regularized field dominates half the product of the
two regularized inverse radii. -/
public theorem gauss_twoContact_divergence_ge {ε : ℝ} (hε : 0 < ε)
    (p : Plane × Plane) :
    (1 / 2 : ℝ) / (gaussContactRadius ε p.1 * gaussContactRadius ε p.2) ≤
      gaussDivergence (gaussTwoContactField ε) p := by
  let σ := gaussContactRadius ε p.1
  let τ := gaussContactRadius ε p.2
  have hσ : 0 < σ := gaussContactRadius_pos hε _
  have hτ : 0 < τ := gaussContactRadius_pos hε _
  have hσ₂ : ‖p.1‖ ^ 2 ≤ σ ^ 2 := by dsimp only [σ, τ]; rw [gaussContactRadius_sq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hτ₂ : ‖p.2‖ ^ 2 ≤ τ ^ 2 := by dsimp only [σ, τ]; rw [gaussContactRadius_sq]; exact le_add_of_nonneg_right (sq_nonneg _)
  have he : gaussDivergence (gaussTwoContactField ε) p =
      (2 / σ - ‖p.1‖ ^ 2 / σ ^ 3 + (2 / τ - ‖p.2‖ ^ 2 / τ ^ 3)) / (σ + τ) -
        (‖p.1‖ ^ 2 / σ ^ 2 + ‖p.2‖ ^ 2 / τ ^ 2) / (σ + τ) ^ 2 := by
    unfold gaussDivergence
    rw [(gauss_twoContact_deriv hε p).fderiv]
    change LinearMap.trace ℝ (Plane × Plane)
      ((σ + τ)⁻¹ • ((fderiv ℝ (gaussContactDirection ε) p.1).toLinearMap.prodMap
        (fderiv ℝ (gaussContactDirection ε) p.2).toLinearMap) +
      ((-(σ + τ) ^ 2)⁻¹ •
        ((σ⁻¹ • (innerSL ℝ p.1).toLinearMap).comp (LinearMap.fst ℝ Plane Plane) +
          (τ⁻¹ • (innerSL ℝ p.2).toLinearMap).comp (LinearMap.snd ℝ Plane Plane))).smulRight
        (gaussContactDirection ε p.1, gaussContactDirection ε p.2)) = _
    simp only [map_add, map_smul, LinearMap.trace_prodMap', LinearMap.trace_smulRight,
      LinearMap.smul_apply, LinearMap.add_apply, ContinuousLinearMap.coe_coe,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
    rw [← gaussDivergence, ← gaussDivergence, gaussContactDirection_trace hε,
      gaussContactDirection_trace hε]
    simp only [gaussContactDirection, innerSL_apply_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hr₁ : gaussContactRadius ε p.1 = σ := rfl
    have hr₂ : gaussContactRadius ε p.2 = τ := rfl
    rw [hr₁, hr₂]
    field_simp [hσ.ne', hτ.ne', (add_pos hσ hτ).ne']
    ring
  rw [he]
  have h₁ : 1 / σ ≤ 2 / σ - ‖p.1‖ ^ 2 / σ ^ 3 := by
    have hh := div_le_div_of_nonneg_right hσ₂ (pow_nonneg hσ.le 3)
    have hcancel : σ ^ 2 / σ ^ 3 = 1 / σ := by field_simp
    rw [hcancel] at hh
    calc
      1 / σ = 2 / σ - 1 / σ := by ring
      _ ≤ _ := sub_le_sub_left hh _
  have h₂ : 1 / τ ≤ 2 / τ - ‖p.2‖ ^ 2 / τ ^ 3 := by
    have hh := div_le_div_of_nonneg_right hτ₂ (pow_nonneg hτ.le 3)
    have hcancel : τ ^ 2 / τ ^ 3 = 1 / τ := by field_simp
    rw [hcancel] at hh
    calc
      1 / τ = 2 / τ - 1 / τ := by ring
      _ ≤ _ := sub_le_sub_left hh _
  have h₃ : ‖p.1‖ ^ 2 / σ ^ 2 + ‖p.2‖ ^ 2 / τ ^ 2 ≤ 2 := by
    have Ha := (div_le_one₀ (by positivity : 0 < σ ^ 2)).2 hσ₂
    have Hb := (div_le_one₀ (by positivity : 0 < τ ^ 2)).2 hτ₂
    linarith
  have hsum : (1 / σ + 1 / τ) / (σ + τ) = 1 / (σ * τ) := by
    field_simp [hσ.ne', hτ.ne', (add_pos hσ hτ).ne']
    ring
  have hlast : 2 / (σ + τ) ^ 2 ≤ (1 / 2 : ℝ) / (σ * τ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [sq_nonneg (σ - τ)]
  change (1 / 2 : ℝ) / (σ * τ) ≤ _
  calc
    _ ≤ 1 / (σ * τ) - 2 / (σ + τ) ^ 2 := by
      calc
        (1 / 2 : ℝ) / (σ * τ) = 1 / (σ * τ) - (1 / 2 : ℝ) / (σ * τ) := by ring
        _ ≤ _ := sub_le_sub_left hlast _
    _ = (1 / σ + 1 / τ) / (σ + τ) - 2 / (σ + τ) ^ 2 := by rw [hsum]
    _ ≤ _ := sub_le_sub
      (div_le_div_of_nonneg_right (add_le_add h₁ h₂) (add_nonneg hσ.le hτ.le))
      (div_le_div_of_nonneg_right h₃ (sq_nonneg _))

end KPZ
