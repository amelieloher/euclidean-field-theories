module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The operator of a closed form in graph coordinates, and its massive
resolvent. The ambient resolvent is zero on the orthogonal complement of
the form domain's closure. -/

public noncomputable section

open scoped InnerProductSpace

namespace Phi44.Proofs.S12Spectral

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

abbrev FormCoordinates (H V : Type*) := WithLp 2 (H × V)

def formCoordinates (A : H →L[ℂ] H) (B : V →L[ℂ] V) :
    FormCoordinates H V →L[ℂ] FormCoordinates H V :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H V).symm.toContinuousLinearMap.comp
    ((A.comp (WithLp.fstL 2 ℂ H V)).prod (B.comp (WithLp.sndL 2 ℂ H V)))

private def scale (c : ℂ) : FormCoordinates H V →L[ℂ] FormCoordinates H V :=
  formCoordinates (c • ContinuousLinearMap.id ℂ H) (ContinuousLinearMap.id ℂ V)

private theorem scale_apply (c : ℂ) (u : FormCoordinates H V) :
    scale c u = WithLp.toLp 2 (c • u.ofLp.1, u.ofLp.2) := rfl

private theorem scale_cancel {c : ℂ} (hc : c ≠ 0) (u : FormCoordinates H V) :
    scale c⁻¹ (scale c u) = u := by
  rw [scale_apply, scale_apply, WithLp.ofLp_toLp, smul_smul, inv_mul_cancel₀ hc, one_smul]

private def input : H →L[ℂ] FormCoordinates H V :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H V).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℂ H).prod (0 : H →L[ℂ] V))

/-- The equation of the closed form, with a value and a centered gradient as coordinates. -/
@[expose] def SolvesForm (D : Submodule ℂ (FormCoordinates H V)) (s : ℝ) (z : H)
    (u : FormCoordinates H V) : Prop :=
  u ∈ D ∧ ∀ v ∈ D,
    ⟪v.ofLp.2, u.ofLp.2⟫_ℂ + (s : ℂ) * ⟪v.ofLp.1, u.ofLp.1⟫_ℂ = ⟪v.ofLp.1, z⟫_ℂ

theorem formSolution_unique {D : Submodule ℂ (FormCoordinates H V)} {s : ℝ} (hs : 0 < s)
    {z : H} {u u' : FormCoordinates H V} (hu : SolvesForm D s z u) (hu' : SolvesForm D s z u') :
    u = u' := by
  have hv := D.sub_mem hu.1 hu'.1
  have he := (hu.2 _ hv).trans (hu'.2 _ hv).symm
  have hzero : ⟪(u - u').ofLp.2, (u - u').ofLp.2⟫_ℂ +
      (s : ℂ) * ⟪(u - u').ofLp.1, (u - u').ofLp.1⟫_ℂ = 0 := by
    change ⟪(u - u').ofLp.2, u.ofLp.2 - u'.ofLp.2⟫_ℂ +
      (s : ℂ) * ⟪(u - u').ofLp.1, u.ofLp.1 - u'.ofLp.1⟫_ℂ = 0
    simp only [inner_sub_right]
    linear_combination he
  have hh : ‖(u - u').ofLp.2‖ ^ 2 + s * ‖(u - u').ofLp.1‖ ^ 2 = 0 := by
    have self (x : H) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    have self' (x : V) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    rw [self, self', ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_zero] at hzero
    exact Complex.ofReal_injective hzero
  have h₂ : ‖(u - u').ofLp.2‖ = 0 := by
    nlinarith only [hh, mul_nonneg hs.le (sq_nonneg ‖(u - u').ofLp.1‖)]
  have h₁ : ‖(u - u').ofLp.1‖ = 0 := by
    have he : s * ‖(u - u').ofLp.1‖ ^ 2 = 0 := by simpa only [h₂, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using hh
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp ((mul_eq_zero.mp he).resolve_left hs.ne')
  exact (WithLp.ofLp_injective (p := 2)) (Prod.ext
    (sub_eq_zero.mp (norm_eq_zero.mp h₁)) (sub_eq_zero.mp (norm_eq_zero.mp h₂)))

variable [CompleteSpace H] [CompleteSpace V]

private def scaledDomain (D : Submodule ℂ (FormCoordinates H V)) (c : ℂ) :=
  D.comap (scale c⁻¹).toLinearMap

omit [CompleteSpace H] [CompleteSpace V] in
private theorem scaledDomain_closed (D : Submodule ℂ (FormCoordinates H V))
    (hD : IsClosed (D : Set (FormCoordinates H V))) (c : ℂ) :
    IsClosed (scaledDomain D c : Set (FormCoordinates H V)) :=
  hD.preimage (scale c⁻¹).continuous

/-- The massive solution obtained by orthogonal projection in graph coordinates. -/
def formSolution (D : Submodule ℂ (FormCoordinates H V))
    (hD : IsClosed (D : Set (FormCoordinates H V))) (s : ℝ) :
    H →L[ℂ] FormCoordinates H V :=
  let c : ℂ := Real.sqrt s
  let D' := scaledDomain D c
  let : CompleteSpace D' := (scaledDomain_closed D hD c).completeSpace_coe
  (scale c⁻¹).comp (D'.starProjection.comp (c⁻¹ • input))

theorem formSolution_spec (D : Submodule ℂ (FormCoordinates H V))
    (hD : IsClosed (D : Set (FormCoordinates H V))) {s : ℝ} (hs : 0 < s) (z : H) :
    SolvesForm D s z (formSolution D hD s z) := by
  let c : ℂ := Real.sqrt s
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  let D' := scaledDomain D c
  let : CompleteSpace D' := (scaledDomain_closed D hD c).completeSpace_coe
  let a : FormCoordinates H V := (c⁻¹ • input) z
  have ha : a = WithLp.toLp 2 (c⁻¹ • z, 0) := by
    change WithLp.toLp 2 (c⁻¹ • z, c⁻¹ • (0 : V)) = _
    rw [smul_zero]
  let p := D'.starProjection a
  unfold formSolution
  change SolvesForm D s z (scale c⁻¹ p)
  refine ⟨D'.starProjection_apply_mem a, fun v hv => ?_⟩
  have hv' : scale c v ∈ D' := by
    change scale c⁻¹ (scale c v) ∈ D
    rwa [scale_cancel hc]
  have hp := D'.starProjection_inner_eq_zero a _ hv'
  rw [inner_eq_zero_symm, inner_sub_right, sub_eq_zero] at hp
  have hcp : c * c = (s : ℂ) := by
    rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt hs.le]
  have hconj : starRingEnd ℂ c = c := Complex.conj_ofReal _
  change ⟪scale c v, a⟫_ℂ = ⟪scale c v, p⟫_ℂ at hp
  conv_lhs at hp => rw [ha]
  simp only [scale_apply, WithLp.prod_inner_apply, inner_zero_right,
    add_zero, inner_smul_left, inner_smul_right, hconj] at hp
  rw [inv_mul_cancel_left₀ hc] at hp
  rw [scale_apply, WithLp.ofLp_toLp, inner_smul_right, ← hcp, mul_assoc,
    ← mul_assoc c c⁻¹, mul_inv_cancel₀ hc, one_mul, add_comm]
  exact hp.symm

/-- The value coordinate of the solution is the bounded resolvent. -/
def formResolvent (D : Submodule ℂ (FormCoordinates H V))
    (hD : IsClosed (D : Set (FormCoordinates H V))) (s : ℝ) : H →L[ℂ] H :=
  (WithLp.fstL 2 ℂ H V).comp (formSolution D hD s)

theorem formResolvent_apply (D : Submodule ℂ (FormCoordinates H V))
    (hD : IsClosed (D : Set (FormCoordinates H V))) (s : ℝ) (z : H) :
    formResolvent D hD s z = (formSolution D hD s z).ofLp.1 := by
  unfold formResolvent
  rfl

/-- The diagonal energy bound gives the sharp norm bound for the massive resolvent. -/
theorem formResolvent_norm (D : Submodule ℂ (FormCoordinates H V))
    (hD : IsClosed (D : Set (FormCoordinates H V))) {s : ℝ} (hs : 0 < s) :
    ‖formResolvent D hD s‖ ≤ s⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hs.le)
  intro z
  let u := formSolution D hD s z
  let f := u.ofLp.1
  have hu : SolvesForm D s z u := formSolution_spec D hD hs z
  have he := congrArg Complex.re (hu.2 u hu.1)
  have he' : ‖u.ofLp.2‖ ^ 2 + s * ‖f‖ ^ 2 = (⟪f, z⟫_ℂ).re := by
    change (⟪u.ofLp.2, u.ofLp.2⟫_ℂ + (s : ℂ) * ⟪f, f⟫_ℂ).re = _ at he
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, show ∀ y : V, (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ),
      show ∀ y : H, (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ)] using he
  change ‖f‖ ≤ s⁻¹ * ‖z‖
  by_cases hf : ‖f‖ = 0
  · rw [hf]
    positivity
  have hb : (s * ‖f‖) * ‖f‖ ≤ ‖z‖ * ‖f‖ := by
    have hc : (⟪f, z⟫_ℂ).re ≤ ‖f‖ * ‖z‖ := re_inner_le_norm (𝕜 := ℂ) f z
    rw [mul_comm ‖z‖]
    nlinarith only [he', hc, sq_nonneg ‖u.ofLp.2‖]
  have hle := le_of_mul_le_mul_right hb (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf))
  have hh := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hs.le)
  rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at hh
  exact hh

end Phi44.Proofs.S12Spectral
