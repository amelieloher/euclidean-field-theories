module

public import SigmaModel.Proofs.Mass.Trial.Exterior

/-! Uniform constant choices for MassAngleTrial, L6363–L6373. -/

public section

open MeasureTheory

namespace SigmaModel.MassTrial

/-- A common positive upper bound for all coordinate generator norms. -/
theorem rotation_bound (n : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ a ∈ planes n, ‖rotation (planeGen a.1 a.2)‖ ≤ D := by
  let D := 1 + ∑ a ∈ planes n, ‖rotation (planeGen a.1 a.2)‖
  refine ⟨D, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _), ?_⟩
  intro a ha
  have h := Finset.single_le_sum (f := fun a => ‖rotation (planeGen a.1 a.2)‖)
    (fun _ _ => norm_nonneg _) ha
  dsimp [D]
  linarith

/-- One rotation has a definite second moment when the sum does. -/
theorem select_plane {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p : (Fin n × Fin n) → Ω → ℝ) {η : ℝ} (hη : 0 < η)
    (hp : ∀ a ∈ planes n, Integrable (fun q => (p a q)^2) μ)
    (h : η ≤ ∫ q, ∑ a ∈ planes n, (p a q)^2 ∂μ) :
    ∃ a ∈ planes n, η / (1 + (planes n).card) ≤ ∫ q, (p a q)^2 ∂μ := by
  classical
  rw [integral_finsetSum _ hp] at h
  by_contra! hbad
  have hsum := Finset.sum_le_sum fun a ha => (hbad a ha).le
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : 0 ≤ ((planes n).card : ℝ) := by positivity
  have hpos : 0 < 1 + ((planes n).card : ℝ) := by positivity
  have hs := h.trans hsum
  rw [← mul_div_assoc, le_div_iff₀ hpos] at hs
  nlinarith

/-- Small transverse shift exponent: the chord error can be made arbitrarily small. -/
theorem choose_delta {D C η : ℝ} (hD : 0 < D) (hC : 0 < C) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ 2*D^2*C*Real.sqrt (2*δ) ≤ η/2 := by
  let r := η / (4*D^2*C)
  have hr : 0 < r := by positivity
  let δ := min (1/4 : ℝ) (r^2/2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hs : Real.sqrt (2*δ) ≤ r := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hr.le, ?_⟩
    have hh : δ ≤ r^2/2 := min_le_right _ _
    linarith
  refine ⟨δ, hδ, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
  calc
    _ ≤ 2*D^2*C*r := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = η/2 := by dsimp [r]; field_simp; norm_num

/-- Normalize the two bounds by α and absorb the small scalar-gradient term. -/
theorem trial_arithmetic {b β : ℝ} {h k ℓ M : ℕ} (hb : 0 < b) (hβ : 0 < β)
    (hh : 1 ≤ h) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hM : ℓ ≤ M)
    {δ τ C₁ C₂ Cg : ℝ} (hδ : 0 < δ) (hkδ : δ * h / 2 ≤ (k : ℝ))
    (h₁ : 0 < C₁) (h₂ : 0 < C₂) (hCg : 0 < Cg)
    {x d g : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hg : g ≤ Cg * Real.sqrt β / (ℓ * Real.sqrt h))
    (hsmall : C₁ * Real.sqrt (2/δ) * Cg / Real.sqrt h ≤ τ/2)
    (htrial : Real.sqrt (b/h)*τ ≤
      C₁*Real.sqrt (b/k)*(x + ℓ/Real.sqrt β*(g+d)) +
      C₂*M*Real.sqrt (b/β)*d) :
    τ / (2*(C₁*Real.sqrt (2/δ)+C₂)) ≤ x + M * Real.sqrt (h/β) * d := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hα : 0 < Real.sqrt (b/h) := by positivity
  have hcoef : Real.sqrt (b/k) = Real.sqrt (b/h) * Real.sqrt ((h:ℝ)/k) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hcoef₂ : Real.sqrt (b/β) = Real.sqrt (b/h) * Real.sqrt ((h:ℝ)/β) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hratio : Real.sqrt ((h:ℝ)/k) ≤ Real.sqrt (2/δ) := by
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ hk' hδ).2
    linarith
  have hscale : (ℓ : ℝ)/Real.sqrt β ≤ M * Real.sqrt (h/β) := by
    rw [Real.sqrt_div hh'.le, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : 1 ≤ Real.sqrt (h:ℝ) := by
      calc
        _ = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt (by exact_mod_cast hh)
    exact (by exact_mod_cast hM : (ℓ : ℝ) ≤ M).trans (le_mul_of_one_le_right
      (by positivity) h1)
  have hgrad : (ℓ : ℝ)/Real.sqrt β * g ≤ Cg / Real.sqrt h := by
    calc
      _ ≤ (ℓ : ℝ)/Real.sqrt β * (Cg*Real.sqrt β/(ℓ*Real.sqrt h)) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      _ = _ := by field_simp
  have hstep : x + (ℓ : ℝ)/Real.sqrt β*(g+d) ≤
      x + Cg/Real.sqrt h + M*Real.sqrt (h/β)*d := by
    have h := mul_le_mul_of_nonneg_right hscale hd
    linarith [mul_add ((ℓ:ℝ)/Real.sqrt β) g d]
  rw [hcoef, hcoef₂] at htrial
  have htrial' : τ ≤ C₁*Real.sqrt ((h:ℝ)/k)*(x+ℓ/Real.sqrt β*(g+d)) +
      C₂*M*Real.sqrt (h/β)*d := by
    apply (mul_le_mul_iff_right₀ hα).mp
    convert htrial using 1
    ring
  let P := C₁*Real.sqrt (2/δ)
  let Q := P+C₂
  have hP : 0 < P := by positivity
  have hQ : 0 < Q := by positivity
  have hbound : τ ≤ P*(x+Cg/Real.sqrt h+M*Real.sqrt (h/β)*d) +
      C₂*M*Real.sqrt (h/β)*d := by
    refine htrial'.trans (add_le_add ?_ le_rfl)
    calc
      _ ≤ C₁*Real.sqrt ((h:ℝ)/k)*(x+Cg/Real.sqrt h+M*Real.sqrt (h/β)*d) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ _ := by dsimp [P]; gcongr
  have hfinal : τ/2 ≤ Q*(x+M*Real.sqrt (h/β)*d) := by
    have hx' : P*x ≤ Q*x := mul_le_mul_of_nonneg_right (by dsimp [Q]; linarith) hx
    have hs : P * (Cg/Real.sqrt h) ≤ τ/2 := by
      dsimp [P]
      linarith only [hsmall, mul_div_assoc (C₁ * Real.sqrt (2/δ)) Cg (Real.sqrt h)]
    dsimp [Q] at *
    nlinarith only [hbound, hx', hs]
  apply (div_le_iff₀ (show 0 < 2*Q by positivity)).2
  nlinarith

end SigmaModel.MassTrial
