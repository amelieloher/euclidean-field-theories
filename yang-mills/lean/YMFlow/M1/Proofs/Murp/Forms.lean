module

public import YMFlow.M1.Proofs.Murp.Limit

/-!
# The forms `B`, `B_1` of Statement 9.4 (b): algebra from the invariance (a)
-/

public section

namespace YMFlow.M1.Murp

open YMFlow MeasureTheory

variable {N : ℕ}

theorem translate_translate {R : Type} [CommRing R] {G : Type} (v w : Pt R) (U : Link R → G) :
    translate v (translate w U) = translate (w + v) U := by
  funext e
  simp only [translate, add_assoc, add_comm v w]

theorem translate_zero {R : Type} [CommRing R] {G : Type} (U : Link R → G) :
    translate 0 U = U := by
  funext e
  simp [translate]

/-- The invariance (a), for continuous functions. -/
structure Invariant (μ : ProbabilityMeasure (Field ℤ (SU N))) : Prop where
  shift : ∀ Ψ : Field ℤ (SU N) → ℝ, Continuous Ψ → ∀ v : Pt ℤ,
    ∫ U, Ψ (translate v U) ∂(μ : Measure (Field ℤ (SU N))) =
      ∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N)))
  refl : ∀ Ψ : Field ℤ (SU N) → ℝ, Continuous Ψ →
    ∫ U, Ψ (reflect4.pull U) ∂(μ : Measure (Field ℤ (SU N))) =
      ∫ U, Ψ U ∂(μ : Measure (Field ℤ (SU N)))

theorem integrable_of_continuous (μ : ProbabilityMeasure (Field ℤ (SU N)))
    {f : Field ℤ (SU N) → ℝ} (hf : Continuous f) :
    Integrable f (μ : Measure (Field ℤ (SU N))) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem continuous_theta {F : Field ℤ (SU N) → ℝ} (hF : Continuous F) : Continuous (Murp.theta F) :=
  hF.comp (continuous_translate _)

theorem continuous_comp_refl {F : Field ℤ (SU N) → ℝ} (hF : Continuous F) :
    Continuous fun U => F (reflect4.pull U) :=
  hF.comp (continuous_pull _)

variable {μ : ProbabilityMeasure (Field ℤ (SU N))}

theorem B_symm (h : Invariant μ) {F G : Field ℤ (SU N) → ℝ} (hF : Continuous F)
    (hG : Continuous G) : Murp.B μ F G = Murp.B μ G F := by
  unfold Murp.B
  have hΨ : Continuous fun U => F (reflect4.pull U) * G U := (continuous_comp_refl hF).mul hG
  have := h.refl _ hΨ
  simp only [pull_pull_reflect4] at this
  rw [← this]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => mul_comm _ _)

theorem B_theta (h : Invariant μ) {F G : Field ℤ (SU N) → ℝ} (hF : Continuous F)
    (hG : Continuous G) : Murp.B μ (Murp.theta F) G = Murp.B μ F (Murp.theta G) := by
  unfold Murp.B Murp.theta
  have hΦ : Continuous fun U : Field ℤ (SU N) =>
      F (reflect4.pull (translate (-unit 3) U)) * G U :=
    (hF.comp ((continuous_pull _).comp (continuous_translate _))).mul hG
  have := h.shift _ hΦ (unit 3)
  simp only [translate_translate, add_neg_cancel, translate_zero] at this
  simp only [translate_reflect4]
  rw [← this]

theorem B1_eq_B_theta (h : Invariant μ) {F G : Field ℤ (SU N) → ℝ} (hF : Continuous F)
    (hG : Continuous G) : Murp.B1 μ F G = Murp.B μ (Murp.theta F) G :=
  (B_theta h hF hG).symm

theorem B1_symm (h : Invariant μ) {F G : Field ℤ (SU N) → ℝ} (hF : Continuous F)
    (hG : Continuous G) : Murp.B1 μ F G = Murp.B1 μ G F := by
  rw [B1_eq_B_theta h hF hG]
  have : Murp.B1 μ G F = Murp.B μ G (Murp.theta F) := rfl
  rw [this, B_symm h hG (continuous_theta hF)]

theorem B_add (F F' G : Field ℤ (SU N) → ℝ) (hF : Continuous F) (hF' : Continuous F')
    (hG : Continuous G) : Murp.B μ (F + F') G = Murp.B μ F G + Murp.B μ F' G := by
  unfold Murp.B
  have h1 : Integrable (fun U => F (reflect4.pull U) * G U) (μ : Measure (Field ℤ (SU N))) :=
    integrable_of_continuous μ ((continuous_comp_refl hF).mul hG)
  have h2 : Integrable (fun U => F' (reflect4.pull U) * G U) (μ : Measure (Field ℤ (SU N))) :=
    integrable_of_continuous μ ((continuous_comp_refl hF').mul hG)
  have h3 := integral_add h1 h2
  rw [← h3]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by simp [add_mul])

theorem B_smul (c : ℝ) (F G : Field ℤ (SU N) → ℝ) :
    Murp.B μ (c • F) G = c * Murp.B μ F G := by
  unfold Murp.B
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by simp [mul_assoc])

theorem B1_add (F F' G : Field ℤ (SU N) → ℝ) (hF : Continuous F) (hF' : Continuous F')
    (hG : Continuous G) : Murp.B1 μ (F + F') G = Murp.B1 μ F G + Murp.B1 μ F' G :=
  B_add F F' (Murp.theta G) hF hF' (continuous_theta hG)

theorem B1_smul (c : ℝ) (F G : Field ℤ (SU N) → ℝ) :
    Murp.B1 μ (c • F) G = c * Murp.B1 μ F G :=
  B_smul c F (Murp.theta G)

end YMFlow.M1.Murp
