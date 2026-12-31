module

public import SigmaModel.Proofs.FieldLimit.Coupling.GramControl
public import SigmaModel.Proofs.FieldLimit.Coupling.ConditionalBracket
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Error of the completed bracket entries, L8205–L8223. -/

public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius

namespace SigmaModel.FieldCouplingProof

/-- The bracket of a pair of strongly corrected scalar gradients is close to
the projected continuum covariance. -/
theorem corrected_gram_entry {Ω κ : Type} [MeasurableSpace Ω] [Fintype κ]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (F F' G G' : Ω → EuclideanSpace ℝ κ)
    (hF : MemLp F 2 P) (hF' : MemLp F' 2 P) (hG : MemLp G 2 P) (hG' : MemLp G' 2 P)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hFF : eLpNorm (F - F') 2 P ≤ ENNReal.ofReal A)
    (hGG : eLpNorm (G - G') 2 P ≤ ENNReal.ofReal A)
    (hF₀ : eLpNorm F' 2 P ≤ ENNReal.ofReal B)
    (hG₀ : eLpNorm G' 2 P ≤ ENNReal.ofReal B)
    (v E : Ω → Amb n) (hv : Measurable v) (hE : Measurable E)
    (hunit : ∀ᵐ o ∂P, ‖v o‖ ≤ 1 ∧ ‖E o‖ = 1)
    (Γ : Ω → Matrix (Fin n) (Fin n) ℝ) (hΓ : Measurable Γ) (i j : Fin n)
    (I C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hentry : ∀ o, Γ o i j = inner ℝ (F' o) (G' o))
    (hγ : eLpNorm (fun o => Bg.completionHS (Γ o - I • mobProjection (v o))) 1 P ≤
      ENNReal.ofReal C)
    (hdir : eLpNorm (v - E) 2 P ≤ ENNReal.ofReal D) :
    eLpNorm (fun o => 2 * inner ℝ (F o) (G o) -
      2 * I * mobProjection (E o) i j) 1 P ≤
        ENNReal.ofReal (2 * (A * (B + A) + B * A) + 2 * C +
          4 * Real.sqrt n * |I| * D) := by
  let e := fun o => inner ℝ (F o) (G o) - inner ℝ (F' o) (G' o)
  have he := strong_bracket_entry P F F' G G' hF hF' hG hG' A B hA hB hFF hGG hF₀ hG₀
  have hscaled : eLpNorm (fun o => Bg.completionHS
      ((2 : ℝ) • Γ o - (2 * I) • mobProjection (v o))) 1 P ≤ ENNReal.ofReal (2 * C) := by
    have heq (o : Ω) : (2 : ℝ) • Γ o - (2 * I) • mobProjection (v o) =
        (2 : ℝ) • (Γ o - I • mobProjection (v o)) := by
      rw [smul_sub, smul_smul]
    simp_rw [heq, completionHS_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    change eLpNorm ((2 : ℝ) • fun o => Bg.completionHS
      (Γ o - I • mobProjection (v o))) 1 P ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul' le_rfl hγ
  have hΓ₂ : Measurable (fun o => (2 : ℝ) • Γ o) := by
    apply Matrix.measurable_iff.mpr
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.mul (Matrix.measurable_iff.mp hΓ i j)
  have hh := FieldCouplingBracket.proof Ω P n v E hv hE hunit
    (fun o => (2 : ℝ) • Γ o) I (2 * C) D hΓ₂ (by positivity) hD hscaled hdir
  let Γ₂ := fun o => (2 : ℝ) • Γ o - (2 * I) • mobProjection (E o)
  have hΓ₂m : Measurable Γ₂ := by
    apply Matrix.measurable_iff.mpr
    intro k l
    simp only [Γ₂, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mobProjection,
      Matrix.vecMulVec_apply]
    fun_prop
  have hentry₂ : eLpNorm (fun o => Γ₂ o i j) 1 P ≤
      ENNReal.ofReal (2 * C + 4 * Real.sqrt n * |I| * D) := by
    apply le_trans ?_ hh
    apply eLpNorm_mono_ae ((Matrix.measurable_iff.mp hΓ₂m) i j).aestronglyMeasurable
    exact ae_of_all _ fun o => (matrix_entry_le_HS (Γ₂ o) i j).trans_eq
      (Real.norm_of_nonneg (show 0 ≤ Bg.completionHS (Γ₂ o) from Real.sqrt_nonneg _)).symm
  have hsplit : (fun o => 2 * inner ℝ (F o) (G o) -
      2 * I * mobProjection (E o) i j) =
      (2 : ℝ) • e + (fun o => Γ₂ o i j) := by
    funext o
    simp only [e, Γ₂, Pi.add_apply, Pi.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, hentry]
    ring
  rw [hsplit]
  apply (eLpNorm_add_le le_rfl).trans
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [show 2 * (A * (B + A) + B * A) + 2 * C + 4 * Real.sqrt n * |I| * D =
      2 * (A * (B + A) + B * A) + (2 * C + 4 * Real.sqrt n * |I| * D) by ring,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact add_le_add (mul_le_mul' le_rfl he) hentry₂

/-- Smooth ambient vector tests have measurable Gram matrices. -/
theorem fieldGamma_measurable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (θ : ℝ) (hθ : 0 ≤ θ) (F G : (ι → Amb n) → Amb n)
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) :
    Measurable (fieldGamma θ F G) := by
  apply Matrix.measurable_iff.mpr
  intro i j
  simp_rw [fieldGamma_eq_inner F G (hF.differentiable (by norm_num))
    (hG.differentiable (by norm_num)) _ θ hθ]
  have hf : ContDiff ℝ 1 (fun w => F w i) :=
    (EuclideanSpace.proj i : Amb n →L[ℝ] ℝ).contDiff.comp hF
  have hg : ContDiff ℝ 1 (fun w => G w j) :=
    (EuclideanSpace.proj j : Amb n →L[ℝ] ℝ).contDiff.comp hG
  exact (((continuous_realGradientArray hf).const_smul (Real.sqrt θ)).inner
    ((continuous_realGradientArray hg).const_smul (Real.sqrt θ))).measurable

/-- The scalar HS error can be transported under a stationary observation,
using the matrix Frobenius bound at its one-time law. -/
theorem gamma_HS_pushforward {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (μ : Measure X) [IsProbabilityMeasure μ]
    (q : Ω → X) (hq : MeasurePreserving q P μ) {n : ℕ}
    (Γ : X → Matrix (Fin n) (Fin n) ℝ) (hΓ : Measurable Γ)
    (v : X → Amb n) (hv : Measurable v) (I C : ℝ)
    (he : eLpNorm (fun x => Γ x - I • mobProjection (v x)) 2 μ ≤ ENNReal.ofReal C) :
    eLpNorm (fun o => Bg.completionHS (Γ (q o) - I • mobProjection (v (q o)))) 1 P ≤
      ENNReal.ofReal C := by
  let U := fun x => Γ x - I • mobProjection (v x)
  have hU : Measurable U := by
    apply Matrix.measurable_iff.mpr
    intro i j
    simp only [U, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mobProjection,
      Matrix.vecMulVec_apply]
    fun_prop
  have hm : Measurable (Bg.completionHS ∘ U) := (completionHS_measurable n).comp hU
  change eLpNorm ((Bg.completionHS ∘ U) ∘ q) 1 P ≤ _
  rw [eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hq]
  apply (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
  apply le_trans ?_ he
  apply eLpNorm_mono_ae hm.aestronglyMeasurable
  exact ae_of_all _ fun x => by
    change ‖Bg.completionHS (U x)‖ ≤ ‖U x‖
    rw [Real.norm_of_nonneg (show 0 ≤ Bg.completionHS _ from Real.sqrt_nonneg _),
      matrix_norm_completionHS]

end SigmaModel.FieldCouplingProof
