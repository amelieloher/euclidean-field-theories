module

public import SigmaModel.Proofs.FieldLimit.Coupling.Bracket
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Conditional Jensen in the Hilbert–Schmidt norm, L8215–L8234. -/

public section

open MeasureTheory
open scoped ENNReal Topology

namespace SigmaModel

noncomputable section

/-- Euclidean coordinates of a real matrix for its Hilbert–Schmidt norm. -/
def completionPack {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d × Fin d) := WithLp.toLp 2 fun ij => A ij.1 ij.2

theorem norm_completionPack {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖completionPack A‖ = Bg.completionHS A := by
  simp only [completionPack, EuclideanSpace.norm_eq, Bg.completionHS,
    Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs]

theorem completionPack_measurable {d : ℕ} :
    Measurable (completionPack (d := d)) := by
  unfold completionPack
  apply (PiLp.continuous_toLp 2 _).measurable.comp
  exact measurable_pi_iff.mpr fun ij => Matrix.measurable_apply

/-- Conditional expectation on matrix coordinates is contractive in mean
Hilbert–Schmidt norm. The comparison matrix is measurable in the conditioning
sigma algebra. -/
theorem conditional_HS_error_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    {d : ℕ} (A B : Ω → Matrix (Fin d) (Fin d) ℝ)
    (hA : Integrable (completionPack ∘ A) μ)
    (hB : Integrable (completionPack ∘ B) μ)
    (hBm : @Measurable Ω _ m _ (completionPack ∘ B)) :
    (∫⁻ o, ENNReal.ofReal (Bg.completionHS
      (Matrix.of (fun i j => condExp m μ (fun x => A x i j) o) - B o)) ∂μ) ≤
      ∫⁻ o, ENNReal.ofReal (Bg.completionHS (A o - B o)) ∂μ := by
  let F := completionPack ∘ A
  let G := completionPack ∘ B
  let U := condExp m μ (F - G)
  have hcoord (ij : Fin d × Fin d) :
      (fun o => U o ij) =ᵐ[μ] fun o =>
        condExp m μ (fun x => A x ij.1 ij.2) o - B o ij.1 ij.2 := by
    let L : EuclideanSpace ℝ (Fin d × Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ij
    have ha : Integrable (fun x => A x ij.1 ij.2) μ := L.integrable_comp hA
    have hb : Integrable (fun x => B x ij.1 ij.2) μ := L.integrable_comp hB
    have hmB : @StronglyMeasurable Ω ℝ _ m (fun x => B x ij.1 ij.2) :=
      (L.continuous.measurable.comp hBm).stronglyMeasurable
    have h := L.comp_condExp_comm (m := m) (hA.sub hB)
    have he : L ∘ (F - G) = (fun x => A x ij.1 ij.2) - (fun x => B x ij.1 ij.2) := by
      funext x
      change (F x - G x) ij = _
      rfl
    rw [he] at h
    refine h.trans ((condExp_sub ha hb m).trans ?_)
    rw [condExp_of_stronglyMeasurable hm hmB hb]
    rfl
  have hU : (fun o => completionPack (Matrix.of (fun i j =>
      condExp m μ (fun x => A x i j) o) - B o)) =ᵐ[μ] U := by
    filter_upwards [ae_all_iff.mpr hcoord] with o ho
    ext ij
    exact (ho ij).symm
  have hFG (o : Ω) : completionPack (A o - B o) = (F - G) o := rfl
  simp_rw [← norm_completionPack]
  have he : (fun o => ENNReal.ofReal ‖completionPack (Matrix.of (fun i j =>
      condExp m μ (fun x => A x i j) o) - B o)‖) =ᵐ[μ]
      fun o => ENNReal.ofReal ‖U o‖ := by
    filter_upwards [hU] with o ho
    rw [ho]
  rw [lintegral_congr_ae he]
  simp_rw [hFG]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.norm
      (ae_of_all _ fun _ => norm_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (hA.sub hB).norm
      (ae_of_all _ fun _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (integral_norm_condExp_le (F - G))

/-- Transfer an integrated bracket error through the mesh conditioning.
The approximation error of the conditional covariance itself tends to zero. -/
theorem mesh_completion_discrepancy {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ℕ}
    (F : ℕ → Filtration ℕ mΩ)
    (A H B : (m : ℕ) → Fin (m + 1) → Ω → Matrix (Fin d) (Fin d) ℝ)
    (D : ℝ) (hD : 0 ≤ D)
    (hH : ∀ m k, Integrable (completionPack ∘ H m k) μ)
    (hB : ∀ m k, Integrable (completionPack ∘ B m k) μ ∧
      @Measurable Ω _ (F m k.val) _ (completionPack ∘ B m k))
    (hbudget : ∀ m, (∑ k, ∫⁻ o, ENNReal.ofReal (Bg.completionHS
      (H m k o - B m k o)) ∂μ) ≤ ENNReal.ofReal D)
    (hlim : Filter.Tendsto (fun m => ∑ k, ∫⁻ o, ENNReal.ofReal (Bg.completionHS
      (A m k o - Matrix.of (fun i j => condExp (F m k.val) μ
        (fun x => H m k x i j) o))) ∂μ) Filter.atTop (𝓝 0)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ m in Filter.atTop,
      (∑ k, ∫⁻ o, ENNReal.ofReal (Bg.completionHS
        (A m k o - B m k o)) ∂μ) ≤ ENNReal.ofReal (D + η) := by
  intro η hη
  let C (m : ℕ) (k : Fin (m + 1)) (o : Ω) :=
    Matrix.of (fun i j => condExp (F m k.val) μ (fun x => H m k x i j) o)
  have hsmall : ∀ᶠ m in Filter.atTop,
      (∑ k, ∫⁻ o, ENNReal.ofReal (Bg.completionHS (A m k o - C m k o)) ∂μ) ≤
        ENNReal.ofReal η :=
    hlim.eventually_le_const (ENNReal.ofReal_pos.mpr hη)
  filter_upwards [hsmall] with m hm
  have hC (k : Fin (m + 1)) : Measurable (C m k) := by
    apply Matrix.measurable_iff.mpr
    intro i j
    exact (stronglyMeasurable_condExp.measurable).mono ((F m).le k.val) le_rfl
  have hB' (k : Fin (m + 1)) : Measurable (B m k) := by
    apply Matrix.measurable_iff.mpr
    intro i j
    exact ((EuclideanSpace.proj (i, j)).continuous.measurable.comp
      ((hB m k).2.mono ((F m).le k.val) le_rfl))
  have hmeas (k : Fin (m + 1)) :
      Measurable (fun o => ENNReal.ofReal (Bg.completionHS (C m k o - B m k o))) := by
    apply Measurable.ennreal_ofReal
    apply (FieldCouplingProof.completionHS_measurable d).comp
    apply Matrix.measurable_iff.mpr
    intro i j
    simp only [Matrix.sub_apply]
    exact (Matrix.measurable_iff.mp (hC k) i j).sub (Matrix.measurable_iff.mp (hB' k) i j)
  calc
    _ ≤ ∑ k, ((∫⁻ o, ENNReal.ofReal (Bg.completionHS (A m k o - C m k o)) ∂μ) +
        ∫⁻ o, ENNReal.ofReal (Bg.completionHS (C m k o - B m k o)) ∂μ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [← lintegral_add_right _ (hmeas k)]
      apply lintegral_mono
      intro o
      change ENNReal.ofReal (Bg.completionHS (A m k o - B m k o)) ≤
        ENNReal.ofReal (Bg.completionHS (A m k o - C m k o)) +
          ENNReal.ofReal (Bg.completionHS (C m k o - B m k o))
      rw [← ENNReal.ofReal_add
        (show 0 ≤ Bg.completionHS _ from Real.sqrt_nonneg _)
        (show 0 ≤ Bg.completionHS _ from Real.sqrt_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have he : A m k o - B m k o = (A m k o - C m k o) + (C m k o - B m k o) := by abel
      rw [he]
      exact Bg.GaussCompletion.completionHS_add _ _
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal D := by
      rw [Finset.sum_add_distrib]
      apply add_le_add hm
      apply le_trans (Finset.sum_le_sum fun k _ => ?_) (hbudget m)
      exact conditional_HS_error_le μ _ ((F m).le k.val) _ _ (hH m k) (hB m k).1 (hB m k).2
    _ = _ := by rw [add_comm, ← ENNReal.ofReal_add hD hη.le]

end

end SigmaModel
