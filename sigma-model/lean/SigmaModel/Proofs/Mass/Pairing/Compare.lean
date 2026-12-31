module

public import SigmaModel.Statements.Mass.Angles
public import SigmaModel.Proofs.Mass.Pairing.GraphResidual
public import SigmaModel.Proofs.Bg.Forms.Hodge.Scalar
public import SigmaModel.Proofs.Bg.Forms.Classes.FieldClass

/-! MassAnglePairingCompare, L6377–L6379: contraction of the graph residual
and of the projection off constants. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel

open FormCalc Bg

namespace MassPairingProof

theorem const_norm_one {ι : Type} [Fintype ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ] :
    ‖funCls (𝕜 := ℂ) μ (fun _ => 1)‖ = 1 := by
  have h := FiniteGap.funCls_isClass (μ := μ) (F := fun _ => (1 : ℂ)) contDiff_const
  change IsClass (funCls (𝕜 := ℂ) μ (fun _ => 1)) (fun _ => funArr 1) at h
  have he := ((FieldClass.proof ℂ ι n 0 μ).2.1 _ _ _ _ h h).2
  rw [inner_self_eq_norm_sq_to_K] at he
  have hs : ((‖funCls (𝕜 := ℂ) μ (fun _ => 1)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    simpa [funArr] using he
  have hr := congrArg Complex.re hs
  simp only [Complex.ofReal_re, Complex.one_re] at hr
  nlinarith [norm_nonneg (funCls (𝕜 := ℂ) μ (fun _ => 1))]

theorem pairing_contraction {ι : Type} [Fintype ι] {n : ℕ}
    (μ : Measure (Config ι n)) [IsProbabilityMeasure μ] (z : ℝ)
    (g f : FormSp ℂ μ 0) :
    (massPairing μ z f f).re - (massPairing μ z g f).re ≤ ‖g - f‖ * ‖f‖ := by
  have hbound (v : FormSp ℂ μ 0) (hv : ‖v‖ ≤ ‖f‖) :
      (⟪f, v⟫_ℂ).re - (⟪g, v⟫_ℂ).re ≤ ‖g - f‖ * ‖f‖ := by
    rw [← Complex.sub_re, ← inner_sub_left]
    calc
      _ ≤ ‖⟪f - g, v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖f - g‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ _ := by rw [norm_sub_rev f g]; exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  by_cases hz : 0 < z
  · simp only [massPairing, ite_eq_left hz]
    exact hbound _ (norm_graph_residual_le _ _)
  · simp only [massPairing, ite_eq_right hz]
    let e : FormSp ℂ μ 0 := funCls μ fun _ => 1
    let v := f - ⟪e, f⟫_ℂ • e
    have hv : ‖v‖ ≤ ‖f‖ := by
      have he : ‖e‖ = 1 := const_norm_one μ
      have hp : v = (ℂ ∙ e)ᗮ.starProjection f := by
        rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton _ he]
      rw [hp]
      exact (ℂ ∙ e)ᗮ.norm_starProjection_apply_le _
    have hf : ⟪f, v⟫_ℂ = ⟪f, f⟫_ℂ - ⟪f, e⟫_ℂ * ⟪e, f⟫_ℂ := by
      simp [v, inner_sub_right, inner_smul_right, mul_comm]
    have hg : ⟪g, v⟫_ℂ = ⟪g, f⟫_ℂ - ⟪g, e⟫_ℂ * ⟪e, f⟫_ℂ := by
      simp [v, inner_sub_right, inner_smul_right, mul_comm]
    simpa only [e, hf, hg] using hbound v hv

end MassPairingProof

theorem MassAnglePairingCompare.proof : MassAnglePairingCompare.Stmt := by
  intro n hn β R _ _ _ z _ μ g f
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  exact MassPairingProof.pairing_contraction μ z g f

end SigmaModel

