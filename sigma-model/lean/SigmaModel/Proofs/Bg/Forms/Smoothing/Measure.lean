module

public import SigmaModel.Proofs.Bg.Forms.Classes.SmoothFormClass
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation

/-! Comparison of the area and Gibbs form spaces for `FormSmoothing` (L228–L241, L5735). -/

public section

open MeasureTheory SigmaModel.FormCalc

namespace SigmaModel.Bg.FormSmoothing

noncomputable section

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {n p : ℕ}
variable {μ ν : Measure (Config ι n)} {c : ENNReal}

private def reclassLp (hc : c ≠ ⊤) (h : ν ≤ c • μ) :
    Lp (Arr 𝕜 ι n p) 2 μ →L[𝕜] Lp (Arr 𝕜 ι n p) 2 ν :=
  let L : Lp (Arr 𝕜 ι n p) 2 μ →L[ℝ] Lp (Arr 𝕜 ι n p) 2 ν :=
    Lp.LpToLpOfMeasureLeSMul hc h
  LinearMap.mkContinuous
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun a v => by
        apply Lp.ext
        have ha := Measure.absolutelyContinuous_of_le_smul h
        filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul hc h (a • v),
          Lp.coeFn_LpToLpOfMeasureLeSMul hc h v, Lp.coeFn_smul a (L v),
          ha.ae_eq (Lp.coeFn_smul a v)] with q h₁ h₂ h₃ h₄
        exact h₁.trans (h₄.trans (h₃.trans (congrArg (a • ·) h₂)).symm) }
    ‖L‖ L.le_opNorm

/-- The continuous map preserving representatives under a bounded change of density. -/
def reclass (hc : c ≠ ⊤) (h : ν ≤ c • μ) :
    FormSp 𝕜 μ p →L[𝕜] FormSp 𝕜 ν p :=
  ((reclassLp hc h).comp (formSpace 𝕜 μ p).subtypeL).codRestrict (formSpace 𝕜 ν p) fun v => by
    have hv := (Measure.absolutelyContinuous_of_le_smul h).ae_le v.property
    filter_upwards [hv, Lp.coeFn_LpToLpOfMeasureLeSMul hc h v.val] with q hq he
    exact he ▸ hq

/-- The class in the new measure has the same representative almost everywhere. -/
theorem reclass_ae (hc : c ≠ ⊤) (h : ν ≤ c • μ) (v : FormSp 𝕜 μ p) :
    (reclass hc h v : Config ι n → Arr 𝕜 ι n p) =ᵐ[ν] v :=
  Lp.coeFn_LpToLpOfMeasureLeSMul hc h v.val

/-- Comparable measures have inverse reclassification maps. -/
theorem reclass_back {d : ENNReal} (hc : c ≠ ⊤) (h : ν ≤ c • μ)
    (hd : d ≠ ⊤) (h' : μ ≤ d • ν) (v : FormSp 𝕜 μ p) :
    reclass hd h' (reclass hc h v) = v :=
  Subtype.ext (Lp.ext ((reclass_ae hd h' _).trans
    ((Measure.absolutelyContinuous_of_le_smul h').ae_eq (reclass_ae hc h v))))

/-- Two form classes with the same array representative are equal. -/
theorem eq_of_isClass {v v' : FormSp 𝕜 μ p} {W : Config ι n → Idx ι n p → 𝕜}
    (h : IsClass v W) (h' : IsClass v' W) : v = v' :=
  Subtype.ext (Lp.ext (h.trans h'.symm))

/-- Reclassification sends the closed exterior graph to the new closed exterior graph. -/
theorem reclass_graph (hc : c ≠ ⊤) (h : ν ≤ c • μ) (w : ι → ℝ)
    {v : FormSp 𝕜 μ p} {t : FormSp 𝕜 μ (p + 1)}
    (ht : WithLp.toLp 2 (v, t) ∈ extGraph 𝕜 μ w p) :
    WithLp.toLp 2 (reclass hc h v, reclass hc h t) ∈ extGraph 𝕜 ν w p := by
  let L := (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).symm.toContinuousLinearMap.comp
    (((reclass (p := p) hc h).prodMap (reclass (p := p + 1) hc h)).comp
      (WithLp.prodContinuousLinearEquiv 2 𝕜 _ _).toContinuousLinearMap)
  let G := extGraph 𝕜 ν w p
  have hclosed : IsClosed
      (G.comap L.toLinearMap : Set (WithLp 2 (FormSp 𝕜 μ p × FormSp 𝕜 μ (p + 1)))) := by
    change IsClosed (L ⁻¹' (G : Set _))
    exact (Submodule.isClosed_topologicalClosure _ : IsClosed (G : Set _)).preimage L.continuous
  refine (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hclosed) ht
  rintro x ⟨a, h₁, h₂⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  have ha := Measure.absolutelyContinuous_of_le_smul h
  exact ⟨a, (reclass_ae hc h x.fst).trans (ha.ae_eq h₁),
    (reclass_ae hc h x.snd).trans (ha.ae_eq h₂)⟩

/-- On the compact spin space a positive continuous density and its reciprocal are bounded. -/
theorem continuous_density_bounds (μ : Measure (Config ι n))
    (b : C(Config ι n, ℝ)) (hb : ∀ q, 0 < b q) :
    ∃ c d : ENNReal, c ≠ ⊤ ∧ d ≠ ⊤ ∧
      μ.withDensity (fun q => ENNReal.ofReal (b q)) ≤ c • μ ∧
      μ ≤ d • μ.withDensity (fun q => ENNReal.ofReal (b q)) := by
  let bi : C(Config ι n, ℝ) := ⟨fun q => (b q)⁻¹, b.continuous.inv₀ fun q => (hb q).ne'⟩
  refine ⟨ENNReal.ofReal ‖b‖, ENNReal.ofReal ‖bi‖, ENNReal.ofReal_ne_top,
    ENNReal.ofReal_ne_top, ?_, ?_⟩
  · rw [← withDensity_const]
    exact withDensity_mono (.of_forall fun q => ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (b.norm_coe_le_norm q)))
  · rw [← withDensity_smul _ (b.continuous.measurable.ennreal_ofReal)]
    conv_lhs => rw [← withDensity_one (μ := μ)]
    refine withDensity_mono (.of_forall fun q => ?_)
    change 1 ≤ ENNReal.ofReal ‖bi‖ * ENNReal.ofReal (b q)
    rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (calc
      1 = (b q)⁻¹ * b q := (inv_mul_cancel₀ (hb q).ne').symm
      _ ≤ ‖bi‖ * b q := mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (bi.norm_coe_le_norm q)) (hb q).le)

end
end SigmaModel.Bg.FormSmoothing
