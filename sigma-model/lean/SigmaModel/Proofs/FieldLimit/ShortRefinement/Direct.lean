module

public import SigmaModel.Proofs.FieldLimit.ShortRefinement.Scales
public import SigmaModel.Proofs.FieldLimit.Increments.DirectGradient
public import SigmaModel.Proofs.Bg.Forms.Codifferential.Frame

/-! FieldShortRefinement, L8109–L8113. The microscopic test suffices when
the initial stiffness is below the target for the refinement. -/

public section

namespace SigmaModel.FieldShortRefinementAux

open MeasureTheory
open scoped ENNReal Matrix

theorem direct_case {n R p : ℕ} [NeZero R] (hn : 3 ≤ n)
    {β r B A V δ K Cd : ℝ} {f : E2 → ℝ} (hβ : 0 < β) (hr : 1 ≤ r)
    (hB : 0 < B) (hBβ : B ≤ β)
    (hf : IsFieldBV f A V) (hδ : 0 < δ) (hK : β ≤ K * B / Real.sqrt δ)
    (hCd : 0 < Cd)
    (hdir : ∃ G : (Site R R → Amb n) →L[ℝ] Amb n,
      (∀ q, G (ambient q) = fieldSpinValue β r B f q) ∧
      ∀ q, Real.sqrt (fieldGamma (pointTime β r) G G q).trace ≤
        Cd * (Real.sqrt (mobilityScale n β B))⁻¹ * (eLpNorm f 2 volume).toReal) :
    ∃ G : (Site R R → Amb n) → Amb n, ContDiff ℝ (⊤ : ℕ∞) G ∧
      eLpNorm (fun q => fieldSpinValue β r B f q - G (ambient q))
        (2 * p : ℝ≥0∞) (torusLaw β R R n) ≤
          ENNReal.ofReal (Cd ^ 2 * K * δ ^ (1 / 4 : ℝ)) * fieldBVSize f V ∧
      eLpNorm (fun q => (fieldGamma (pointTime β r) G G q).trace)
        (p : ℝ≥0∞) (torusLaw β R R n) ≤
          ENNReal.ofReal (Cd ^ 2 * K / Real.sqrt δ) * fieldBVSize f V ^ 2 := by
  obtain ⟨G, hG, hgrad⟩ := hdir
  have hμ := isProbabilityMeasure_torusLaw (n := n) (by omega) β R R
  have hθ : 0 < mobilityScale n β B := by unfold mobilityScale; positivity
  have hθinv : (mobilityScale n β B)⁻¹ = (β / B) ^ (((n : ℝ) - 2)⁻¹) := by
    rw [mobilityScale, ← Real.inv_rpow (by positivity)]
    congr 1
    field_simp
  have hbound := ratio_bound hn hB hBβ hK
  have hK₀ : 0 ≤ K := by
    have h := hK
    have hs := Real.sqrt_pos.mpr hδ
    by_contra! hneg
    have : K * B / Real.sqrt δ < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hB) hs
    linarith
  have hnorm (q : Config (Site R R) n) :
      0 ≤ (fieldGamma (pointTime β r) G G q).trace := by
    simp only [fieldGamma, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.mul_sum]
    apply mul_nonneg (by unfold pointTime; positivity)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => mul_self_nonneg _
  refine ⟨G, G.contDiff, ?_, ?_⟩
  · simp only [← hG, sub_self]
    change eLpNorm (0 : Config (Site R R) n → Amb n) _ _ ≤ _
    simp
  · have hpoint (q : Config (Site R R) n) :
        ‖(fieldGamma (pointTime β r) G G q).trace‖ ≤
          Cd ^ 2 * K / Real.sqrt δ * (eLpNorm f 2 volume).toReal ^ 2 := by
      rw [Real.norm_of_nonneg (hnorm q)]
      have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hgrad q) 2
      rw [Real.sq_sqrt (hnorm q), mul_pow, mul_pow, inv_pow, Real.sq_sqrt hθ.le,
        hθinv] at he
      refine he.trans ?_
      calc
        _ ≤ Cd ^ 2 * (K / Real.sqrt δ) * (eLpNorm f 2 volume).toReal ^ 2 := by
          gcongr
        _ = _ := by ring
    have hamb : Continuous (ambient : Config (Site R R) n → Site R R → Amb n) :=
      continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
    have hframe (a : Site R R × Fin n) :
        Continuous (fun q : Config (Site R R) n => FormCalc.frame q a) :=
      (Bg.Codifferential.smooth_ambFrame a).continuous.comp hamb
    have hcont : Continuous (fun q : Config (Site R R) n =>
        (fieldGamma (pointTime β r) G G q).trace) := by
      simp only [fieldGamma, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, mobJacobian,
        Matrix.of_apply, G.fderiv, ← Finset.mul_sum]
      apply continuous_const.mul
      apply continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun a _ => ?_
      exact ((PiLp.continuous_apply 2 _ i).comp (G.continuous.comp (hframe a))).mul
        ((PiLp.continuous_apply 2 _ i).comp (G.continuous.comp (hframe a)))
    have h := eLpNorm_le_of_ae_bound (μ := torusLaw β R R n) (p := (p : ℝ≥0∞))
      hcont.aestronglyMeasurable (ae_of_all _ hpoint)
    rw [measure_univ, ENNReal.one_rpow, one_mul] at h
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hf.2.2.1.eLpNorm_ne_top]
    gcongr
    unfold fieldBVSize
    exact le_add_right (le_add_left le_rfl)

end SigmaModel.FieldShortRefinementAux
