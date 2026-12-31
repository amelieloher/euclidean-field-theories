module

public import SigmaModel.Proofs.FieldLimit.CellResidual.Projection
public import SigmaModel.Proofs.FieldLimit.CellResidual.Gradient
public import SigmaModel.Proofs.Screen.Interior.Labels

/-! Cell fibre estimate and measurability for FieldLiftCellResidual, L8019–L8023. -/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace SigmaModel.FieldCellResidual

open FormCalc MobResidualProof

variable {R n L : ℕ} [NeZero L]

/-- The cell gradient projection of an exterior-dependent rotation agrees
with the projection at its frozen exterior value. -/
theorem projection_freeze (β : ℝ) (Q : Finset (Site R R))
    (u : Amb n) (V : Config (Site R R) n → Amb n)
    (hV : ∀ η η', Set.EqOn η η' (Q : Set (Site R R))ᶜ → V η = V η')
    (η : Config (Site R R) n) :
    pointProjection β Q (fun q => rotArr (fun _ => (1 : ℝ))
      (fun _ => Matrix.vecMulVec u (V q) - Matrix.vecMulVec (V q) u) q) η =
      pointProjection β Q (rotArr (fun _ => (1 : ℝ))
        (fun _ => Matrix.vecMulVec u (V η) - Matrix.vecMulVec (V η) u)) η := by
  unfold pointProjection boxCls
  congr 2
  funext q I
  have he : V (glue Q q η) = V η := hV _ _ fun x hx => glue_of_notMem q η hx
  simp only [boxArr, he]

/-- Rescaling the projected residual gives the normalized trial error. -/
theorem normalized_residual (hn : 0 < n) (ρ : ℝ → ℝ) (c β : ℝ) (B : ℕ → ℝ)
    (j : ℕ) (a : Site R R) (hfit : L ^ j ≤ R)
    (hy : ContDiff ℝ (↑(⊤ : ℕ∞)) (mobDirection (n := n) (L := L) ρ c B j))
    (η : Config (Site R R) n) (A : Matrix (Fin n) (Fin n) ℝ) (E : ℝ)
    (ht : 0 < B j / β * (square a (L ^ j)).card)
    (hres : (‖(mobResidualPair β (square a (L ^ j)) η A none).fst -
      mobResidualTrial (L := L) ρ c B β j a η A‖ ^ 2 +
      ‖(mobResidualPair β (square a (L ^ j)) η A none).snd‖ ^ 2) /
      (B j / β * (square a (L ^ j)).card) ≤ E) :
    let Q := square a (L ^ j)
    let ν := condLaw β Q η
    let t := Real.sqrt (B j / β * Q.card)
    let v := Matrix.toEuclideanLin A (mobRightDir a (L ^ j) η)
    let F := fun q => ⟪v, mobBoxDirection (L := L) ρ c B j a q⟫_ℝ
    ‖t⁻¹ • pointProjection β Q (rotArr (fun _ => (1 : ℝ)) (fun _ => A)) η -
      t • cls ν (gradArray F)‖ ^ 2 ≤ E := by
  intro Q ν t v F
  let : IsProbabilityMeasure ν := isProbabilityMeasure_condLaw hn β Q η
  let T := B j / β * (Q.card : ℝ)
  let Y := cls ν (gradArray F)
  let P := pointProjection β Q (rotArr (fun _ => (1 : ℝ)) (fun _ => A)) η
  have htpos : 0 < t := Real.sqrt_pos.mpr ht
  have ht2 : t ^ 2 = T := Real.sq_sqrt ht.le
  have hy' : ContDiff ℝ (↑(⊤ : ℕ∞)) (mobBoxDirection (n := n) (L := L) ρ c B j a) := by
    rw [boxDirection_eq ρ c B j a hfit]
    exact hy.comp (cellRead a hfit).contDiff
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F := ContDiff.inner ℝ contDiff_const hy'
  have hY := (pointGradientSpan ν).smul_mem T (gradient_mem_span ν F hF)
  have hproj : ‖P - T • Y‖ ≤ ‖(mobResidualPair β Q η A none).fst - T • Y‖ :=
    residual_projection_le hn β Q η A (T • Y) hY
  change (‖(mobResidualPair β Q η A none).fst - T • Y‖ ^ 2 +
    ‖(mobResidualPair β Q η A none).snd‖ ^ 2) / T ≤ E at hres
  have hsmall : ‖P - T • Y‖ ^ 2 / T ≤ E := by
    refine (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hproj 2) ht.le).trans ?_
    exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) ht.le).trans hres
  have hs : t⁻¹ * T = t := by
    rw [← ht2]
    field_simp
  have he : t⁻¹ • (P - T • Y) = t⁻¹ • P - t • Y := by
    rw [smul_sub, smul_smul, hs]
  change ‖t⁻¹ • P - t • Y‖ ^ 2 ≤ E
  rw [← he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le),
    mul_pow, inv_pow, ht2, ← div_eq_inv_mul]
  exact hsmall

/-- Constant rotations have square-integrable arrays for every finite spin law. -/
theorem rotation_array_memLp {ι : Type} [Fintype ι] {d : ℕ}
    (ν : Measure (Config ι d)) [IsFiniteMeasure ν] (A : Matrix (Fin d) (Fin d) ℝ) :
    MemLp (fun q => arr (rotArr (fun _ => (1 : ℝ)) (fun _ => A) q)) 2 ν := by
  have hc : Continuous (fun q : Config ι d => rotArr (fun _ => (1 : ℝ)) (fun _ => A) q) := by
    apply continuous_pi
    intro I
    simp only [rotArr, oneArr, one_mul, RCLike.ofReal_real_eq_id]
    exact (PiLp.continuous_apply 2 _ (I 0).2).comp
      ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp (continuous_apply (I 0).1)))
  have ha : Continuous (fun v : Idx ι d 1 → ℝ => arr v) := by
    unfold arr
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I =>
      continuous_const.mul (continuous_apply I))
  exact (ha.comp hc).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The residual norm on a cell is measurable when the rotation coefficient is
a measurable exterior function and the scalar trial is smooth. -/
theorem measurable_cell_residual [NeZero R] (hn : 0 < n) (β t : ℝ) (Q : Finset (Site R R))
    (F : (Q → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F)
    (u : Amb n) (V : Config (Site R R) n → Amb n) (hVm : Measurable V)
    (hV : ∀ η η', Set.EqOn η η' (Q : Set (Site R R))ᶜ → V η = V η') :
    Measurable fun η =>
      ‖t⁻¹ • pointProjection β Q (fun q => rotArr (fun _ => (1 : ℝ))
        (fun _ => Matrix.vecMulVec u (V q) - Matrix.vecMulVec (V q) u) q) η -
        t • cls (condLaw β Q η) (gradArray F)‖ := by
  let κ := ScreenInterior.conditionalKernel hn β Q
  have hκ (η : Config (Site R R) n) : IsFiniteMeasure (κ η) := by
    change IsFiniteMeasure (condLaw β Q η)
    let := isProbabilityMeasure_condLaw hn β Q η
    infer_instance
  let A (η : Config (Site R R) n) := Matrix.vecMulVec u (V η) - Matrix.vecMulVec (V η) u
  let W (z : Config (Site R R) n × Config Q n) := gradArray F z.2
  let Z (z : Config (Site R R) n × Config Q n) :=
    rotArr (fun _ => (1 : ℝ)) (fun _ => A z.1) z.2
  have hAm : Measurable A := by
    apply Measurable.sub
    · exact (continuous_const.matrix_vecMulVec
        (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))).measurable.comp hVm
    · exact ((PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ)).matrix_vecMulVec
        continuous_const).measurable.comp hVm
  have hZ : Measurable Z := by
    apply Measurable.of_eval
    intro I
    simp only [Z, rotArr, oneArr, one_mul, RCLike.ofReal_real_eq_id]
    change Measurable (fun z : Config (Site R R) n × Config Q n =>
      ∑ i, A z.1 (I 0).2 i * (z.2 (I 0).1 : Amb n) i)
    exact Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply i).comp (measurable_pi_apply (I 0).2)).comp
        (hAm.comp measurable_fst)).mul
        ((PiLp.continuous_apply 2 _ i).measurable.comp
          (measurable_subtype_coe.comp ((measurable_pi_apply (I 0).1).comp measurable_snd)))
  have hZ₂ (η : Config (Site R R) n) :
      MemLp (fun q => arr (Z (η, q))) 2 (κ η) := by
    let := hκ η
    exact rotation_array_memLp (κ η) (A η)
  have hW₂ (η : Config (Site R R) n) :
      MemLp (fun q => arr (W (η, q))) 2 (κ η) := by
    let := hκ η
    exact gradArray_memLp (κ η) F hF
  have h := FieldLiftSums.measurable_gradient_residual_norm κ hκ W Z
    ((continuous_gradArray F hF).measurable.comp measurable_snd) hZ hW₂ hZ₂ t t⁻¹
  have he (η : Config (Site R R) n) :
      boxArr Q (rotArr (fun _ => (1 : ℝ)) (fun _ => A η)) η = fun q => Z (η, q) := by
    funext q I
    simp [Z, boxArr, rotArr, oneArr, glue_of_mem q η (I 0).1.property]
  convert h using 1
  funext η
  rw [projection_freeze β Q u V hV]
  unfold pointProjection boxCls
  let : CompleteSpace (pointGradientSpan (κ η)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  change ‖t⁻¹ • (pointGradientSpan (κ η)).starProjection
    (cls (κ η) (boxArr Q (rotArr (fun _ => (1 : ℝ)) (fun _ => A η)) η)) -
    t • cls (κ η) (gradArray F)‖ = _
  rw [he]
  exact norm_sub_rev _ _

end SigmaModel.FieldCellResidual
