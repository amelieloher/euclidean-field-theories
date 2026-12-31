module

public import SigmaModel.Proofs.Spin.Output.GaussianRotation
public import SigmaModel.Proofs.Spin.Output.Rotation
public import SigmaModel.Proofs.Spin.Output.Graph
public import SigmaModel.Defs.Spin.Harmonic

/-!
# Rotation of the clipped readout for SpinOutputRegular

Paper 1, L3293–L3302 and L5218. The clipped chart at the rotated pole is
the rotation of the original chart.
-/

public section

open MeasureTheory
open scoped Matrix RealInnerProductSpace

namespace SigmaModel.SpinOutput

private theorem projection_rotate {n : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n)
    (e : Sph n) (v : Amb n) :
    Bg.spinProj (rotSpin R e) (R v) = R (Bg.spinProj e v) := by
  simp only [Bg.spinProj, rotSpin, Subtype.coe_mk, map_sub, map_smul,
    LinearIsometryEquiv.inner_map_map]

private theorem tangent_rotate {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (e : Sph n) (z : X × Fin n → ℝ) (x : X) :
    (spinChartProject (rotSpin R e) (gaussianRotation R *ᵥ z) x : Amb n) =
      R (spinChartProject e z x : Amb n) := by
  change Bg.spinProj (rotSpin R e) (WithLp.toLp 2 fun i =>
    (gaussianRotation R *ᵥ z) (x, i)) = _
  have he : (WithLp.toLp 2 fun i => (gaussianRotation R *ᵥ z) (x, i) : Amb n) =
      R (WithLp.toLp 2 fun i => z (x, i)) := by
    ext i
    exact gaussianRotation_apply R z x i
  rw [he, projection_rotate]
  rfl

theorem chart_clip_rotate {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (e : Sph n) (σ : ℝ) (z : X × Fin n → ℝ) (x : X) :
    (spinChartClip σ (spinChartProject (rotSpin R e) (gaussianRotation R *ᵥ z) x) : Amb n) =
      R (spinChartClip σ (spinChartProject e z x) : Amb n) := by
  have he := tangent_rotate R e z x
  have hn : ‖spinChartProject (rotSpin R e) (gaussianRotation R *ᵥ z) x‖ =
      ‖spinChartProject e z x‖ := by
    change ‖(spinChartProject (rotSpin R e) (gaussianRotation R *ᵥ z) x : Amb n)‖ =
      ‖(spinChartProject e z x : Amb n)‖
    rw [he, R.norm_map]
  simp only [spinChartClip, Submodule.coe_smul_of_tower, he, hn, map_smul]

/-- The spin field read from rotated Gaussian coordinates is the rotated original readout. -/
theorem chart_readout_rotate {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (e : Sph n) {g σ : ℝ} (hg : 0 ≤ g) (hσ : 0 < σ)
    (hsmall : g * (2 * σ ^ 20) < 1) (z : X × Fin n → ℝ) :
    spinChartReadAmbient (rotSpin R e) g σ (gaussianRotation R *ᵥ z) =
      rotConfig R (spinChartReadAmbient e g σ z) := by
  funext x
  apply Subtype.ext
  change (spinChartPoint (rotSpin R e) g σ
    (spinChartProject (rotSpin R e) (gaussianRotation R *ᵥ z) x) : Amb n) =
      R (spinChartPoint e g σ (spinChartProject e z x) : Amb n)
  rw [(chart_point_graph (rotSpin R e) hg hσ hsmall).1,
    (chart_point_graph e hg hσ hsmall).1]
  have hclip := chart_clip_rotate R e σ z x
  have hn : ‖spinChartClip σ (spinChartProject (rotSpin R e) (gaussianRotation R *ᵥ z) x)‖ =
      ‖spinChartClip σ (spinChartProject e z x)‖ := by
    change ‖(spinChartClip σ
      (spinChartProject (rotSpin R e) (gaussianRotation R *ᵥ z) x) : Amb n)‖ =
        ‖(spinChartClip σ (spinChartProject e z x) : Amb n)‖
    rw [hclip, R.norm_map]
  unfold Bg.spinGraphChart
  rw [map_add, map_smul]
  simp only [Submodule.coe_smul_of_tower, map_smul]
  change Real.sqrt (1 - ‖g • spinChartClip σ
      (spinChartProject (rotSpin R e) (gaussianRotation R *ᵥ z) x)‖ ^ 2) • R e +
      g • (spinChartClip σ (spinChartProject (rotSpin R e) (gaussianRotation R *ᵥ z) x) : Amb n) =
    Real.sqrt (1 - ‖g • spinChartClip σ (spinChartProject e z x)‖ ^ 2) • R e +
      g • R (spinChartClip σ (spinChartProject e z x) : Amb n)
  rw [norm_smul, norm_smul, hn, hclip]

private theorem coords_rotate {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config ((spinAux L r).Grp 1) n) (y : (spinAux L r).Grp 1) :
    D.coords (rotConfig R V) y = R (D.coords V y) := by
  unfold SpinAuxiliary.coords
  change (spinNoise D.b)⁻¹ • Bg.spinProj (rotSpin R (V 0)) (R (V y)) =
    R ((spinNoise D.b)⁻¹ • Bg.spinProj (V 0) (V y))
  rw [projection_rotate, map_smul]

private theorem rotated_array_sum {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] {n : ℕ}
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (k : X → Y → ℝ) (a : Y → Amb n) :
    gaussianRotation R *ᵥ (fun i => ∑ y, k i.1 y * a y i.2) =
      fun i => ∑ y, k i.1 y * (R (a y)) i.2 := by
  funext ⟨x, j⟩
  rw [gaussianRotation_apply]
  have he : (WithLp.toLp 2 fun i => ∑ y, k x y * a y i : Amb n) =
      ∑ y, k x y • a y := by
    ext i
    simp
  rw [he, map_sum]
  simp [map_smul]

/-- The mean of the auxiliary Gaussian transforms like its input coordinates. -/
theorem auxiliary_mean_rotate {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config ((spinAux L r).Grp 1) n) :
    D.mean (rotConfig R V) = gaussianRotation R *ᵥ D.mean V := by
  change (fun i : (spinAux L r).Grp 0 × Fin n =>
    ∑ y, D.ops.pred i.1 y * D.coords (rotConfig R V) y i.2) = _
  have h (y : (spinAux L r).Grp 1) : D.coords (rotConfig R V) y = R (D.coords V y) :=
    coords_rotate D R V y
  simp only [h]
  exact
    (rotated_array_sum R D.ops.pred (D.coords V)).symm

/-- A realized chart potential is invariant under simultaneous spin and coordinate rotation. -/
theorem auxiliary_potential_rotate {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (g : StepGrid) (V : Config ((spinAux L r).Grp 1) n)
    (hact : ∀ q, D.action (rotConfig R q) = D.action q)
    (hg : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ)
    (hsmall : spinNoise D.b * (2 * D.σ ^ 20) < 1) (z : (spinAux L r).Grp 0 × Fin n → ℝ) :
    D.potential g (rotConfig R V) (gaussianRotation R *ᵥ z) = D.potential g V z := by
  let e := SpinAuxiliary.pole V
  have hp : SpinAuxiliary.pole (rotConfig R V) = rotSpin R e := rfl
  let qv := fun i : (spinAux L r).Grp 0 × Fin n => ∑ y, D.ops.avg y i.1 * D.coords V y i.2
  have hq : (fun i : (spinAux L r).Grp 0 × Fin n =>
      ∑ y, D.ops.avg y i.1 * D.coords (rotConfig R V) y i.2) = gaussianRotation R *ᵥ qv := by
    have h (y : (spinAux L r).Grp 1) : D.coords (rotConfig R V) y = R (D.coords V y) :=
      coords_rotate D R V y
    simp only [h]
    exact (rotated_array_sum R (fun x y => D.ops.avg y x) (D.coords V)).symm
  let ζ := fun i : (spinAux L r).Grp 0 × Fin n =>
    (spinChartClip D.σ (spinChartProject e z i.1) : Amb n) i.2
  have hζ : (fun i : (spinAux L r).Grp 0 × Fin n =>
      (spinChartClip D.σ (spinChartProject (rotSpin R e) (gaussianRotation R *ᵥ z) i.1) :
        Amb n) i.2) = gaussianRotation R *ᵥ ζ := by
    funext ⟨x, i⟩
    rw [chart_clip_rotate, gaussianRotation_apply]
  have hn (x : (spinAux L r).Grp 0) :
      ‖spinChartClip D.σ (spinChartProject (rotSpin R e) (gaussianRotation R *ᵥ z) x)‖ =
        ‖spinChartClip D.σ (spinChartProject e z x)‖ := by
    change ‖(spinChartClip D.σ
      (spinChartProject (rotSpin R e) (gaussianRotation R *ᵥ z) x) : Amb n)‖ =
      ‖(spinChartClip D.σ (spinChartProject e z x) : Amb n)‖
    rw [chart_clip_rotate, R.norm_map]
  simp only [SpinAuxiliary.potential, spinChartPotentialAmbient, hp,
    chart_readout_rotate R e hg hσ hsmall, hact, hn, hq, hζ]
  have htr := transition_rotate (spinAux L r) (fun _ => g) (fun _ => D.b) 0 R
    (spinChartReadAmbient e (spinNoise D.b) D.σ z) V
  rw [htr]
  let H : Matrix ((spinAux L r).Grp 0) ((spinAux L r).Grp 0) ℝ :=
    D.ops.gram ((spinAux L r).per 0).step D.c₀
  have h := gaussianRotation_quadratic R H qv ζ
  change _ - spinChartQuadratic (spinCovCoords n H) (gaussianRotation R *ᵥ qv)
    (gaussianRotation R *ᵥ ζ) = _
  rw [h]

private noncomputable def tensorRotationMap {n l : ℕ} (R : Amb n ≃ₗᵢ[ℝ] Amb n) :
    Tensor n l →L[ℝ] Tensor n l :=
  LinearMap.toContinuousLinearMap {
    toFun := Bg.tensorRot R
    map_add' := by
      intro x y
      ext i
      simp [Bg.tensorRot, add_mul, Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      ext i
      simp [Bg.tensorRot, PiLp.smul_apply, Finset.mul_sum, mul_assoc] }

private theorem tilted_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (T : X → Y) (hT : Measurable T) (W : Y → ℝ) (hW : Measurable W) :
    (μ.tilted (W ∘ T)).map T = (μ.map T).tilted W := by
  ext s hs
  rw [Measure.map_apply hT hs, tilted_apply' _ _ (hT hs), tilted_apply' _ _ hs,
    integral_map hT.aemeasurable hW.exp.aestronglyMeasurable]
  rw [setLIntegral_map hs (by fun_prop) hT]
  rfl

/-- The auxiliary prediction transforms as a tensor under a common spin rotation. -/
theorem auxiliary_predict_rotate {L r n l : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (R : Amb n ≃ₗᵢ[ℝ] Amb n) (g : StepGrid) (V : Config ((spinAux L r).Grp 1) n)
    (hact : ∀ q, D.action (rotConfig R q) = D.action q)
    (hg : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ)
    (hsmall : spinNoise D.b * (2 * D.σ ^ 20) < 1)
    (hC : (spinCovCoords n D.ops.cov).PosSemidef)
    (hW : ∀ V : Config ((spinAux L r).Grp 1) n, Measurable (D.potential g V))
    (F : Config ((spinAux L r).Grp 0) n → Tensor n l) (hF : StronglyMeasurable F)
    (heq : ∀ q, F (rotConfig R q) = Bg.tensorRot R (F q))
    (hbound : ∃ M : ℝ, ∀ q, ‖F q‖ ≤ M)
    (hread : ∀ e : Sph n, Measurable (spinChartReadAmbient
      (X := (spinAux L r).Grp 0) e (spinNoise D.b) D.σ)) :
    D.predict g F (rotConfig R V) = Bg.tensorRot R (D.predict g F V) := by
  let X := spinAux L r
  let P := spinCovCoords n D.ops.cov
  let T := fun z : X.Grp 0 × Fin n → ℝ => gaussianRotation R *ᵥ z
  let ν := Bg.gaussianCoords (D.mean V) P
  let μ := spinChartLaw P (D.mean V) (D.potential g V)
  let μ' := spinChartLaw P (D.mean (rotConfig R V)) (D.potential g (rotConfig R V))
  have hT : Measurable T := by dsimp only [T, Matrix.mulVec, dotProduct]; fun_prop
  have hμ : μ.map T = μ' := by
    have hW' : (fun z => -D.potential g (rotConfig R V) z) ∘ T =
        fun z => -D.potential g V z := by
      funext z
      exact congrArg Neg.neg (auxiliary_potential_rotate D R g V hact hg hσ hsmall z)
    change (ν.tilted (fun z => -D.potential g V z)).map T = _
    rw [← hW', tilted_map ν T hT (fun z => -D.potential g (rotConfig R V) z) (hW _).neg]
    unfold ν
    rw [gaussianRotation_measure R _ _ hC, ← auxiliary_mean_rotate]
    rfl
  let f := F ∘ spinChartReadAmbient (SpinAuxiliary.pole V) (spinNoise D.b) D.σ
  let f' := F ∘ spinChartReadAmbient (SpinAuxiliary.pole (rotConfig R V)) (spinNoise D.b) D.σ
  have hf := hF.comp_measurable (hread (SpinAuxiliary.pole V))
  have hf' := hF.comp_measurable (hread (SpinAuxiliary.pole (rotConfig R V)))
  obtain ⟨M, hM⟩ := hbound
  let : IsZeroOrProbabilityMeasure μ := by unfold μ spinChartLaw; infer_instance
  let : IsFiniteMeasure μ := inferInstance
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable M
    (.of_forall fun z => hM _)
  change (∫ z, f' z ∂μ') = Bg.tensorRot R (∫ z, f z ∂μ)
  rw [← hμ, integral_map hT.aemeasurable hf'.aestronglyMeasurable]
  have hpoint (z : X.Grp 0 × Fin n → ℝ) : f' (T z) = tensorRotationMap R (f z) := by
    change F (spinChartReadAmbient (rotSpin R (SpinAuxiliary.pole V)) _ _
      (gaussianRotation R *ᵥ z)) = _
    rw [chart_readout_rotate R _ hg hσ hsmall, heq]
    rfl
  have heq' : (fun z => f' (T z)) = fun z => tensorRotationMap R (f z) := funext hpoint
  rw [heq']
  exact (tensorRotationMap R).integral_comp_comm hi

end SigmaModel.SpinOutput
