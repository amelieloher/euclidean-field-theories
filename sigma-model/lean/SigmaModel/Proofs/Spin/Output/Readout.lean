module

public import SigmaModel.Proofs.Spin.Output.Graph
public import SigmaModel.Defs.Spin.Auxiliary

/-!
# Readout at fixed pole for SpinOutputRegular

Paper 1, L3293–L3302 and L5212–L5216. On the positive hemisphere, the
auxiliary output is recovered from its scaled tangent coordinates.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinOutput

private theorem project_idem {n : ℕ} (e : Sph n) (u : Amb n) :
    project e (project e u) = project e u := by
  apply Subtype.ext
  change Bg.spinProj (e : Amb n) (project e u : Amb n) = _
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (project e u).property
  simp [Bg.spinProj, h]

private theorem chart_project_scaled {X : Type} {n : ℕ} (e : Sph n)
    (g : ℝ) (v : Config X n) (x : X) :
    spinChartProject e (fun i : X × Fin n => (g • Bg.spinProj e (v i.1) : Amb n) i.2) x =
      g • project e (v x) := by
  have he : (WithLp.toLp 2 (fun j : Fin n => (g • Bg.spinProj e (v x) : Amb n) j) : Amb n) =
      g • Bg.spinProj e (v x) := by
    ext j
    rfl
  apply Subtype.ext
  change Bg.spinProj e (WithLp.toLp 2 fun j : Fin n =>
    (g • Bg.spinProj e (v x) : Amb n) j) = _
  rw [he]
  change (project e (g • (project e (v x) : Amb n)) : Amb n) = _
  rw [map_smul, project_idem]

/-- The fixed-pole output map inverts the readout when the cutoff is on its plateau. -/
theorem outputAt_eq {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (V : Config ((spinAux L r).Grp 1) n) {e : Sph n}
    (he : e = V 0) (hg : 0 < spinNoise D.b) (hσ : 0 < D.σ)
    (hpos : ∀ x, 0 < inner ℝ (e : Amb n) (V x : Amb n))
    (hclip : ∀ x, (spinNoise D.b)⁻¹ * ‖project e (V x)‖ ≤ D.σ ^ 20) :
    D.outputAt e (fun i => D.coords V i.1 i.2) = V := by
  classical
  funext x
  by_cases hx : x = 0
  · subst x
    simp [SpinAuxiliary.outputAt, he]
  rw [SpinAuxiliary.outputAt, ite_eq_right hx]
  have hproj : spinChartProject e (fun i => D.coords V i.1 i.2) x =
      (spinNoise D.b)⁻¹ • project e (V x) := by
    have h := chart_project_scaled e (spinNoise D.b)⁻¹ V x
    simpa only [SpinAuxiliary.coords, SpinAuxiliary.pole, he] using h
  unfold spinChartReadAmbient
  rw [hproj]
  have hclip' : ‖(spinNoise D.b)⁻¹ • project e (V x)‖ ≤ D.σ ^ 20 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg.le)]
    exact hclip x
  have hpoint : spinNoise D.b •
      spinChartClip D.σ ((spinNoise D.b)⁻¹ • project e (V x)) = project e (V x) := by
    rw [(clip_properties e hσ).2.2 _ hclip', smul_smul, mul_inv_cancel₀ hg.ne', one_smul]
  apply Subtype.ext
  simp only [spinChartPoint, hpoint, graph_inverse e (V x) (hpos x), (V x).property,
    dite_eq_left]

/-- A chord of length less than one lies in the pole's positive hemisphere. -/
theorem inner_of_short_chord {n : ℕ} (e v : Sph n) (h : ‖(v : Amb n) - e‖ < 1) :
    0 < inner ℝ (e : Amb n) (v : Amb n) := by
  have hn : ‖(v : Amb n) - e‖ ^ 2 = 2 - 2 * inner ℝ (e : Amb n) (v : Amb n) := by
    rw [norm_sub_sq_real, real_inner_comm (v : Amb n) e]
    simp
    ring
  nlinarith [norm_nonneg ((v : Amb n) - e)]

/-- The length of a tangent projection is bounded by the chord from the pole. -/
theorem project_le_chord {n : ℕ} (e v : Sph n) :
    ‖project e v‖ ≤ ‖(v : Amb n) - e‖ := by
  have he : project e e = 0 := by
    apply Subtype.ext
    change Bg.spinProj (e : Amb n) e = 0
    simp [Bg.spinProj]
  simpa only [map_sub, he, sub_zero] using project_norm_le e ((v : Amb n) - e)

/-- Each clipped tangent coordinate is a smooth function of the Gaussian coordinates. -/
theorem chart_project_smooth {X : Type} [Fintype X] {n : ℕ} (e : Sph n) (x : X) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Fin n → ℝ => spinChartProject e z x) := by
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun z : X × Fin n → ℝ => project e (WithLp.toLp 2 fun j => z (x, j)))
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Fin n → ℝ => fun j : Fin n => z (x, j)) :=
    contDiff_pi.mpr fun _ => by fun_prop
  exact (project e).contDiff.comp (L.contDiff.comp h)

/-- The graph readout is smooth as an ambient array. -/
theorem chart_readout_smooth {X : Type} [Fintype X] {n : ℕ} (e : Sph n) {g σ : ℝ}
    (hg : 0 ≤ g) (hσ : 0 < σ) (hsmall : g * (2 * σ ^ 20) < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : X × Fin n → ℝ =>
      Bg.ambientConfig (spinChartReadAmbient e g σ z)) := by
  apply contDiff_pi.mpr
  intro x
  exact (chart_point_graph e hg hσ hsmall).2.comp (chart_project_smooth e x)

/-- The output readout with the central site fixed is smooth as an ambient array. -/
theorem fixed_outputAt_smooth {L r n : ℕ} [NeZero L] (D : SpinAuxiliary L r n)
    (e : Sph n) (hg : 0 ≤ spinNoise D.b) (hσ : 0 < D.σ)
    (hsmall : spinNoise D.b * (2 * D.σ ^ 20) < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w => Bg.ambientConfig (D.outputAt e w)) := by
  apply contDiff_pi.mpr
  intro y
  by_cases hy : y = 0
  · simp only [Bg.ambientConfig, SpinAuxiliary.outputAt, hy, ite_true]
    exact contDiff_const
  · simpa only [Bg.ambientConfig, SpinAuxiliary.outputAt, hy, ite_false] using
      (show ContDiff ℝ (⊤ : ℕ∞) (fun w => (spinChartReadAmbient e
        (spinNoise D.b) D.σ w y : Amb n)) from contDiff_pi.mp
          (chart_readout_smooth e hg hσ hsmall) y)

theorem chart_readout_measurable {X : Type} [Fintype X] {n : ℕ} (e : Sph n) {g σ : ℝ}
    (hg : 0 ≤ g) (hσ : 0 < σ) (hsmall : g * (2 * σ ^ 20) < 1) :
    Measurable (spinChartReadAmbient (X := X) e g σ) := by
  apply Continuous.measurable
  apply continuous_pi
  intro x
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  exact continuous_pi_iff.mp (chart_readout_smooth (X := X) e hg hσ hsmall).continuous x

end SigmaModel.SpinOutput
