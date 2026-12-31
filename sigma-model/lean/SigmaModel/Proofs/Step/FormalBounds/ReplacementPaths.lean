module

public import SigmaModel.Proofs.Step.FormalBounds.ReplacementFields

/-!
# Polynomial dependence of the determinant and tangent paths (L1911, L2050–L2056)
-/

public section

namespace SigmaModel.FormalBoundsEstimates

/-- The nested scalar sums in the tangent correction are absolute at retained orders. -/
structure TangentPathSums {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (I : FormalInput G G') (U : G → FormalVec G G') : Prop where
  mixed : ∀ w, Formal.SummableThrough 7 (fun x =>
    I.prec x w • formalDot (I.ref w) (U x))
  composed : ∀ w z, Formal.SummableThrough 7 (fun v =>
    I.covRadial w v * (I.ops.cov v z • I.mixed U z))
  inner : ∀ w, Formal.SummableThrough 7 (fun z =>
    I.ops.cov w z • I.mixed U z - formalSum (fun v =>
      I.covRadial w v * (I.ops.cov v z • I.mixed U z)))
  outer : ∀ x, Formal.SummableThrough 7 (fun w =>
    (I.prec x w • formalDot (I.ref w) (U x)) *
      formalSum (fun z => I.ops.cov w z • I.mixed U z -
        formalSum (fun v => I.covRadial w v * (I.ops.cov v z • I.mixed U z))))

theorem tangentPathSums {p : BoundParams} (hc : 0 < p.c) (hB : 0 ≤ p.B)
    {U : ∀ d : BoundData p, d.X → FormalVec d.X d.X'} (hU : UniformVector fineSite U)
    (d : BoundData p) : TangentPathSums d.I (U d) := by
  have hMix := uniform_pair_kernel (uniform_kernel_transpose (uniform_prec hc hB))
    (uniform_pair_dot uniform_ref hU)
  have h := uniform_pair_kernel (uniform_cov hc hB) (uniform_pair_right (uniform_mixed hc hB hU))
  have hCov := uniform_covRadial hc hB
  have h' := uniform_formalKernel_comp hCov h
  have hin := uniform_formalKernel_reduce (uniform_formalKernel_sub h h')
  have hout := uniform_pair_kernel (uniform_prec hc hB) (uniform_pair_dot_reverse hU uniform_ref)
  exact ⟨formalKernel_reduce_summable hMix d,
    formalKernel_comp_summable hCov h d,
    formalKernel_reduce_summable (uniform_formalKernel_sub h h') d,
    formalKernel_right_summable hout hin d⟩

namespace ReplacementLine

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {I : FormalInput G G'} {c : ℝ} {σ : ℕ × ℕ → ℝ} (L : ReplacementLine I c σ)

theorem radial_curve : ScalarCurve 2 (fun t (p : G × G) => (L.input t).radial p.1 p.2) := by
  have hU : VectorCurve 0 (fun _ (p : G × G) => I.ref p.1 - I.ref p.2) := vectorCurve_const _
  have hD := L.prec_curve
  have hscale (p : G × G) : ParameterCurve 2
      (fun t => -((L.input t).prec p.1 p.2) / 2) := by
    have h := curve_mul (hD p.1 p.2) (curve_const (-1 / 2) 0)
    convert h using 1
    funext t
    ring
  exact scalarCurve_smul hscale (vectorCurve_dot hU hU)

theorem covRadial_curve :
    ScalarCurve 3 (fun t (p : G × G) => (L.input t).covRadial p.1 p.2) := by
  intro p
  apply formalCurve_formalSum
  · intro z
    exact formalCurve_smul (L.cov_curve p.1 z) (L.radial_curve (z, p.2))
  · intro t
    have h := formalKernel_comp_summable
      (uniform_realKernel (uniform_cov (p := L.params t) L.rate_pos (L.bound_nonneg t)))
      (uniform_radial (p := L.params t) L.rate_pos (L.bound_nonneg t)) (L.data t) p.1 p.2
    have h' : @Formal.SummableThrough G G' G 7 (fun z =>
        (PowerSeries.C (MvPowerSeries.C ((L.input t).ops.cov p.1 z)) : Formal G G') *
          (L.input t).radial z p.2) := h
    simpa only [formalReal_mul] using h'

theorem determinant_curve : ScalarCurve 6 (fun t x => (L.input t).covRadial x x -
    (1 / 2 : ℝ) • formalSum fun z => (L.input t).covRadial x z * (L.input t).covRadial z x) := by
  intro x
  have hsum : FormalCurve 6 (fun t => formalSum fun z =>
      (L.input t).covRadial x z * (L.input t).covRadial z x) := by
    apply formalCurve_formalSum
    · intro z
      exact formalCurve_mul (L.covRadial_curve (x, z)) (L.covRadial_curve (z, x))
    · intro t
      have h := uniform_covRadial (p := L.params t) L.rate_pos (L.bound_nonneg t)
      exact formalKernel_reduce_summable (uniform_formalKernel_mul h (uniform_formalKernel_flip h))
        (L.data t) x
  exact formalCurve_sub (formalCurve_mono (L.covRadial_curve (x, x)) (by decide))
    (formalCurve_smul (curve_const (1 / 2) 0) hsum)

private theorem mixed_curve {D : ℕ} {U : ℝ → G → FormalVec G G'} (hU : VectorCurve D U)
    (hs : ∀ t, TangentPathSums (L.input t) (U t)) :
    ScalarCurve (2 + D) (fun t => (L.input t).mixed (U t)) := by
  intro w
  apply formalCurve_formalSum
  · intro x
    have hdot : FormalCurve D (fun t => formalDot (I.ref w) (U t x)) := by
      have h := vectorCurve_dot (vectorCurve_const (fun _ : Unit => I.ref w))
        (vectorCurve_reindex hU (fun _ : Unit => x)) ()
      simpa only [Nat.zero_add] using h
    exact formalCurve_smul (L.prec_curve x w) hdot
  · exact fun t => (hs t).mixed w

theorem tangentForm_curve {D : ℕ} {U : ℝ → G → FormalVec G G'} (hU : VectorCurve D U)
    (hs : ∀ t, TangentPathSums (L.input t) (U t)) :
    ScalarCurve ((2 + D) + max (1 + (2 + D)) (3 + (1 + (2 + D))))
      (fun t => (L.input t).tangentForm (U t)) := by
  have hm := L.mixed_curve hU hs
  have hF (w z : G) : FormalCurve (1 + (2 + D))
      (fun t => (L.ops t).cov w z • (L.input t).mixed (U t) z) :=
    formalCurve_smul (L.cov_curve w z) (hm z)
  have hc (w z : G) : FormalCurve (3 + (1 + (2 + D))) (fun t => formalSum fun v =>
      (L.input t).covRadial w v * ((L.ops t).cov v z • (L.input t).mixed (U t) z)) :=
    formalCurve_formalSum (fun v => formalCurve_mul (L.covRadial_curve (w, v)) (hF v z))
      (fun t => (hs t).composed w z)
  have hin (w : G) : FormalCurve (max (1 + (2 + D)) (3 + (1 + (2 + D))))
      (fun t => formalSum fun z => (L.ops t).cov w z • (L.input t).mixed (U t) z -
        formalSum fun v =>
          (L.input t).covRadial w v * ((L.ops t).cov v z • (L.input t).mixed (U t) z)) :=
    formalCurve_formalSum (fun z => formalCurve_sub
      (formalCurve_mono (hF w z) (le_max_left _ _))
      (formalCurve_mono (hc w z) (le_max_right _ _))) (fun t => (hs t).inner w)
  have hout (x w : G) : FormalCurve (2 + D)
      (fun t => (L.input t).prec x w • formalDot (I.ref w) (U t x)) := by
    have hdot : FormalCurve D (fun t => formalDot (I.ref w) (U t x)) := by
      have h := vectorCurve_dot (vectorCurve_const (fun _ : Unit => I.ref w))
        (vectorCurve_reindex hU (fun _ : Unit => x)) ()
      simpa only [Nat.zero_add] using h
    exact formalCurve_smul (L.prec_curve x w) hdot
  intro x
  exact formalCurve_formalSum (fun w => formalCurve_mul (hout x w) (hin w))
    (fun t => (hs t).outer x)

theorem chartTangent_curve : ScalarCurve 16 (fun t => (L.input t).tangentForm (L.input t).chart) :=
  L.tangentForm_curve L.chart_curve (fun t =>
    tangentPathSums (p := L.params t) L.rate_pos (L.bound_nonneg t)
    (uniform_chart (p := L.params t) L.rate_pos L.lawful.side_pos (L.bound_nonneg t)) (L.data t))

theorem meanTangent_curve : ScalarCurve 16 (fun t => (L.input t).tangentForm (L.input t).mean) :=
  L.tangentForm_curve L.mean_curve (fun t =>
    tangentPathSums (p := L.params t) L.rate_pos (L.bound_nonneg t)
    (uniform_mean (p := L.params t) L.rate_pos L.lawful.side_pos (L.bound_nonneg t)) (L.data t))

end ReplacementLine

end SigmaModel.FormalBoundsEstimates
