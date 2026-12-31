module

public import KPZ.Statements.Sec05.HelfferSjostrand
import KPZ.Proofs.Foundations.Flow.SmoothedHeight.Calculus
import KPZ.Proofs.Foundations.Flow.Tools.HeightMean
import KPZ.Proofs.Sec08.MomentKernels.Potential
import KPZ.Proofs.Sec05.HelfferSjostrand.Source.DriftLimit
import KPZ.Proofs.Sec05.HelfferSjostrand.Source.Time
import KPZ.Proofs.Sec05.HelfferSjostrand.Source.Transport

/-!
# The maximiser equation

Equation (2.6) follows from the one-position drift in Lemma 5.2 and the initial heat
transport. The source has zero mass and total variation bounded by twice the energy.
-/

open Filter MeasureTheory Set
open scoped ENNReal Interval Laplacian Topology

namespace KPZ.HelfferSjostrand.Source

private theorem centered_potential {m : Measure Plane} [IsProbabilityMeasure m]
    {w : Plane → ℝ} (hw : Continuous w) {C : ℝ} (hb : ∀ x, 0 ≤ w x ∧ w x ≤ C) :
    let k (y : Plane) := ∫ z, w (y - z) ∂m
    let E := ∫ y, k y ∂m
    Integrable (fun y => k y - E) m ∧
      (∫ y, (k y - E) ∂m) = 0 ∧ (∫ y, |k y - E| ∂m) ≤ 2 * E := by
  dsimp only
  let k (y : Plane) := ∫ z, w (y - z) ∂m
  let E := ∫ y, k y ∂m
  change Integrable (fun y => k y - E) m ∧
    (∫ y, (k y - E) ∂m) = 0 ∧ (∫ y, |k y - E| ∂m) ≤ 2 * E
  have hm : StronglyMeasurable (fun p : Plane × Plane => w (p.1 - p.2)) :=
    (hw.comp (continuous_fst.sub continuous_snd)).measurable.stronglyMeasurable
  have hk : StronglyMeasurable k := hm.integral_prod_right'
  have hn (y : Plane) : 0 ≤ k y := integral_nonneg fun z => (hb (y - z)).1
  have hmone : m.real Set.univ = 1 := by simp [Measure.real]
  have hC (y : Plane) : k y ≤ C := by
    have hi : Integrable (fun z => w (y - z)) m := by
      apply Integrable.mono' (integrable_const C)
        (hw.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      exact ae_of_all _ fun z => by
        change ‖w (y - z)‖ ≤ C
        rw [Real.norm_of_nonneg (hb (y - z)).1]
        exact (hb (y - z)).2
    simpa only [integral_const, hmone, one_smul] using
      integral_mono hi (integrable_const C) (fun z => (hb (y - z)).2)
  have hi : Integrable k m :=
    Integrable.mono' (integrable_const C) hk.aestronglyMeasurable
      (ae_of_all _ fun y => by simpa only [Real.norm_of_nonneg (hn y)] using hC y)
  have he : 0 ≤ E := integral_nonneg hn
  have hq := hi.sub (integrable_const E)
  refine ⟨hq, ?_, ?_⟩
  · rw [integral_sub hi (integrable_const E), integral_const, hmone, one_smul]
    exact sub_self E
  · calc
      (∫ y, |k y - E| ∂m) ≤ ∫ y, (k y + E) ∂m := by
        apply integral_mono hq.abs (hi.add (integrable_const E))
        intro y
        change |k y - E| ≤ k y + E
        rw [abs_le]
        constructor <;> linarith only [hn y, he]
      _ = 2 * E := by
        rw [integral_add hi (integrable_const E), integral_const, hmone, one_smul]
        exact (two_mul E).symm

end KPZ.HelfferSjostrand.Source

/-- The source in (2.6) has zero mass and total variation at most twice the energy. -/
public theorem KPZ.maximiserSource : KPZ.MaximiserSource.Stmt := by
  intro η d v l hd hv hdl hlt h hh x s hs
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let : IsProbabilityMeasure (KPZ.maximiser s h x) :=
    (KPZ.Foundations.smoothedHeightCalculus h
      (KPZ.Foundations.Tools.bounded_of_periodic hl hlt hh) s hs).1 x
  exact KPZ.HelfferSjostrand.Source.centered_potential
    (KPZ.moments_continuous_periodized_pairPotential η hd hl)
    (KPZ.moments_periodized_pairPotential_bounds η hd hv hl hdl)

/-- The maximiser satisfies (2.6) against smooth periodic tests at smooth heights. -/
public theorem KPZ.maximiserEquation : KPZ.MaximiserEquation.Stmt := by
  intro η d v l hd hv hdl hlt Ω _ P _ ξ hξ h hh hhs a ha hap s hs
  let m := KPZ.maximiser s h 0
  let w := KPZ.torusPotential η d v l
  let S := KPZ.pairing η d v l m m
  let F (r : ℝ) := ∫ y, a y ∂KPZ.maximiser r h 0
  let E (T : ℝ) := ∫ ω, ∫ y, a y ∂KPZ.maximiser s (KPZ.flow η d v ξ 0 T h ω) 0 ∂P
  let U (T : ℝ) := ∫ y, KPZ.freeTransfer l s (s + T)
    (fun X : Fin 1 → KPZ.Plane => a (X 0)) (fun _ => y) ∂KPZ.maximiser (s + T) h 0
  let J := ∫ y, (Δ a y / 2 + fderiv ℝ h y (gradient a y)) ∂m
  let Q := ∫ y, a y * ((∫ z, w (y - z) ∂m) - S) ∂m
  let R (T : ℝ) :=
    let m' t ω := KPZ.maximiser (s + T - t) (KPZ.flow η d v ξ 0 t h ω) 0
    ∫ t in (0 : ℝ)..T, ∫ ω, ∫ y,
      (KPZ.pairing η d v l (m' t ω) (m' t ω) - (∫ z, w (y - z) ∂m' t ω)) *
        KPZ.freeTransfer l s (s + T - t) (fun X : Fin 1 → KPZ.Plane => a (X 0))
          (fun _ => y) ∂m' t ω ∂P
  have hl : 0 < l := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  obtain ⟨C, hC⟩ := KPZ.Foundations.Tools.bounded_of_periodic
    (h := ⟨a, ha.continuous⟩) hl hlt hap
  obtain ⟨B, hB⟩ := KPZ.Foundations.Tools.bounded_of_periodic hl hlt hh
  have hdF := KPZ.HelfferSjostrand.Source.maximiser_time_covariance hs
    (fun y => (le_abs_self _).trans (hB y)) ha.continuous.measurable hC (0 : KPZ.Plane)
  dsimp only at hdF
  let A := (((∫ y, (‖y - (0 : KPZ.Plane)‖ ^ 2 * a y) ∂m) -
    (∫ y, a y ∂m) * (∫ y, ‖y - (0 : KPZ.Plane)‖ ^ 2 ∂m)) / (2 * s ^ 2))
  have hA : HasDerivAt F A s := hdF
  let b := A - J - Q
  refine ⟨b, ?_, hA.congr_deriv (by change A = b + J + Q; unfold b; ring)⟩
  have hDrift (T : ℝ) (hT : 0 ≤ T) := KPZ.HelfferSjostrand.Source.one_position_drift
    η hd hv hdl hlt P ξ hξ h hh hs hT a ha.continuous.measurable hap hC
  have hpos : ∀ᶠ T : ℝ in 𝓝[Set.Ioi 0] 0, 0 < T := self_mem_nhdsWithin
  refine ⟨hpos.mono fun T hT => (hDrift T hT.le).1, ?_⟩
  have h₁ : Tendsto (fun T : ℝ => T⁻¹ * (F (s + T) - F s)) (𝓝[Set.Ioi 0] 0) (𝓝 A) := by
    simpa only [smul_eq_mul] using hA.tendsto_slope_zero_right
  have h₂ : Tendsto (fun T : ℝ => T⁻¹ * (F (s + T) - U T)) (𝓝[Set.Ioi 0] 0) (𝓝 J) :=
    KPZ.HelfferSjostrand.Source.transport_limit hl hlt hs ha hap hhs hh
  have h₃ : Tendsto (fun T : ℝ => T⁻¹ * R T) (𝓝[Set.Ioi 0] 0) (𝓝 (-Q)) := by
    have H := KPZ.HelfferSjostrand.Source.integrated_drift_limit
      η hd hv hdl hlt P ξ hξ h hh hs a ha.continuous hap
    change Tendsto (fun T : ℝ => T⁻¹ * R T) (𝓝[Set.Ioi 0] 0)
      (𝓝 (∫ y, (S - (∫ z, w (y - z) ∂m)) * a y ∂m)) at H
    have he (y : KPZ.Plane) : (S - (∫ z, w (y - z) ∂m)) * a y =
        -(a y * ((∫ z, w (y - z) ∂m) - S)) := by ring
    simp_rw [he, integral_neg] at H
    exact H
  have H := (h₁.sub h₂).add h₃
  change Tendsto _ _ (𝓝 (A - J + -Q)) at H
  rw [← sub_eq_add_neg] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with T hT
  have he : E T = U T + R T := by
    simpa only [sub_zero] using (hDrift T (le_of_lt hT)).2.2
  change T⁻¹ * (F (s + T) - F s) - T⁻¹ * (F (s + T) - U T) + T⁻¹ * R T =
    T⁻¹ * (E T - F s)
  rw [he]
  ring
