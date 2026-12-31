module

public import SigmaModel.Proofs.Bg.Oper.Heat.HeatDerivatives

/-!
# Graph heat orbits
The positive-time gradient in P2:L837, L6589 is continuous by fixed-time
smoothing and the semigroup property (L7448–L7468).
-/

public section

open Filter Set
open scoped Topology NNReal InnerProductSpace

namespace SigmaModel.RangeOrbit

open Bg.Spectrum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {G : Submodule ℂ (WithLp 2 (E × F))}

/-- A single-valued graph has a unique second component at each first component. -/
theorem graph_value_unique
    (hG : ∀ d : F, WithLp.toLp 2 ((0 : E), d) ∈ G → d = 0)
    {f : E} {d d' : F} (hd : WithLp.toLp 2 (f, d) ∈ G)
    (hd' : WithLp.toLp 2 (f, d') ∈ G) : d = d' := by
  have he : WithLp.toLp 2 ((0 : E), d - d') =
      WithLp.toLp 2 (f, d) - WithLp.toLp 2 (f, d') := by
    rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]
  exact sub_eq_zero.mp (hG _ (he ▸ G.sub_mem hd hd'))

variable [CompleteSpace E] [CompleteSpace F]
  {P : (ℝ≥0 → ℂ) → E →L[ℂ] E}

/-- At a fixed positive time the gradient of the heat flow is a continuous map. -/
theorem continuous_smoothed_gradient (hP : IsFormCalculus G P) {t : ℝ} (ht : 0 < t) :
    ∃ D : E → F, Continuous D ∧ ∀ f : E, WithLp.toLp 2 (heat P t f, D f) ∈ G := by
  classical
  choose D hD hbound _ using fun f : E =>
    Bg.SpectrumSmoothing.proof E F G P hP t f ht
  refine ⟨D, ?_, hD⟩
  have hsub (x y : E) : D (x - y) = D x - D y := by
    apply graph_value_unique hP.graph.single_valued (hD (x - y))
    rw [map_sub, ← Prod.mk_sub_mk, WithLp.toLp_sub]
    exact G.sub_mem (hD x) (hD y)
  have hnorm (x y : E) : ‖D x - D y‖ ≤ (Real.sqrt t)⁻¹ * ‖x - y‖ := by
    have h := hbound (x - y)
    rw [hsub] at h
    have hs := Real.sqrt_pos.2 ht
    rw [inv_mul_eq_div, le_div_iff₀ hs]
    nlinarith [Real.sq_sqrt ht.le, norm_nonneg (D x - D y),
      norm_nonneg (x - y), sq_nonneg (‖D x - D y‖ * Real.sqrt t)]
  have hLip : LipschitzWith ⟨(Real.sqrt t)⁻¹, by positivity⟩ D := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    change ‖D x - D y‖ ≤ (Real.sqrt t)⁻¹ * ‖x - y‖
    exact hnorm x y
  exact hLip.continuous

/-- Every form heat flow has a strongly continuous graph component at positive times. -/
theorem exists_continuous_heat_gradient (hP : IsFormCalculus G P) (f : E) :
    ∃ U : ℝ → F, ContinuousOn U (Ioi 0) ∧
      ∀ t : ℝ, 0 < t → WithLp.toLp 2 (heat P t f, U t) ∈ G := by
  classical
  have hex (t : ℝ) : ∃ d : F, 0 < t → WithLp.toLp 2 (heat P t f, d) ∈ G := by
    by_cases ht : 0 < t
    · obtain ⟨d, hd, _⟩ := Bg.SpectrumSmoothing.proof E F G P hP t f ht
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose U hU using hex
  refine ⟨U, ?_, hU⟩
  obtain ⟨hc, hadd, _, _⟩ := Bg.SpectrumHeatSemigroup.proof E F G P hP
  intro t (ht : 0 < t)
  obtain ⟨D, hD, hgraph⟩ := continuous_smoothed_gradient hP (show 0 < t / 2 by positivity)
  have hcont : Continuous (fun s : ℝ => D (heat P (s - t / 2) f)) :=
    hD.comp ((hc f).comp (continuous_id.sub continuous_const))
  have heq : ∀ᶠ s in 𝓝 t, (fun s : ℝ => D (heat P (s - t / 2) f)) s = U s := by
    filter_upwards [Ioi_mem_nhds (show t / 2 < t by linarith)] with s hs
    have hs' : 0 ≤ s - t / 2 := by linarith [show t / 2 < s from hs]
    apply graph_value_unique hP.graph.single_valued _ (hU s (by linarith))
    have h := hgraph (heat P (s - t / 2) f)
    rwa [← mul_apply_eq_comp, ← hadd _ _ (by positivity) hs',
      show t / 2 + (s - t / 2) = s by ring] at h
  exact (hcont.continuousAt.congr heq).continuousWithinAt

end SigmaModel.RangeOrbit
