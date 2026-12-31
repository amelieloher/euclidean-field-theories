module

public import KPZ.Defs.HelfferSjostrand

/-!
# The generator term of (2.4)

Subtracting the tangent contribution from the differentiated Markov identity
leaves the right difference quotient that defines the height generator.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.HelfferSjostrand.Equation

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
variable {ξ : NoiseSpace l → Ω → ℝ} {h : Height}

/-- The Markov identity and the time and tangent limits give the generator value. -/
public theorem generator_of_markov {n : ℝ → Height → PeriodicHeight l →L[ℝ] ℝ}
    {a b : PeriodicHeight l} {t D : ℝ} (ht : 0 ≤ t)
    (htime : HasDerivWithinAt (fun r => n r h a) D (Ici 0) t)
    {A : ℝ → Ω → PeriodicHeight l}
    (hmarkov : ∀ δ, 0 ≤ δ →
      Integrable (fun ω => n t (flow η d v ξ 0 δ h ω) (A δ ω)) P ∧
        n (δ + t) h a = ∫ ω, n t (flow η d v ξ 0 δ h ω) (A δ ω) ∂P)
    (ha : ∀ᶠ δ in 𝓝[>] 0, Integrable (fun ω => n t (flow η d v ξ 0 δ h ω) a) P)
    (hlim : Tendsto (fun δ => ∫ ω,
        n t (flow η d v ξ 0 δ h ω) (δ⁻¹ • (A δ ω - a)) ∂P)
      (𝓝[>] 0) (𝓝 (n t h b))) :
    HasGenerator η d v P ξ (fun g => n t g a) h (D - n t h b) ∧
      HasDerivWithinAt (fun r => n r h a) ((D - n t h b) + n t h b) (Ici 0) t := by
  refine ⟨⟨ha, ?_⟩, by simpa only [sub_add_cancel] using htime⟩
  have htend : Tendsto (fun δ : ℝ => δ + t) (𝓝[>] 0) (𝓝[Ici 0 \ {t}] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.add_const t).tendsto' 0 t (zero_add _)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have H := lt_add_of_pos_left t (show 0 < δ from hδ)
    exact ⟨ht.trans H.le, fun h => H.ne (Set.mem_singleton_iff.mp h).symm⟩
  have hD := (hasDerivWithinAt_iff_tendsto_slope.mp htime).comp htend
  have hh : Tendsto (fun δ : ℝ => δ⁻¹ * (n (δ + t) h a - n t h a)) (𝓝[>] 0) (𝓝 D) := by
    simpa only [Function.comp_def, slope, add_sub_cancel_right, smul_eq_mul, vsub_eq_sub] using hD
  refine (hh.sub hlim).congr' ?_
  filter_upwards [ha, self_mem_nhdsWithin] with δ hδ hpos
  have hhδ := hmarkov δ (show 0 < δ from hpos).le
  have he : (∫ ω, n t (flow η d v ξ 0 δ h ω) (δ⁻¹ • (A δ ω - a)) ∂P) =
      δ⁻¹ * ((∫ ω, n t (flow η d v ξ 0 δ h ω) (A δ ω) ∂P) -
        ∫ ω, n t (flow η d v ξ 0 δ h ω) a ∂P) := by
    simp only [map_smul, map_sub, smul_eq_mul, integral_const_mul, integral_sub hhδ.1 hδ]
  rw [he, hhδ.2]
  ring

end KPZ.HelfferSjostrand.Equation
