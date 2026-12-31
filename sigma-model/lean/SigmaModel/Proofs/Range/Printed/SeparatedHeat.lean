module

public import SigmaModel.Statements.Range.Printed
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import all SigmaModel.Proofs.Model.Heat.Semigroup
import SigmaModel.Proofs.Model.Closable.PlaneGibbs
import SigmaModel.Proofs.Range.Printed.WeightedDissipation
import SigmaModel.Proofs.Range.Weight.HeatCross

/-!
# `RangeSeparatedHeat.proof` (c.range.heat, P2:L6596–6611)

The two weighted bounds are `RangeWeightedDissipation.proof`. The triangle inequality gives
`dist(A₀,A₁) ≤ dist(x,A₀) + dist(x,A₁)`, and `RelaxHeatCross` is the Cauchy–Schwarz step. A function
supported on the empty set is constant, so its heat flow has no gradient; the lemma that constants are in
the graph is private in the proof of `ModelHeatSemigroup` and is used through `import all`.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.RangePrinted

open Bg

private theorem radius_separation {t w : ℕ} {A B : Finset (Site t w)} (hA : A.Nonempty)
    (hB : B.Nonempty) {d : ℕ} (h : ∀ x ∈ A, ∀ y ∈ B, d ≤ siteDist x y) (x : Site t w) :
    d ≤ rangeRadius A x + rangeRadius B x := by
  obtain ⟨a, ha, hea⟩ := Finset.exists_mem_eq_inf' hA (siteDist x)
  obtain ⟨b, hb, heb⟩ := Finset.exists_mem_eq_inf' hB (siteDist x)
  unfold rangeRadius
  rw [dite_eq_left hA, dite_eq_left hB, hea, heb, PathGeometry.dist_comm x a]
  exact (h a ha b hb).trans (PathGeometry.dist_triangle a x b)

variable {ι : Type} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {n t w : ℕ}

omit [Countable ι] [MeasurableSingletonClass ι] in
private theorem orbit_empty {μ : Measure (Config ι n)} [IsProbabilityMeasure μ]
    (hG : Spectrum.IsClosedGraph (gradGraph μ)) {F : FunL2 μ} {U : ℝ → FormL2 μ}
    (hF : RangeSupported ∅ F) (hU : IsRelaxHeatOrbit F U) {τ : ℝ} (hτ : 0 < τ) : U τ = 0 := by
  obtain ⟨f, -, hf⟩ := hF
  obtain ⟨q₀⟩ : Nonempty (Config ι n) := nonempty_of_isProbabilityMeasure μ
  let e : FunL2 μ := Lp.const 2 μ (1 : ℂ)
  have he : e =ᵐ[μ] fun _ => (1 : ℂ) := Lp.coeFn_const ..
  let a : ℂ := f ((∅ : Finset ι).restrict q₀)
  have hFe : F = a • e := by
    apply Lp.ext
    filter_upwards [hf, he, Lp.coeFn_smul a e] with q h₁ h₂ h₃
    rw [h₁, h₃, Pi.smul_apply, h₂, smul_eq_mul, mul_one]
    congr 1
    funext x
    exact absurd x.2 (Finset.notMem_empty _)
  have hheat : heat μ τ e = e := (ModelHeatSemigroup.proof μ hG).2.2.2.2.2 τ e he
  have hmem : WithLp.toLp 2 (e, (0 : FormL2 μ)) ∈ gradGraph μ := constant_mem_graph e he
  have h := hU.2 τ hτ
  rw [hFe, map_smul, hheat] at h
  have h' : WithLp.toLp 2 ((0 : FunL2 μ), U τ) ∈ gradGraph μ := by
    have h₀ := (gradGraph μ).sub_mem h ((gradGraph μ).smul_mem a hmem)
    simpa only [← WithLp.toLp_smul, ← WithLp.toLp_sub, Prod.smul_mk, Prod.mk_sub_mk, sub_self,
      smul_zero, sub_zero] using h₀
  exact hG.single_valued _ h'

/-- c.range.heat for one law, from p.range.weight for this law. -/
private theorem separated {site : ι → Site t w} {μ : Measure (Config ι n)} [IsProbabilityMeasure μ]
    {β c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hG : Spectrum.IsClosedGraph (gradGraph μ))
    (h : RangeWeightedDissipation.Holds site μ β c C) :
    RangeSeparatedHeat.Holds site μ β (c / 2) (2 * C) := by
  intro P hP g v hg hgβ hv hh A₀ A₁ F G U V hF hG' hsF hsG hU hV d hd s hs H
  by_cases he : A₀ = ∅ ∨ A₁ = ∅
  · have h0 : ∀ τ ∈ Set.Ioi s, H τ = 0 := by
      intro τ hτ
      have hτ' : 0 < τ / 2 := half_pos (hs.trans_lt hτ)
      have hz : ⟪V (τ / 2), U (τ / 2)⟫_ℂ = 0 := by
        rcases he with rfl | rfl
        · rw [orbit_empty hG hF hU hτ', inner_zero_right]
        · rw [orbit_empty hG hG' hV hτ', inner_zero_left]
      change Real.exp (-v * τ) * ‖⟪V (τ / 2), U (τ / 2)⟫_ℂ‖ = 0
      rw [hz, norm_zero, mul_zero]
    refine ⟨integrableOn_zero.congr_fun (fun τ hτ => (h0 τ hτ).symm) measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi h0, integral_zero]
    positivity
  · rw [not_or, ← ne_eq, ← ne_eq, ← Finset.nonempty_iff_ne_empty, ← Finset.nonempty_iff_ne_empty] at he
    have hell : 0 < relaxHeatLength β g v := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hd' : ∀ x ∈ A₀.image site, ∀ y ∈ A₁.image site, d ≤ siteDist x y := by
      simpa only [Finset.forall_mem_image] using hd
    obtain ⟨hi, hb⟩ := RelaxHeatCross.proof ι n μ c C (g + v) _ v hc hC hh hell hv _ _ F G U V hU hV
      (h P hP g v hg hgβ hv hh A₀ F U hF hsF hU).2 (h P hP g v hg hgβ hv hh A₁ G V hG' hsG hV).2
      d s hs (Nat.cast_nonneg _) (fun x => by
        exact_mod_cast radius_separation (he.1.image site) (he.2.image site) hd' (site x))
    refine ⟨hi, hb.trans (le_of_eq ?_)⟩
    congr 4
    field_simp

end SigmaModel.RangePrinted

namespace SigmaModel

open RangePrinted

theorem RangeSeparatedHeat.proof : RangeSeparatedHeat.Stmt := by
  obtain ⟨c, C, hc, hC, h⟩ := RangeWeightedDissipation.proof
  refine ⟨c / 2, 2 * C, by positivity, by positivity, fun n hn β hβ => ?_⟩
  have hG := closedGraph hn hβ
  have hn0 : 0 < n := by omega
  refine ⟨fun t w _ _ ht hw => ?_, fun t w ht hw Q η => ?_, fun μ hμ => ?_⟩
  · have := isProbabilityMeasure_torusLaw hn0 β t w
    exact separated hc hC (hG.1 t w ht hw) ((h n hn β hβ).1 t w ht hw)
  · have := isProbabilityMeasure_condLaw hn0 β Q η
    exact separated hc hC (hG.2.1 t w ht hw Q η) ((h n hn β hβ).2.1 t w ht hw Q η)
  · have := (PlaneGibbs.proof n hn β hβ μ hμ).1
    exact separated hc hC (hG.2.2 μ hμ) ((h n hn β hβ).2.2 μ hμ)

end SigmaModel
