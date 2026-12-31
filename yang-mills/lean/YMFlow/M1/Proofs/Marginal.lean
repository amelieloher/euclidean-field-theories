module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Proofs.Marginal.Dens
import YMFlow.Lib.Misc.Misc04

/-!
# Proof of Statement 9.3 (Marginals of an infinite-volume limit)

The conditional density `q_k(u | U)` is `Q(u, per U)` for a continuous function `Q` on
`SU(N)^Y × Fields(ℤ⁴)` with values in `[e^{-2|β|P_Y}, e^{2|β|P_Y}]` (`Marginal/Cond`). Hence the `p_k`
are the averages `∫ Q(u, V) dν_k(V)` of one function against the images `ν_k` of Wilson's laws under the
periodic extension (`Marginal/Replace`, `Marginal/Limit`); they are equicontinuous because `Q` is
uniformly continuous on a compact space, and converge pointwise by Statement 1.3
(`InfVol.tendsto_integral_of_tendsto`), so uniformly. That `p_k` is a density of the marginal of Wilson's
law is the change of variables `(u, U) ↦ replace u U` (`Marginal/Preserve`, `Marginal/Disint`,
`Marginal/Dens`). Differences from the note: no Lipschitz bound and no Arzelà-Ascoli theorem (compactness
of the fields gives the equicontinuity), and the limit density is `∫ Q(u, V) dμ(V)`, so the uniqueness of
continuous densities (Fact 2.5(b)) and the bounds of Statement 2.8 are not used.
-/

public section

open MeasureTheory Filter Topology

namespace YMFlow.M1.Marginal

open YMFlow YMFlow.Marginal YMFlow.InfVol

variable {N : ℕ}

theorem eventually_inj (L : ℕ → ℕ+) (hL : Tendsto (fun k => (L k : ℕ)) atTop atTop)
    (Y : Finset (Link ℤ)) : ∀ᶠ k in atTop, Set.InjOn (proj (L k)) (plaqPoints Y) := by
  obtain ⟨B, hB⟩ := Lib.Misc.exists_bound Y
  filter_upwards [hL.eventually_gt_atTop B] with k hk using hB (L k) hk

theorem limit_law {β : ℝ} {μ : ProbabilityMeasure (Field ℤ (SU N))} {L : ℕ → ℕ+}
    (hL : Tendsto (fun k => (L k : ℕ)) atTop atTop)
    (hconv : Tendsto (fun k => periodicWilson N β (L k)) atTop (𝓝 μ)) (Y : Finset (Link ℤ)) :
    (μ : Measure (Field ℤ (SU N))).map (restr Y) =
      (haarY N Y).withDensity fun u => ENNReal.ofReal (pint N β Y (μ : Measure (Field ℤ (SU N))) u) := by
  haveI := isProbabilityMeasure_haarSU N
  set p := pint N β Y (μ : Measure (Field ℤ (SU N))) with hp
  have hpc : Continuous p := continuous_pint β Y _
  have hp0 : ∀ u, 0 ≤ p u := fun u => ((Real.exp_pos _).trans_le (pint_bounds β Y _ u).1).le
  haveI : IsFiniteMeasure ((haarY N Y).withDensity fun u => ENNReal.ofReal (p u)) := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    exact (integrable_cont hpc).2
  have hrc : Continuous (restr Y : Field ℤ (SU N) → ↥Y → SU N) :=
    continuous_pi fun f => continuous_apply f.1
  haveI : IsProbabilityMeasure ((μ : Measure (Field ℤ (SU N))).map (restr Y)) :=
    Measure.isProbabilityMeasure_map hrc.measurable.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  rw [integral_withDensity_ofReal hpc.measurable hp0,
    integral_map hrc.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  -- the integrals along the sequence
  have h1 := tendsto_integral_pw hconv (Ψ := fun V : Field ℤ (SU N) => g (restr Y V))
    (g.continuous.comp hrc)
  set c : ℝ := 2 * |β| * (plaqAround Y).card with hc
  have h2 : Tendsto (fun k => ∫ u, pint N β Y (periodicWilson N β (L k) : Measure (Field ℤ (SU N))) u *
      g u ∂haarY N Y) atTop (𝓝 (∫ u, p u * g u ∂haarY N Y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp c * ‖g‖) ?_ ?_
      (integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun k =>
        ((continuous_pint β Y _).mul g.continuous).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun u => ?_
      obtain ⟨b0, b1⟩ := pint_bounds β Y (periodicWilson N β (L k) : Measure (Field ℤ (SU N))) u
      have b0' : 0 ≤ pint N β Y (periodicWilson N β (L k) : Measure (Field ℤ (SU N))) u :=
        ((Real.exp_pos _).trans_le b0).le
      rw [norm_mul, Real.norm_of_nonneg b0']
      exact mul_le_mul b1 (g.norm_coe_le_norm u) (norm_nonneg _) (Real.exp_pos _).le
    · exact Filter.Eventually.of_forall fun u => (tendsto_pint hconv Y u).mul_const _
  have h3 : ∀ᶠ k in atTop,
      ∫ V, g (restr Y V) ∂(periodicWilson N β (L k) : Measure (Field ℤ (SU N))) =
        ∫ u, pint N β Y (periodicWilson N β (L k) : Measure (Field ℤ (SU N))) u * g u
          ∂haarY N Y := by
    filter_upwards [eventually_inj L hL Y] with k hk
    obtain ⟨-, hmap⟩ := marginal_density (N := N) (L := L k) hk β
    have hpk : pk N β (L k) Y =
        pint N β Y (periodicWilson N β (L k) : Measure (Field ℤ (SU N))) :=
      funext (pk_eq_pint hk β)
    rw [hpk] at hmap
    rw [← integral_map hrc.measurable.aemeasurable g.continuous.aestronglyMeasurable, hmap,
      integral_withDensity_ofReal (continuous_pint β Y _).measurable
        (fun u => ((Real.exp_pos _).trans_le (pint_bounds β Y _ u).1).le)]
  exact tendsto_nhds_unique_of_eventuallyEq h1 h2 h3

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Facts.Haar.InvStmt N ∧ _root_.YMFlow.Facts.Haar.PosStmt N ∧
    _root_.YMFlow.Facts.Haar.ChartStmt N) → (_root_.YMFlow.Facts.SU.Stmt N) →
    _root_.YMFlow.Marginal.Stmt N := by
  intro N _ _ β L₂ μ L _ hL hconv Y
  refine ⟨fun k hk => marginal_density hk β, pint N β Y (μ : Measure (Field ℤ (SU N))),
    continuous_pint β Y _, fun u => pint_bounds β Y _ u, limit_law hL hconv Y, ?_⟩
  have hu := tendstoUniformly_pint hconv Y
  intro u hu'
  filter_upwards [hu u hu', eventually_inj L hL Y] with k hk hinj x
  rw [funext (pk_eq_pint hinj β)]
  exact hk x

end YMFlow.M1.Marginal
