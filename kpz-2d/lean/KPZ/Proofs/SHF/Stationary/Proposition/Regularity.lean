module

public import KPZ.Statements.SHF.Stationary
import KPZ.Proofs.SHF.Stationary.Proposition.RegularityLimit
import KPZ.Proofs.SHF.Stationary.Proposition.RegularitySup
import KPZ.Proofs.SHF.Stationary.Proposition.Tight
import KPZ.Proofs.SHF.Tools.ApproxInLaw

/-!
# Proposition 4.1(i)-(ii) of the SHF paper: the regularity (Step 2)

`paper-shf/sections/04-stationary.tex:38` (P4.1(i)), `:41` (the bounds of (i) for `ν_t`), proof
Step 2 `:138` and the last sentence of Step 3 `:162`. The target is
`Stationary.partRegularity.Stmt` (`Statements/SHF/Stationary.lean`): for limit data along a
strictly increasing `φ` satisfying `StationaryConclusions` at any `θ`:

1. `∫ p_{R²} dν_0 = 1` almost surely (`R = R_*(θ)`): the prelimit heat masses are `1`, and the
   convergence of the heat-mass observable passes this to the limit (portmanteau, closed sets);
   and almost surely `0 < ∫ p_b(y - x) ν_t(dx) < ∞` for all `b > 0`, `y` (`ae_heatMass_all`);
2. `‖F_b(ν_t, y)‖_p ≤ C` for `b ∈ [B⁻¹, B]`, `t ≤ B`, `|y| ≤ B` (`limit_bound`);
3. at `θ = θ_*`, `‖sup_{|x| ≤ q} |F_1(ν_0, x)|‖_p ≤ C(p) q^{3/4}` (`limit_sup_bound`).

The convergence used is the hypothesis `IsStationaryLimitAlong` (its heat-mass observables), which
the paper obtains from Lemma 4.5(iv) in Steps 2-3; the uniform bounds are Lemma 4.3
(`uniformBounds`) and its copy in the unit `R_*(θ)` (`prelimit_bound`).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF

open StationaryProof

/-- `∫ p_{R²} dν_0 = 1` almost surely for limit data along a strictly increasing `φ`. -/
theorem StationaryProof.ae_heatMass_initial {η : Mollifier} (θ : ℝ) (S : StationarySequence η (unitLength η θ))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω}
    (hconv : FddTendsto (fun k => S.P (φ k))
      (fun k => stationaryObs (fun t => S.measure (φ k) t) (S.kernels (φ k))) P
      (stationaryObs ν Z)) :
    ∀ᵐ ω ∂P, heatMass (unitLength η θ ^ 2) (ν 0 ω) 0 = 1 := by
  have hR : unitLength η θ ≠ 0 := (Real.exp_pos _).ne'
  set j : StationaryObs := Sum.inr (Sum.inl ((0 : ℝ≥0), unitLength η θ ^ 2, (0 : Plane)))
  have hj := fddTendsto_single hconv j
  have hY : AEMeasurable (stationaryObs ν Z j) P := hj.aemeasurable_limit
  have hcl := KPZ.SHF.TendstoInDistribution.limsup_measure_preimage_closed_le hj
    (isClosed_singleton (x := (1 : ℝ)))
  -- the prelimit values are `1` almost surely, eventually
  have hev : ∀ᶠ k in atTop, S.P (φ k)
      ((fun ω => stationaryObs (fun t => S.measure (φ k) t) (S.kernels (φ k)) j ω) ⁻¹' {1}) =
        1 := by
    have hside := (S.tendsto_side.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop 0)
    filter_upwards [hside] with k hk
    have hl : 0 < ENNReal.ofReal (S.side (φ k)) := ENNReal.ofReal_pos.2 hk
    have hae := heatMass_initial hl ENNReal.ofReal_lt_top (S.stationary (φ k)) hR
    have hA : ∀ᵐ ω ∂S.P (φ k), ω ∈
        (fun ω => stationaryObs (fun t => S.measure (φ k) t) (S.kernels (φ k)) j ω) ⁻¹' {1} := by
      filter_upwards [hae] with ω hω
      change (heatMass (unitLength η θ ^ 2) (S.measure (φ k) ((0 : ℝ≥0) : ℝ) ω) 0).toReal = 1
      rw [NNReal.coe_zero]
      change (heatMass (unitLength η θ ^ 2) (heightMeasure (S.H (φ k)) (unitLength η θ) 0 ω)
        0).toReal = 1
      rw [hω, ENNReal.toReal_one]
    exact (measure_congr (ae_eq_univ.2 hA : ((fun ω => stationaryObs (fun t => S.measure (φ k) t)
      (S.kernels (φ k)) j ω) ⁻¹' {1}) =ᵐ[S.P (φ k)] Set.univ)).trans measure_univ
  have hlim : limsup (fun k => S.P (φ k)
      ((fun ω => stationaryObs (fun t => S.measure (φ k) t) (S.kernels (φ k)) j ω) ⁻¹' {1}))
      atTop = 1 :=
    Tendsto.limsup_eq (tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm))
  rw [hlim] at hcl
  have h1 : P (stationaryObs ν Z j ⁻¹' {1}) = 1 := le_antisymm prob_le_one hcl
  have hns : NullMeasurableSet (stationaryObs ν Z j ⁻¹' {1}) P :=
    hY.nullMeasurable (measurableSet_singleton 1)
  have hmem := (mem_ae_iff_prob_eq_one₀ hns).2 h1
  filter_upwards [hmem] with ω hω
  exact (ENNReal.toReal_eq_one_iff _).1 hω

/-- **Proposition 4.1(i)-(ii), the regularity** (`04-stationary.tex:38-41`, Step 2 `:138`), for
the limit data of Theorem A at every `θ`. -/
public theorem Stationary.partRegularity.proof : Stationary.partRegularity.Stmt := by
  intro η θ
  refine ⟨?_, ?_, ?_⟩
  · intro S φ hφ Ω _ P _ ν Z Ψ hC
    have hconv := hC.1.2.2
    exact ⟨ae_heatMass_initial θ S hφ hconv, fun t => ae_heatMass_all θ S hφ hconv t⟩
  · intro B p hB hp
    obtain ⟨C, hC⟩ := limit_bound η θ hB hp
    refine ⟨C, ?_⟩
    intro S φ hφ Ω _ P _ ν Z Ψ hc b t y hb hbB htB hy
    exact (hC S φ hφ P ν Z hc.1.2.2 b t y hb hbB htB hy).2
  · intro p hp
    obtain ⟨C, hC⟩ := limit_sup_bound η hp
    refine ⟨C, ?_⟩
    intro S φ hφ Ω _ P _ ν Z Ψ hc hθ
    subst hθ
    exact hC S φ hφ P ν Z hc.1.2.2

end KPZ.SHF
