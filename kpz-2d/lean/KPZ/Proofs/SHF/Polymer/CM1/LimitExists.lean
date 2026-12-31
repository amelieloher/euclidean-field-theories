module

public import KPZ.Proofs.SHF.Polymer.CM1.Limit
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# (CM1) at limit points: the limit of the flow with gaps as the gap tends to zero

Source: `paper-shf/sections/07-polymer.tex:13` ((CM1)) and `07-polymer.tex:50` ("by (CM1),
`N^{*,ς}(ψ_i) → N^*(ψ_i)` in `L²` as `ς → 0`"). In detail ("So
`N^{*,ς}(ψ)` is `L²`-Cauchy as `ς → 0` through all reals. Its limit `N^*(ψ)` is a measurable
function of `Z`").

`GapCauchy.partLimit.Stmt`: for a reference limit point `Z₀`, `b > 0`, strictly increasing times
and bounded continuous `ψ`, there is an almost everywhere measurable `N^*(ψ)` with
`E[(N^{*,ς}(ψ) - N^*(ψ))²] → 0` and `N^{*,ς}(ψ) → N^*(ψ)` in probability as `ς → 0⁺`.
The proof: the Cauchy property `GapCauchy.partCauchy` and the completeness of `L²(P)`
(`exists_limit_of_cauchy`, for any family that is eventually measurable and Cauchy in `L²`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction

namespace KPZ.SHF

/-- **(CM1) at reference limit points, the limit**: `N^{*,ς}(ψ)` converges in `L²` and in
probability as `ς → 0⁺`. -/
@[expose] public def GapCauchy.partLimit.Stmt : Prop :=
  ∀ (η : Mollifier) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z₀ : Flow Ω), IsRefLimitPoint η P Z₀ →
  ∀ (b : ℝ), 0 < b → ∀ (m : ℕ) (t : Fin (m + 2) → ℝ), StrictMono t →
  ∀ ψ : (Fin (m + 2) → Plane) →ᵇ ℝ, ∃ N : Ω → ℝ, AEMeasurable N P ∧
    Tendsto (fun ς => ∫⁻ ω, ENNReal.ofReal ((gapIntegral Z₀ b ς t ψ ω - N ω) ^ 2) ∂P)
      (𝓝[>] 0) (𝓝 0) ∧
    TendstoInMeasure P (fun ς => gapIntegral Z₀ b ς t ψ) (𝓝[>] 0) N

end KPZ.SHF

namespace KPZ.SHF.PolymerProof.CM1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `‖f‖²_{L²} = ∫ f²`, in `[0, ∞]`. -/
theorem eLpNorm_two_sq {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    eLpNorm f 2 P ^ 2 = ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂P := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num only [one_div, Nat.cast_ofNat, ENNReal.rpow_one]
  refine lintegral_congr fun ω => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.norm_eq_abs,
    Real.rpow_two, sq_abs]

variable {ι : Type*} {l : Filter ι} [l.NeBot]

/-- **Completeness of `L²`, for a family that is Cauchy in `L²`.** -/
theorem exists_limit_of_cauchy (X : ι → Ω → ℝ) (hX : ∀ᶠ i in l, AEMeasurable (X i) P)
    (hC : ∀ ε : ℝ, 0 < ε → ∀ᶠ p in l ×ˢ l,
      ∫⁻ ω, ENNReal.ofReal ((X p.1 ω - X p.2 ω) ^ 2) ∂P ≤ ENNReal.ofReal ε) :
    ∃ N : Ω → ℝ, AEMeasurable N P ∧
      Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal ((X i ω - N ω) ^ 2) ∂P) l (𝓝 0) ∧
      TendstoInMeasure P X l N := by
  -- A set of indices where the family is measurable and at `L²` distance `≤ 1`.
  obtain ⟨s, hs, hsC⟩ := (eventually_prod_self_iff (r := fun i j =>
    ∫⁻ ω, ENNReal.ofReal ((X i ω - X j ω) ^ 2) ∂P ≤ ENNReal.ofReal 1)).1 (hC 1 one_pos)
  set s₁ := s ∩ {i | AEMeasurable (X i) P} with hs₁
  have hs₁l : s₁ ∈ l := inter_mem hs hX
  obtain ⟨i₀, hi₀⟩ := Filter.nonempty_of_mem hs₁l
  have hdist : ∀ i ∈ s₁, ∀ j ∈ s₁,
      eLpNorm (X i - X j) 2 P ^ 2 = ∫⁻ ω, ENNReal.ofReal ((X i ω - X j ω) ^ 2) ∂P :=
    fun i hi j hj => eLpNorm_two_sq (hi.2.sub hj.2).aestronglyMeasurable
  have hmem : ∀ i ∈ s₁, MemLp (X i - X i₀) 2 P := by
    intro i hi
    have h := (hdist i hi i₀ hi₀).trans_le (hsC i hi.1 i₀ hi₀.1)
    rw [ENNReal.ofReal_one] at h
    exact lt_top_iff_ne_top.2 fun htop => by simp [htop] at h
  classical
  let F : ι → Lp ℝ 2 P := fun i => if h : i ∈ s₁ then (hmem i h).toLp _ else 0
  have hF : ∀ i (h : i ∈ s₁), F i = (hmem i h).toLp _ := fun i h => by simp only [F, h, dite_true]
  -- `F` is Cauchy.
  have hcau : Cauchy (map F l) := by
    refine cauchy_map_iff.2 ⟨inferInstance, ?_⟩
    rw [Metric.uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hε2 : 0 < ε ^ 2 / 4 := by positivity
    filter_upwards [hC _ hε2, prod_mem_prod hs₁l hs₁l] with p hp hps
    obtain ⟨hp1, hp2⟩ := hps
    simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    rw [hF _ hp1, hF _ hp2, ← edist_lt_ofReal, Lp.edist_toLp_toLp]
    have he : X p.1 - X i₀ - (X p.2 - X i₀) = X p.1 - X p.2 := by abel
    rw [he]
    refine lt_of_not_ge fun hge => ?_
    have h2 := pow_le_pow_left₀ zero_le hge 2
    rw [hdist _ hp1 _ hp2, ← ENNReal.ofReal_pow hε.le] at h2
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h2.trans hp)
    nlinarith
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.1 hcau
  set N : Ω → ℝ := X i₀ + ⇑L with hN
  have hNm : AEMeasurable N P := hi₀.2.add (Lp.aestronglyMeasurable L).aemeasurable
  -- `‖X i - N‖_{L²} → 0`.
  have hnorm : Tendsto (fun i => eLpNorm (X i - N) 2 P) l (𝓝 0) := by
    refine (tendsto_iff_edist_tendsto_0.1 hL).congr' ?_
    filter_upwards [hs₁l] with i hi
    rw [Lp.edist_def, hF i hi]
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hmem i hi).coeFn_toLp] with ω hω
    simp only [Pi.sub_apply, hN, Pi.add_apply] at hω ⊢
    rw [hω]
    ring
  have hsq : Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal ((X i ω - N ω) ^ 2) ∂P) l (𝓝 0) := by
    have h := ENNReal.Tendsto.pow (n := 2) hnorm
    rw [zero_pow two_ne_zero] at h
    refine h.congr' ?_
    filter_upwards [hs₁l] with i hi
    exact eLpNorm_two_sq (hi.2.sub hNm).aestronglyMeasurable
  refine ⟨N, hNm, hsq, tendstoInMeasure_iff_dist.2 fun ε hε => ?_⟩
  -- Markov's inequality.
  have hε2 : ENNReal.ofReal (ε ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hup := ENNReal.Tendsto.div_const hsq (Or.inr hε2)
  rw [ENNReal.zero_div] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hs₁l] with i hi
  calc P {ω | ε ≤ dist (X i ω) (N ω)}
      ≤ P {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((X i ω - N ω) ^ 2)} := by
        refine measure_mono fun ω hω => ?_
        simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs (X i ω - N ω)]
        exact pow_le_pow_left₀ hε.le hω 2
    _ ≤ _ := meas_ge_le_lintegral_div (ENNReal.measurable_ofReal.comp_aemeasurable
        ((hi.2.sub hNm).pow_const 2)) hε2 ENNReal.ofReal_ne_top

end KPZ.SHF.PolymerProof.CM1

namespace KPZ.SHF

open PolymerProof.CM1

/-- **(CM1) at reference limit points, the limit**: `N^{*,ς}(ψ)` converges in `L²` and in
probability as `ς → 0⁺`. -/
public theorem gapCauchy_partLimit : GapCauchy.partLimit.Stmt := by
  intro η Ω _ P _ Z₀ hZ₀ b hb m t hmono ψ
  refine exists_limit_of_cauchy (fun ς => gapIntegral Z₀ b ς t ψ) ?_ ?_
  · -- Measurability for gaps below the smallest gap of the times.
    obtain ⟨Δ₀, hΔ, hgapΔ⟩ : ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
        ∀ i : Fin (m + 1), Δ₀ ≤ t i.succ - t i.castSucc :=
      ⟨Finset.univ.inf' Finset.univ_nonempty fun i : Fin (m + 1) => t i.succ - t i.castSucc,
        (Finset.lt_inf'_iff _).2 fun i _ => sub_pos.2 (hmono (Fin.castSucc_lt_succ (i := i))),
        fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    filter_upwards [Ioo_mem_nhdsGT hΔ] with ς hς
    exact gapCauchy_partMeasurable η Ω P Z₀ hZ₀ b hb m t hmono ς hς.1
      (fun i => lt_of_lt_of_le hς.2 (hgapΔ i)) ψ
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := gapCauchy_partCauchy η Ω P Z₀ hZ₀ b hb m t hmono ψ ε hε
    refine (eventually_prod_self_iff (r := fun ς ς' => ∫⁻ ω, ENNReal.ofReal
      ((gapIntegral Z₀ b ς t ψ ω - gapIntegral Z₀ b ς' t ψ ω) ^ 2) ∂P ≤ ENNReal.ofReal ε)).2 ⟨Ioo 0 δ, Ioo_mem_nhdsGT hδ, fun ς hς ς' hς' => ?_⟩
    exact h ς ς' hς.1 hς.2 hς'.1 hς'.2

end KPZ.SHF
