module

public import KPZ.Defs.SHF.Stationary
import KPZ.Proofs.SHF.Stationary.Proposition.Basic
import KPZ.Proofs.SHF.Stationary.Proposition.FddTools
import KPZ.Proofs.SHF.Stationary.Proposition.RegularityLimit
import KPZ.Proofs.SHF.Stationary.Proposition.RegularitySupFatou
import KPZ.Proofs.SHF.Stationary.Proposition.RegularityUnit
import KPZ.Proofs.SHF.Stationary.UniformBounds
import KPZ.Proofs.SHF.Measurements.SpreadPath
import Mathlib.Topology.Bases

/-!
# Proposition 4.1 of the SHF paper, Step 2: positivity everywhere and the supremum bound

`paper-shf/sections/04-stationary.tex:138` (Step 2): "Positivity and finiteness for all `(b, y)` at
once follow from countably many … The maximum of `|F_1(ν^{(k)}_0, x)|` over a finite set of points
in `B_q` converges in law to that for `ν_0`, so its norm in `L^p` is at most `C(p) q^{3/4}`, by
(e.unif.S). The function `F_1(ν_0, ·)` is continuous, and monotone convergence along finite sets
with dense union gives the supremum."

* `ae_heatMass_all`: almost surely `0 < ∫ p_b(y - x) ν_t(dx) < ∞` for all `b > 0`, `y`;
* `continuousAt_measureHeight`: `x ↦ F_1(ν, x)` is continuous where `∫ p_2 dν < ∞` and the heat
  mass is positive (dominated convergence, `p_1(x - z) ≤ 2 e^{|x|²/2} p_2(z)`);
* `exists_denseSeq_near`: the points of `denseSeq Plane` of norm `< q` are dense in `B̄_q`;
* `limit_sup_bound` (at `θ = θ_*`): `‖sup_{|x| ≤ q} |F_1(ν_0, x)|‖_p ≤ C(p) q^{3/4}`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace KPZ.SHF.StationaryProof

variable {η : Mollifier}

/-- **Positivity and finiteness of all heat masses** (`04-stationary.tex:138`): for limit data
along a strictly increasing `φ`, almost surely `0 < ∫ p_b(y - x) ν_t(dx) < ∞` for all `b > 0`
and `y`. -/
public theorem ae_heatMass_all (θ : ℝ) (S : StationarySequence η (unitLength η θ)) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω}
    (hconv : FddTendsto (fun k => S.P (φ k))
      (fun k => stationaryObs (fun t => S.measure (φ k) t) (S.kernels (φ k))) P
      (stationaryObs ν Z)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ b : ℝ, 0 < b → ∀ y : Plane, 0 < heatMass b (ν t ω) y ∧ heatMass b (ν t ω) y < ⊤ := by
  have hb : ∀ b : ℝ, 1 ≤ b → ∀ᵐ ω ∂P, 0 < (heatMass b (ν t ω) 0).toReal := by
    intro b hb1
    set B := max b (t : ℝ) with hB
    have hB1 : 1 ≤ B := hb1.trans (le_max_left _ _)
    obtain ⟨C, hC⟩ := limit_bound η θ hB1 le_rfl
    exact (hC S φ hφ P ν Z hconv b t 0
      ((inv_le_one_of_one_le₀ hB1).trans hb1) (le_max_left _ _) (le_max_right _ _)
      (by simp [zero_le_one.trans hB1])).1
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < (heatMass ((n : ℝ) + 1) (ν t ω) 0).toReal :=
    ae_all_iff.2 fun n => hb _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  filter_upwards [hall, hb 1 le_rfl] with ω hω h1
  exact heatMass_pos_lt_top_all (fun n => (ENNReal.toReal_pos_iff.1 (hω n)).2)
    (ENNReal.toReal_pos_iff.1 h1).1

/-- `(∫ p_b(x - z) ν(dz)).toReal` is the Bochner integral. -/
theorem heatMass_toReal_eq (ν : Measure Plane) {b : ℝ} (hb : 0 < b) (x : Plane) :
    (heatMass b ν x).toReal = ∫ z, heatKernel b (x - z) ∂ν := by
  have hm : AEStronglyMeasurable (fun z => heatKernel b (x - z)) ν :=
    ((MeasurementsProof.continuous_heatKernel_space b).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun z => (MeasurementsProof.heatKernel_pos' hb _).le) hm]
  rfl

/-- **Continuity of `F_1(ν, ·)`** where `∫ p_2 dν < ∞` and the heat mass is positive. -/
public theorem continuousAt_measureHeight {ν : Measure Plane} (hfin : heatMass 2 ν 0 < ⊤)
    {x₀ : Plane} (hpos : 0 < (heatMass 1 ν x₀).toReal) :
    ContinuousAt (fun x => measureHeight 1 ν x) x₀ := by
  have hF : (fun x => measureHeight 1 ν x) = fun x => Real.log (∫ z, heatKernel 1 (x - z) ∂ν) := by
    funext x
    rw [measureHeight, heatMass_toReal_eq ν one_pos]
  rw [hF]
  refine ContinuousAt.log ?_ (by rw [← heatMass_toReal_eq ν one_pos]; exact hpos.ne')
  set c := 2 * Real.exp ((‖x₀‖ + 1) ^ 2 / 2)
  have hint : Integrable (fun z => c * heatKernel 2 z) ν :=
    (MeasurementsProof.integrable_heatKernel two_pos hfin).const_mul c
  refine continuousAt_of_dominated (bound := fun z => c * heatKernel 2 z) ?_ ?_ hint ?_
  · exact Eventually.of_forall fun x =>
      ((MeasurementsProof.continuous_heatKernel_space 1).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    refine ae_of_all _ fun z => ?_
    have hk := (MeasurementsProof.heatKernel_pos' one_pos (x - z)).le
    rw [Real.norm_of_nonneg hk]
    have h := heatKernel_shift_le one_pos one_lt_two z x
    have hxn : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have := norm_le_norm_add_norm_sub' x x₀
      rw [Metric.mem_ball, dist_eq_norm] at hx
      linarith
    have he : Real.exp (‖x‖ ^ 2 / (2 * (2 - 1))) ≤ Real.exp ((‖x₀‖ + 1) ^ 2 / 2) := by
      refine Real.exp_le_exp.2 ?_
      have : ‖x‖ ^ 2 ≤ (‖x₀‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxn 2
      norm_num
      linarith
    refine h.trans ?_
    have hp2 := (MeasurementsProof.heatKernel_pos' two_pos z).le
    rw [div_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he two_pos.le) hp2
  · refine ae_of_all _ fun z => ?_
    exact ((MeasurementsProof.continuous_heatKernel_space 1).comp
      (continuous_id.sub continuous_const)).continuousAt

/-- The points of `denseSeq Plane` of norm `< q` are dense in the closed ball `B̄_q`. -/
public theorem exists_denseSeq_near {q : ℝ} (hq : 0 < q) {x : Plane} (hx : ‖x‖ ≤ q) {δ : ℝ}
    (hδ : 0 < δ) : ∃ n, ‖TopologicalSpace.denseSeq Plane n‖ < q ∧
      dist (TopologicalSpace.denseSeq Plane n) x < δ := by
  set c := q / (q + δ / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c < 1 := (div_lt_one (by positivity)).2 (by linarith)
  set y : Plane := c • x
  have hy : ‖y‖ < q := by
    rw [norm_smul, Real.norm_of_nonneg hc0]
    calc c * ‖x‖ ≤ c * q := mul_le_mul_of_nonneg_left hx hc0
      _ < 1 * q := mul_lt_mul_of_pos_right hc1 hq
      _ = q := one_mul q
  have hyx : dist y x < δ / 2 := by
    rw [dist_eq_norm, show y - x = (c - 1) • x by simp [y, sub_smul], norm_smul,
      Real.norm_of_nonpos (by linarith)]
    have h1 : (1 - c) * q < δ / 2 := by
      rw [hc, one_sub_div (by positivity : q + δ / 2 ≠ 0), add_sub_cancel_left,
        div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    calc -(c - 1) * ‖x‖ ≤ (1 - c) * q := by
          rw [neg_sub]; exact mul_le_mul_of_nonneg_left hx (by linarith)
      _ < δ / 2 := h1
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq Plane).exists_dist_lt y
    (lt_min (half_pos hδ) (sub_pos.2 hy))
  rw [dist_comm] at hn
  refine ⟨n, ?_, ?_⟩
  · have := norm_le_norm_add_norm_sub' (TopologicalSpace.denseSeq Plane n) y
    rw [← dist_eq_norm] at this
    linarith [min_le_right (δ / 2) (q - ‖y‖)]
  · linarith [dist_triangle (TopologicalSpace.denseSeq Plane n) y x,
      min_le_left (δ / 2) (q - ‖y‖)]

/-- **Step 2, the supremum bound** (`04-stationary.tex:138`, (e.unif.S)), at `θ = θ_*`: for limit
data along a strictly increasing `φ`, `‖sup_{|x| ≤ q} |F_1(ν_0, x)|‖_p ≤ C(p) q^{3/4}` for `q ≥ 1`,
with the supremum over the points of norm `< q` of `denseSeq Plane` (equal to the supremum over
`B̄_q` by continuity). -/
public theorem limit_sup_bound (η : Mollifier) {p : ℝ} (hp : 1 ≤ p) : ∃ C : ℝ,
    ∀ (S : StationarySequence η (unitLength η (thetaStar η))) (φ : ℕ → ℕ), StrictMono φ →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω),
        FddTendsto (fun k => S.P (φ k))
          (fun k => stationaryObs (fun t => S.measure (φ k) t) (S.kernels (φ k))) P
          (stationaryObs ν Z) →
      ∀ q : ℝ, 1 ≤ q → ∃ M : Ω → ℝ,
        (∀ᵐ ω ∂P, ∀ x : Plane, ‖x‖ ≤ q → |measureHeight 1 (ν 0 ω) x| ≤ M ω) ∧
        eLpNorm M (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * q ^ (3 / 4 : ℝ)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C, -, hU⟩ := KPZ.SHF.uniformBounds η 1 p le_rfl hp
  refine ⟨C, ?_⟩
  intro S φ hφ Ω _ P _ ν Z hconv q hq
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hR : 0 < unitLength η (thetaStar η) := Real.exp_pos _
  obtain ⟨Cp, -, hpre⟩ := prelimit_bound η hR hq hp
  set e : ℕ → Plane := TopologicalSpace.denseSeq Plane
  set e' : ℕ → Plane := fun n => if ‖e n‖ < q then e n else 0 with he'_def
  have he' : ∀ n, ‖e' n‖ ≤ q := fun n => by
    by_cases h : ‖e n‖ < q
    · rw [show e' n = e n from ite_eq_left h]; exact h.le
    · rw [show e' n = 0 from ite_eq_right h, norm_zero]; exact hq0.le
  set K := C * q ^ (3 / 4 : ℝ)
  have hfam := fddTendsto_comp_index hconv
    (fun n : ℕ => (Sum.inr (Sum.inl ((0 : ℝ≥0), (1 : ℝ), e' n)) : StationaryObs))
  have hI := fatou_sup_log hfam (K := K) hp (by
    filter_upwards [eventually_seq hR S hφ] with k ⟨h1, h2, h3⟩
    have hst : IsStationarySolution η (refCutoff (S.v (φ k))) (S.v (φ k)) (S.ξ (φ k)) (S.P (φ k))
        (S.H (φ k)) := eps_eq S (φ k) ▸ S.stationary (φ k)
    obtain ⟨Mk, hMk, hKk⟩ := (hU (S.v (φ k)) (S.side (φ k)) (S.v_pos _) h1 h2 (S.Ω (φ k))
      (S.P (φ k)) (S.ξ (φ k)) (S.H (φ k)) (S.white (φ k)) hst).2.2 q hq
    refine ⟨Mk, ?_, hKk⟩
    have hpos : ∀ᵐ ω ∂S.P (φ k), ∀ n,
        0 < (heatMass 1 (S.measure (φ k) 0 ω) (e' n)).toReal :=
      ae_all_iff.2 fun n => (hpre S (φ k) h1 h2 h3 1 0 (e' n) (inv_le_one_of_one_le₀ hq) hq
        le_rfl hq0.le (he' n)).1
    filter_upwards [hpos, hMk] with ω hω hωM n
    refine ⟨?_, ?_⟩
    · simpa [stationaryObs] using hω n
    · have := hωM (e' n) (he' n)
      rw [measure_eq S (φ k) 0] at hω
      simpa [stationaryObs, measureHeight, measure_eq S (φ k)] using this)
  -- the supremum over the dense points
  set Se : Ω → ℝ≥0∞ := fun ω => ⨆ n, ENNReal.ofReal |measureHeight 1 (ν 0 ω) (e' n)|
  have hI' : ∫⁻ ω, Se ω ^ p ∂P ≤ ENNReal.ofReal K ^ p := hI
  have hmY : ∀ n, AEMeasurable (fun ω => measureHeight 1 (ν 0 ω) (e' n)) P := fun n =>
    Real.measurable_log.comp_aemeasurable (fddTendsto_aemeasurable_limit hfam n)
  have hSe : AEMeasurable Se P :=
    AEMeasurable.iSup fun n => ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable (hmY n))
  have hfinS : ∀ᵐ ω ∂P, Se ω < ⊤ := by
    have h := ae_lt_top' (hSe.pow_const p) ((hI'.trans_lt
      (ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)).ne)
    filter_upwards [h] with ω hω
    exact (ENNReal.rpow_lt_top_iff_of_pos hp0).1 hω
  refine ⟨fun ω => (Se ω).toReal, ?_, ?_⟩
  · filter_upwards [hfinS, ae_heatMass_all (thetaStar η) S hφ hconv 0] with ω hS hH x hx
    by_contra hlt
    rw [not_le] at hlt
    have hcont : ContinuousAt (fun x => |measureHeight 1 (ν 0 ω) x|) x :=
      continuous_abs.continuousAt.comp (continuousAt_measureHeight (hH 2 two_pos 0).2
        (ENNReal.toReal_pos (hH 1 one_pos x).1.ne' (hH 1 one_pos x).2.ne))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hlt))
    obtain ⟨n, hnq, hnd⟩ := exists_denseSeq_near hq0 hx hδ
    have hen : e' n = e n := ite_eq_left hnq
    have h1 : (Se ω).toReal < |measureHeight 1 (ν 0 ω) (e' n)| := by
      rw [hen]; exact hball hnd
    have h2 : |measureHeight 1 (ν 0 ω) (e' n)| ≤ (Se ω).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hS.ne).1
        (le_iSup (fun n => ENNReal.ofReal |measureHeight 1 (ν 0 ω) (e' n)|) n)
    exact absurd h2 (not_le.2 h1)
  · have hm : AEStronglyMeasurable (fun ω => (Se ω).toReal) P :=
      (ENNReal.measurable_toReal.comp_aemeasurable hSe).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hm,
      ENNReal.toReal_ofReal hp0.le]
    have hle : ∫⁻ ω, ‖(Se ω).toReal‖ₑ ^ p ∂P ≤ ENNReal.ofReal K ^ p := by
      refine le_trans (lintegral_mono fun ω => ?_) hI'
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    calc (∫⁻ ω, ‖(Se ω).toReal‖ₑ ^ p ∂P) ^ (1 / p) ≤ (ENNReal.ofReal K ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hle (by positivity)
      _ = ENNReal.ofReal K := by rw [one_div, ENNReal.rpow_rpow_inv hp0.ne']

end KPZ.SHF.StationaryProof
