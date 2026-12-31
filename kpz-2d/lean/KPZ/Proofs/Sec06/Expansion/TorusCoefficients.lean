module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.Expansion.FiniteObservation
public import KPZ.Proofs.Sec06.Expansion.PolynomialData
import KPZ.Proofs.Sec06.Expansion.Successive
import KPZ.Proofs.Sec06.Expansion.CoefficientLimit
import KPZ.Proofs.Sec06.Expansion.Variation
import KPZ.Proofs.Sec06.OneStep.Projected
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Foundations.WeakCoordinate.Coordinate
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Foundations.Noise.Existence
import KPZ.Proofs.Foundations.Noise.RegularVersion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! At fixed cutoff and period the finite coefficients converge geometrically
as the recursion length grows, Step 3 of the proof of Theorem 6.4. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace KPZ.Expansion

open Foundations

private theorem observation_unique {η : Mollifier} {d v : ℝ} {μ : Measure Height}
    {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}
    {T : ℝ} {a : ObservationShape} {ν ρ : PositionMeasures a.positions}
    (hν : IsObservation η d v μ Q ξ T a ν) (hρ : IsObservation η d v μ Q ξ T a ρ) : ν = ρ := by
  apply OneStep.projected_ext projectedPositionVariation hl hlt hν.1 hρ.1
  intro f hf hp hb
  exact (hν.2 f hf hp hb).2.trans (hρ.2 f hf hp hb).2.symm

private theorem eventually_small_step {b c₀ u₀ : ℝ} (hb : 0 < b) (hc₀ : 0 < c₀)
    (hu₀ : 0 < u₀) :
    ∀ᶠ N : ℕ in atTop, Real.exp (-b * N) ≤ u₀ ∧ Real.exp (-b * N) * (2 + N) ≤ c₀ := by
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hb))
  have ht₀ : Tendsto (fun N : ℕ => Real.exp (-b * N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_comm b] using ht
  have ht₁ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb).comp
    (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have ht₂ : Tendsto (fun N : ℕ => Real.exp (-b * N) * (2 + N)) atTop (𝓝 0) := by
    have hh := ht₁.const_mul (Real.exp (2*b))
    rw [mul_zero] at hh
    refine hh.congr fun N => ?_
    simp only [Function.comp_apply, Real.rpow_one]
    rw [← mul_assoc, mul_comm (Real.exp (2 * b)), mul_assoc, ← Real.exp_add, add_comm (N : ℝ),
      mul_comm (2 + (N : ℝ))]
    congr 2
    ring
  exact ((ht₀.eventually (gt_mem_nhds hu₀)).and (ht₂.eventually (gt_mem_nhds hc₀))).mono
    fun _ h => ⟨h.1.le, h.2.le⟩

private theorem tendsto_signed_eval {n : ℕ} (P : ℕ → PositionMeasures n) (B : PositionMeasures n)
    (hP : Tendsto (fun N => weightedVariation 1 (P N - B)) atTop (𝓝 0))
    (S : Set (Fin n → Plane)) : Tendsto (fun N => P N S) atTop (𝓝 (B S)) := by
  have he : Tendsto (fun N => (weightedVariation 1 (P N - B)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hP
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hε))
  refine ⟨N, fun p hp => ?_⟩
  rw [dist_eq_norm]
  exact ((SignedMeasure.norm_le_totalVariation (P p - B) S).trans
    (ENNReal.toReal_mono (measure_ne_top (P p - B).totalVariation _)
      (measure_mono (Set.subset_univ S)))).trans_lt (by
        simpa only [ordinaryVariation_mass] using hN p hp)

private theorem projected_of_tendsto {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤) {n : ℕ}
    (P : ℕ → PositionMeasures n) (B : PositionMeasures n)
    (hP : Tendsto (fun N => weightedVariation 1 (P N - B)) atTop (𝓝 0))
    (hproj : ∀ᶠ N in atTop, IsProjectedMeasure l (P N)) :
    IsProjectedMeasure l B := by
  change B.map (projectPositions l) = B
  ext S hS
  have hπ := (projectedPositionVariation.1 l hl hlt n).1
  rw [VectorMeasure.map_apply _ hπ hS]
  apply tendsto_nhds_unique (tendsto_signed_eval P B hP (projectPositions l ⁻¹' S))
  apply (tendsto_signed_eval P B hP S).congr'
  filter_upwards [hproj] with N hN
  rw [← VectorMeasure.map_apply _ hπ hS, hN]

/-- At fixed cutoff, period and observation time the finite approximants have
limits in variation, with a uniform geometric convergence rate. -/
public theorem torusCoefficientLimits (η : Mollifier) (K n : ℕ) :
    ∃ c₀ u₀ c D C c₁ : ℝ, 0 < c₀ ∧ 0 < u₀ ∧ 0 < c ∧ 0 < D ∧ 0 < C ∧ 0 < c₁ ∧
    ∃ (N₀ : ℕ) (A : ℝ) (αs : ℕ → ℕ → ℝ) (αo : ℕ → ℕ → ℕ → ℝ),
    1 ≤ N₀ ∧ 1 ≤ A ∧ (∀ m, 3 ≤ αs m 0 ∧ StrictMono (αs m)) ∧
    (∀ m r, 3 ≤ αo m r 0 ∧ StrictMono (αo m r)) ∧
    ∀ (d : ℝ), 0 < d → d ≤ 1 → ∀ l : ℝ≥0∞, 1 ≤ l → l < ⊤ →
    ∀ T ∈ Set.Icc (0 : ℝ) 1, ∀ n₀ n₁ n₂ r₁ r₂ : ℕ,
    let a : ObservationShape := ⟨n₀,0,n₁,n₂,r₁,r₂⟩
    a.size ≤ n →
    ∃ (P : ℕ → ℕ → PositionMeasures a.positions) (B : ℕ → PositionMeasures a.positions),
      (∀ N ≥ 1, Nonempty (PolynomialData η K n A αs αo d l T N n₀ n₁ n₂ r₁ r₂ (P N))) ∧
      (∀ j ≤ K, IsProjectedMeasure l (B j) ∧ weightedVariation 1 (B j) ≤ ENNReal.ofReal C ∧ ∀ N ≥ N₀,
        weightedVariation 1 (P N j - B j) ≤ ENNReal.ofReal (C * Real.exp (-c₁ * N))) ∧
      (∀ N ≥ N₀, ∀ f : (Fin a.positions → Plane) → ℝ, Measurable f → IsPeriodicTest l f →
        (∀ X, |f X| ≤ 1) → integrateSigned (P N 0) f = observationFreeIntegral l T a f) ∧
      ∀ N ≥ N₀, ∀ (Ω : Type) [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (ξ : NoiseSpace l → Ω → ℝ), IsRegularWhiteNoise l ξ Q →
        ∀ v, WeakCoupling η u₀ d v → referenceCoupling η d v * (1 + N) ≤ c₀ →
          ∀ μ, IsStationaryLaw η d v l μ → ∃ ν : PositionMeasures a.positions,
            IsObservation η d v μ Q ξ T a ν ∧
              weightedVariation 1 (ν - expansionPolynomial K (referenceCoupling η d v) (P N)) ≤
                ENNReal.ofReal (D * (1 + (N : ℝ)) ^ D *
                  (referenceCoupling η d v ^ (K + 1) + Real.exp (-c * N))) := by
  classical
  obtain ⟨c₀,u₀,c,D,hc₀,hu₀,hc,hD,G,A,αs,αo,hG,hA,hαs,hαo,hP⟩ := finiteObservationPolynomial η K n
  obtain ⟨uI,huI,_,inv,_,_,hinv,_,_⟩ := weakCouplingCoordinate η
  obtain ⟨C,hC,Nₛ,hsub⟩ := successive_coefficients K hc hD.le
  let c₁ := c / (2 * ((K : ℝ) + 1))
  let r := Real.exp (-c₁)
  have hc₁ : 0 < c₁ := div_pos hc (by positivity)
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc₁)
  have hwin : 0 < min uI u₀ := lt_min huI hu₀
  obtain ⟨Nw,hNw⟩ := eventually_atTop.1
    (eventually_small_step (div_pos hc (by positivity : 0 < (K : ℝ) + 1)) hc₀ hwin)
  let N₀ := max 1 (max Nₛ Nw)
  let C₀ := C / (1 - r)
  have hC₀ : 0 < C₀ := div_pos hC (sub_pos.mpr hr₁)
  refine ⟨c₀,u₀,c,D,C₀ + G N₀,c₁,hc₀,hu₀,hc,hD,
    add_pos_of_pos_of_nonneg hC₀ (hG N₀),hc₁,N₀,A,αs,αo,le_max_left _ _,hA,hαs,hαo,?_⟩
  intro d hd hd₁ l hl hlt T hT n₀ n₁ n₂ r₁ r₂ a ha
  have hex (N : ℕ) (hN : 1 ≤ N) := hP d hd hd₁ l hl hlt T hT N hN n₀ n₁ n₂ r₁ r₂ ha
  choose P₀ hdata hproj hfree herr using hex
  let P (N : ℕ) (j : ℕ) : PositionMeasures a.positions :=
    if hN : 1 ≤ N then P₀ N hN j else 0
  have hP₀ (N : ℕ) (hN : 1 ≤ N) : P N = P₀ N hN := by
    funext j
    simp only [P, dite_eq_left hN]
  obtain ⟨Ω, mΩ, Q, ξ, hQ, hξ⟩ := whiteNoiseExists l (zero_lt_one.trans_le hl)
  let _ := mΩ
  let _ := hQ
  obtain ⟨ζ,hζ,_⟩ := regularVersion l Ω Q ξ hξ
  have hsuccess (N : ℕ) (hN : N₀ ≤ N) (j : ℕ) (hj : j ≤ K) :
      weightedVariation 1 (P (N + 1) j - P N j) ≤ ENNReal.ofReal (C * r ^ N) := by
    rw [show r ^ N = Real.exp (-c₁ * N) by
      dsimp only [r]; rw [← Real.exp_nat_mul, mul_comm]]
    apply hsub P N (by omega) _ j hj
    intro u hu
    have hsmall := hNw N (by omega)
    let v := inv (u / (1 + u * (Real.log (1 / d) / (2 * Real.pi))))
    have hui : u ≤ uI := hu.2.trans (hsmall.1.trans (min_le_left _ _))
    obtain ⟨hw, huv⟩ := hinv d ⟨hd,hd₁⟩ u ⟨hu.1,hui⟩
    have hwu : WeakCoupling η u₀ d v :=
      ⟨hw.d_pos, hw.d_le_one, hw.v_pos, hw.below_pole, hw.coupling_pos,
        huv.trans_le (hu.2.trans (hsmall.1.trans (min_le_right _ _)))⟩
    have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hd₁).trans hl
    obtain ⟨μ,hμ,_⟩ := stationaryLaw η d v l hd hw.v_pos.le hdl hlt
    have hcoupl (L : ℕ) (hL : L ≤ N + 1) :
        referenceCoupling η d v * (1 + L) ≤ c₀ := by
      have hh : (1 : ℝ) + L ≤ 2 + N := by
        have hreal : (L : ℝ) ≤ N + 1 := by exact_mod_cast hL
        linarith only [hreal]
      change referenceCoupling η d v = u at huv
      rw [huv]
      exact (mul_le_mul hu.2 hh (by positivity) (Real.exp_pos _).le).trans hsmall.2
    have hN₁ : 1 ≤ N := by omega
    obtain ⟨ν,hν,herrN⟩ := herr N hN₁ Ω Q ζ hζ v hwu (hcoupl N (by omega)) μ hμ
    obtain ⟨ν',hν',herrN'⟩ := herr (N+1) (by omega) Ω Q ζ hζ v hwu (hcoupl (N+1) le_rfl) μ hμ
    have hνeq := observation_unique hl hlt hν' hν
    change referenceCoupling η d v = u at huv
    rw [huv, ← hP₀ N hN₁] at herrN
    rw [hνeq, huv, ← hP₀ (N+1) (by omega)] at herrN'
    refine ⟨ν, fun L hL => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl
    · exact herrN
    · exact herrN'
  have hexB (j : ℕ) (hj : j ≤ K) :=
    coefficientLimit_geometric (fun N => P N j) hr.le hr₁ hC.le N₀ (fun N hN => hsuccess N hN j hj)
  choose B₀ hclose hlim using hexB
  let B (j : ℕ) : PositionMeasures a.positions := if hj : j ≤ K then B₀ j hj else 0
  refine ⟨P,B,?_,?_,?_,?_⟩
  · intro N hN
    rw [hP₀ N hN]
    exact hdata N hN
  · intro j hj
    simp only [B, dite_eq_left hj]
    refine ⟨projected_of_tendsto hl hlt (fun N => P N j) _ (hlim j hj)
      (eventually_atTop.2 ⟨1, fun N hN => ?_⟩), ?_, fun N hN => ?_⟩
    · rw [hP₀ N hN]
      exact (hproj N hN j hj).1
    · have hfirst := hclose j hj N₀ le_rfl
      have hh : weightedVariation 1 (B₀ j hj - P N₀ j) ≤ ENNReal.ofReal C₀ := by
        rw [show B₀ j hj - P N₀ j = -(P N₀ j - B₀ j hj) by abel,
          ← neg_one_smul ℝ (P N₀ j - B₀ j hj), weightedVariation_smul, abs_neg, abs_one,
          ENNReal.ofReal_one, one_mul]
        exact hfirst.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right hC.le (pow_le_one₀ hr.le hr₁.le)) (sub_pos.mpr hr₁).le))
      rw [show B₀ j hj = (B₀ j hj - P N₀ j) + P N₀ j by abel]
      refine (weightedVariation_add 1 _ _).trans ((add_le_add hh ?_).trans_eq
        (ENNReal.ofReal_add hC₀.le (hG N₀)).symm)
      rw [hP₀ N₀ (le_max_left _ _)]
      exact (hproj N₀ (le_max_left _ _) j hj).2
    · have h := hclose j hj N hN
      rw [show r ^ N = Real.exp (-c₁ * N) by
        dsimp only [r]; rw [← Real.exp_nat_mul, mul_comm]] at h
      apply h.trans
      apply ENNReal.ofReal_le_ofReal
      rw [show C * Real.exp (-c₁ * N) / (1 - r) = C₀ * Real.exp (-c₁ * N) by
        dsimp only [C₀]; ring]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hG N₀)) (Real.exp_pos _).le
  · intro N hN f hf hp hb
    rw [hP₀ N (by omega)]
    exact hfree N (by omega) f hf hp hb
  · intro N hN Ω _ Q _ ξ hξ v hw hu μ hμ
    rw [hP₀ N (by omega)]
    exact herr N (by omega) Ω Q ξ hξ v hw hu μ hμ

end KPZ.Expansion
