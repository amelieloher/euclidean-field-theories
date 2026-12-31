module

public import KPZ.Defs.TrialOperators
import KPZ.Proofs.Sec06.Expansion.ObservationTime
import KPZ.Proofs.Sec06.Expansion.MeasurableCoefficients
import KPZ.Proofs.Sec06.Expansion.CoefficientLimit
import KPZ.Proofs.Foundations.TorusMeasures.ProjectedVariation
import KPZ.Proofs.Foundations.WeakCoordinate.Coordinate
import KPZ.Proofs.Closed.FoundationsStationaryLaw
import KPZ.Proofs.Foundations.Noise.Existence
import KPZ.Proofs.Foundations.Noise.RegularVersion
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral

/-! The time measurability of torus coefficients in Step 3 of the proof of Theorem 6.4,
using the pointwise small-coupling observation limits. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace KPZ.Expansion

open Foundations

private theorem projected_indicator_integral {l : ℝ≥0∞} (hl : 1 ≤ l) (hlt : l < ⊤)
    {n : ℕ} {S : Set (Fin n → Plane)} (hS : MeasurableSet S)
    (ν : PositionMeasures n) (hν : IsProjectedMeasure l ν) :
    integrateSigned ν ((projectPositions l ⁻¹' S).indicator (fun _ => 1)) = ν S := by
  have hπ := (projectedPositionVariation.1 l hl hlt n).1
  let _ : IsFiniteMeasure ν.variation :=
    SignedMeasure.totalVariation_eq_variation ν ▸ inferInstance
  unfold integrateSigned
  rw [VectorMeasure.integral_indicator_const 1 (hπ hS)]
  change 1 * ν (projectPositions l ⁻¹' S) = _
  rw [one_mul, ← VectorMeasure.map_apply _ hπ hS, hν]

private theorem eval_expansionPolynomial {n : ℕ} (K : ℕ) (u : ℝ)
    (B : ℕ → PositionMeasures n) (S : Set (Fin n → Plane)) :
    expansionPolynomial K u B S = expansionPolynomial K u (fun j => B j S) := by
  let e : PositionMeasures n →ₗ[ℝ] ℝ :=
    { toFun := fun ν => ν S
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change e (expansionPolynomial K u B) = _
  rw [expansionPolynomial, map_sum]
  simp only [map_smul]
  rfl

/-- Every torus expansion of fixed order has setwise measurable coefficients
on the time interval where the expansion is uniform. -/
public theorem torusCoefficient_measurable {η : Mollifier} {l : ℝ≥0∞}
    (hl : 1 ≤ l) (hlt : l < ⊤) {d u₀ C : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hu₀ : 0 < u₀)
    (hC : 0 ≤ C) (a : ObservationShape) (k : ℕ)
    (B : Set.Icc (0 : ℝ) 1 → ℕ → PositionMeasures a.positions)
    (h : ∀ (T : Set.Icc (0 : ℝ) 1), ∀ (Ω : Type) [MeasurableSpace Ω]
      (Q : Measure Ω) [IsProbabilityMeasure Q] (ξ : NoiseSpace l → Ω → ℝ),
      IsRegularWhiteNoise l ξ Q → ∀ v, WeakCoupling η u₀ d v →
      ∀ μ, IsStationaryLaw η d v l μ → ∃ ν : PositionMeasures a.positions,
        IsObservation η d v μ Q ξ T a ν ∧
        ExpansionError (weightedVariation 1) k C (referenceCoupling η d v) ν (B T))
    (j : ℕ) (hj : j ≤ k) (S : Set (Fin a.positions → Plane)) (hS : MeasurableSet S) :
    Measurable (fun T => B T j S) := by
  classical
  let n := a.positions
  let I := Set.Icc (0 : ℝ) 1
  let f : (Fin n → Plane) → ℝ := (projectPositions l ⁻¹' S).indicator (fun _ => 1)
  have hπ := projectedPositionVariation.1 l hl hlt n
  have hf : Measurable f := measurable_const.indicator (hπ.1 hS)
  have hp : IsPeriodicTest l f := by
    intro β hβ X
    change (if projectPositions l (X + β) ∈ S then _ else _) =
      (if projectPositions l X ∈ S then _ else _)
    rw [hπ.2.2.1 β hβ X]
  have hb (X : Fin n → Plane) : |f X| ≤ 1 := by
    by_cases h : X ∈ projectPositions l ⁻¹' S
    · simp [f, indicator_of_mem h _]
    · simp [f, indicator_of_notMem h _]
  obtain ⟨uI,huI,_,inv,_,_,hinv,_,_⟩ := weakCouplingCoordinate η
  let m := min uI u₀
  have hm : 0 < m := lt_min huI hu₀
  let δ (N : ℕ) := m / (1 + (N : ℝ))
  have hδ (N : ℕ) : 0 < δ N := div_pos hm (by positivity)
  have hδm (N : ℕ) : δ N ≤ m := div_le_self hm.le (le_add_of_nonneg_right (by positivity))
  let x (i : Fin (k+1)) : ℝ := ((i : ℕ) + 1 : ℝ) / (k + 1)
  have hk : 0 < (k + 1 : ℝ) := by positivity
  have hx : Function.Injective x := by
    intro i j hij
    apply Fin.ext
    have hu := (div_left_inj' hk.ne').mp hij
    exact_mod_cast add_right_cancel hu
  have hx₀ (i : Fin (k+1)) : 0 < x i := div_pos (by positivity) hk
  have hx₁ (i : Fin (k+1)) : x i ≤ 1 := (div_le_one₀ hk).mpr (by
    have hi : (i : ℕ) ≤ k := Nat.le_of_lt_succ i.isLt
    exact add_le_add_left (by exact_mod_cast hi) _)
  let u (N : ℕ) (i : Fin (k+1)) := δ N * x i
  have hu (N i) : 0 < u N i := mul_pos (hδ N) (hx₀ i)
  have hu₁ (N i) : u N i ≤ δ N := mul_le_of_le_one_right (hδ N).le (hx₁ i)
  let v (N : ℕ) (i : Fin (k+1)) :=
    inv (u N i / (1 + u N i * (Real.log (1 / d) / (2 * Real.pi))))
  have hwin (N i) : WeakCoupling η u₀ d (v N i) ∧ referenceCoupling η d (v N i) = u N i := by
    have he := (hu₁ N i).trans (hδm N)
    obtain ⟨hw,huv⟩ := hinv d ⟨hd,hd₁⟩ (u N i) ⟨hu N i,he.trans (min_le_left _ _)⟩
    exact ⟨⟨hw.d_pos,hw.d_le_one,hw.v_pos,hw.below_pole,hw.coupling_pos,
      huv.trans_le (he.trans (min_le_right _ _))⟩, huv⟩
  have hdl : ENNReal.ofReal d ≤ l := (ENNReal.ofReal_le_one.mpr hd₁).trans hl
  have hμex (N i) := stationaryLaw η d (v N i) l hd (hwin N i).1.v_pos.le hdl hlt
  choose μ hμ _ using hμex
  obtain ⟨Ω,mΩ,Q,ξ,hQ,hξ⟩ := whiteNoiseExists l (zero_lt_one.trans_le hl)
  let _ := mΩ
  let _ := hQ
  obtain ⟨ζ,hζ,_⟩ := regularVersion l Ω Q ξ hξ
  let Y (N : ℕ) (i : Fin (k+1)) (T : I) :=
    ∫ z, observationSampleIntegral η d (v N i) ζ T a f z ∂observationInputLaw (μ N i) Q
  have hY (N i) : Measurable (Y N i) :=
    measurable_observationExpectation hd (hwin N i).1.v_pos.le hdl hlt hζ (hμ N i) a hf
  let P (_ : ℕ) (T : I) (j : ℕ) := B T j S
  let ε (N : ℕ) := C * (δ N) ^ (k + 1)
  have hε (N : ℕ) : 0 ≤ ε N := by positivity
  have happrox (N i T) : |Y N i T - expansionPolynomial k (δ N * x i) (P N T)| ≤ ε N := by
    obtain ⟨ν,hν,herr⟩ := h T Ω Q ζ hζ (v N i) (hwin N i).1 (μ N i) (hμ N i)
    have hνS := projected_indicator_integral hl hlt hS ν hν.1
    have hνval : Y N i T = ν S := (hν.2 f hf hp hb).2.symm.trans hνS
    rw [hνval]
    have hP' : (ν - expansionPolynomial k (u N i) (B T)) S =
        ν S - expansionPolynomial k (δ N * x i) (P N T) := by
      change ν S - expansionPolynomial k (u N i) (B T) S = _
      rw [eval_expansionPolynomial]
    have hh := (SignedMeasure.enorm_le_totalVariation (ν - expansionPolynomial k (u N i) (B T)) S).trans
      (measure_mono (Set.subset_univ S))
    rw [Real.enorm_eq_ofReal_abs, hP', ← ordinaryVariation_mass] at hh
    change weightedVariation 1 (ν - expansionPolynomial k (referenceCoupling η d (v N i)) (B T)) ≤ _ at herr
    rw [(hwin N i).2] at herr
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hh.trans herr)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu N i).le (hu₁ N i) _) hC)
  let j' : Fin (k+1) := ⟨j, by omega⟩
  have hlim : Tendsto (fun N => ε N / (δ N) ^ (j' : ℕ)) atTop (𝓝 0) := by
    have hδlim : Tendsto δ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    have he (N : ℕ) : ε N / δ N ^ (j' : ℕ) = C * δ N ^ (k + 1 - j) := by
      dsimp only [ε, j']
      have he : δ N ^ (k + 1) = δ N ^ (k + 1 - j) * δ N ^ j := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [he, ← mul_assoc]
      exact mul_div_cancel_right₀ _ (pow_pos (hδ N) j).ne'
    simp_rw [he]
    simpa only [zero_pow (show k + 1 - j ≠ 0 by omega), mul_zero] using
      (hδlim.pow (k + 1 - j)).const_mul C
  exact measurable_of_sampled_polynomials k x hx P Y hY δ hδ ε hε happrox j' hlim
    (fun T => B T j S) (fun _ => tendsto_const_nhds)

end KPZ.Expansion
