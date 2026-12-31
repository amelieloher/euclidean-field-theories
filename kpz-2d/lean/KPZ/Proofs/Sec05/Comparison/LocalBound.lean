module

public import KPZ.Proofs.Sec05.Comparison.Stopped
public import KPZ.Proofs.Sec05.Comparison.ApproxTest
public import KPZ.Statements.Sec05.Energy
import KPZ.Proofs.Sec05.Energy.Basic
import KPZ.Proofs.Sec05.Energy.Stationary
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Contact square bound for the product bump tests

The order-one maximiser energy verifies the incoming pair-density hypothesis
of the contact square estimate.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Comparison

/-- Apply the stopped local estimate on the support of the averaging measure. -/
public theorem exists_local_bound (h1 : ContactSquare.Stmt) (h2 : StoppedEnergy.Stmt)
    (h3 : MaximiserEnergy.Stmt) (η : Mollifier) (n : ℕ) :
    ∃ a κ D₀ u₀ K : ℝ, 0 < a ∧ 24 * (n + 2) * a ≤ κ ∧ 0 < D₀ ∧ 0 < u₀ ∧ 0 < K ∧
    ∀ {d v D s r R : ℝ} {l : ℝ≥0∞}, WeakCoupling η u₀ d v → 1 ≤ l → l < ⊤ →
      2 * d ≤ D → D ≤ D₀ → D ≤ 1 → 1 ≤ s → (s ≤ 2 ∨ l = 1) →
      r = D ^ (2 * a) → R = D ^ (-a) → 4 * r < l.toReal → R + 2 * r ≤ 2 * R →
    ∀ {μ : Measure Height}, IsStationaryLaw η d v l μ →
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {ξ : NoiseSpace l → Ω → ℝ}, IsRegularWhiteNoise l ξ P →
      let T := D ^ a
      let k := n + 2
      ∀ᵐ Y ∂centerMeasure l k (R + r),
        (∫⁻ h : Height, ∫⁻ ω in
            {ω | integratedEnergy η d v ξ s T h ω < 1 / ((2 * k : ℕ) * ((2 * k : ℕ) + 1) : ℝ)},
          ENNReal.ofReal |∫ X, multiplierChange η d v l D (bumpProduct l r Y) X
            ∂Measure.pi fun _ => maximiser s (flow η d v ξ 0 T h ω) 0| ∂P ∂μ) ≤
          ENNReal.ofReal (K * referenceCoupling η d v * D ^ (κ / 2)) := by
  obtain ⟨uE,B,huE,hE⟩ := h3 η 1 le_rfl
  obtain ⟨G,_,hder⟩ := bumpProduct_derivative (n + 2)
  obtain ⟨a,κ,D₀,uC,C,ha,hκ,hD₀,huC,hC⟩ := h1 η n B G
  let L := max C 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  let K := 2 * Real.sqrt L
  have hK : 0 < K := mul_pos (by norm_num) (Real.sqrt_pos.mpr hL)
  refine ⟨a,κ,D₀,min uE uC,K,ha,hκ,hD₀,lt_min huE huC,hK,?_⟩
  intro d v D s r R l hw hl hlt hdD hD₀' hD₁ hs hs' hr hR hrl hsupport μ hμ Ω _ P _ ξ hξ T k
  let _ : IsProbabilityMeasure μ := hμ.1
  have hD : 0 < D := by linarith [hw.d_pos]
  have hT : 0 < T := Real.rpow_pos_of_pos hD _
  have hT₁ : T ≤ 1 := Real.rpow_le_one hD.le hD₁ ha.le
  have hl₀ := zero_lt_one.trans_le hl
  have hs₀ := zero_lt_one.trans_le hs
  have hdl := (ENNReal.ofReal_le_one.mpr hw.d_le_one).trans hl
  have hr₀ : 0 < r := hr ▸ Real.rpow_pos_of_pos hD _
  have hr' : 2 * r < l.toReal := by linarith
  have hEw : WeakCoupling η uE d v :=
    { hw with coupling_le := hw.coupling_le.trans (min_le_left _ _) }
  have hCw : WeakCoupling η uC d v :=
    { hw with coupling_le := hw.coupling_le.trans (min_le_right _ _) }
  have hSt : IsAdmissibleTime l (s + T) := by
    refine ⟨by linarith, hs'.imp_left fun H => ?_⟩
    linarith
  have hA := Energy.measurable_maximiser_fixed (s + T)
  have hAp : ∀ᵐ h : Height ∂μ, IsProbabilityMeasure (maximiser (s + T) h 0) :=
    hμ.2.1.mono fun h hh => Energy.probability_maximiser hl₀ hlt (add_pos hs₀ hT) hh.1 0
  have hMom (ρ : ℝ) (hdρ : d ≤ ρ) (hρ₁ : ρ ≤ 1) :
      (∫⁻ h : Height, ENNReal.ofReal (pairDensity η l ρ (maximiser (s + T) h 0)) ∂μ) ≤
        ENNReal.ofReal (B * gammaFactor η d v ρ) := by
    have H := (hE d v hEw l hl hlt μ hμ (s + T) hSt).1 ρ hdρ hρ₁
    rw [ENNReal.ofReal_one] at H
    exact incoming_moment hl₀ (hw.d_pos.trans_le hdρ) H
  filter_upwards [centerMeasure_ae l k (R + r)] with Y hY
  let g := bumpProduct l r Y
  have hg := bumpProduct_contDiff hl₀ hr₀ Y
  have hgp := bumpProduct_periodic l r Y
  have hgb (X : Fin k → Plane) : |g X| ≤ 1 := by
    rw [abs_of_nonneg (bumpProduct_range hr₀ hr' Y X).1]
    exact (bumpProduct_range hr₀ hr' Y X).2
  have hgd (X : Fin k → Plane) : ‖fderiv ℝ g X‖ ≤ G * D ^ (-(2 * a)) := by
    refine (hder hr₀ hrl X Y).trans_eq ?_
    rw [hr, Real.rpow_neg hD.le, div_eq_mul_inv]
  have hgs (X : Fin k → Plane) (hx : g X ≠ 0) (i : Fin k) :
      torusNorm l (X i) ≤ 2 * D ^ (-a) := by
    rw [← hR]
    exact ((bumpProduct_support hr₀ hx hY) i).trans (by linarith)
  obtain ⟨hQ,hQb⟩ := hC d v hCw l hl hlt D s hdD hD₀' hs hs' g hg hgp hgb hgd hgs
    Height μ (fun h => maximiser (s + T) h 0) hA hAp hMom
  let u := referenceCoupling η d v
  have hU : 0 < u := hw.coupling_pos
  let J := L * u ^ 2 * D ^ κ
  have hJ : 0 < J := mul_pos (mul_pos hL (sq_pos_of_pos hU)) (Real.rpow_pos_of_pos hD _)
  have hQ' := (le_abs_self _).trans (hQb.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg u))
      (Real.rpow_nonneg hD.le _)))
  refine (stopped_test_average h2 hw.d_pos hw.v_pos.le hdl hlt hD hs₀ hT hJ hξ hμ
    g hg.continuous.measurable hgp hgb hQ hQ').trans_eq ?_
  congr 1
  rw [show J = (L * u ^ 2) * D ^ κ from rfl, Real.sqrt_mul (by positivity),
    Real.sqrt_mul hL.le, Real.sqrt_sq hU.le, Real.sqrt_eq_rpow (D ^ κ), ← Real.rpow_mul hD.le]
  rw [show κ * (1 / 2 : ℝ) = κ / 2 by ring]
  dsimp only [K, u]
  ring

end KPZ.Comparison
