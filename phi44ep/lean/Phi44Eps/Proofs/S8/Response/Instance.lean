module

public import Phi44Eps.Proofs.S8.Response.Rates
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.Response.Derivatives
import Phi44Eps.Proofs.S8.Response.HeatMoment
import Phi44Eps.Proofs.S8.Response.Primes

/-!
# The primed sums satisfy the system

Paper `paper/phi44eps.tex`, lines 2339–2356: on an interval on which the law is weak, the sums of the primed cumulants and of the cumulants satisfy the equations and inequalities of `System`
(`Barrier.lean`), with a constant that depends on `C_w` only.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.InsertionResponse

/-- What is used of the weak region at the length `S`. -/
structure InRegion (Cw η ε : ℝ) (g : ℝ≥0∞) (lam S : ℝ) : Prop where
  finite : cutSusceptibility ε g lam S < ⊤
  strip : |runningMass ε g lam S - 1| ≤ 1 / 10
  bounds : WeakBounds Cw ε g lam S
  slow : Slow ε g lam S
  small : runningCoupling ε g lam S ≤ η

/-- The second moment of `K_S`. -/
@[expose] noncomputable def heatMoment (S : ℝ) : ℝ := ∑' x, smoothingKernel S x * siteNorm x ^ 2

/-- The system for the insertion at the length `r`. -/
@[expose] def SumSystem (ε : ℝ) (g : ℝ≥0∞) (lam r R₁ A : ℝ) : Prop :=
  System (cutChi ε g lam) (fun S => dSum ε g lam S (flowKernel ε r) 1 (wOne 1))
    (fun S => rSum (cutLaw ε g lam S 0) 2 (wOne 2)) (fun S => dSum ε g lam S (flowKernel ε r) 2 (wOne 2))
    (fun S => rSum (cutLaw ε g lam S 0) 3 (wOne 3)) (fun S => dSum ε g lam S (flowKernel ε r) 3 (wOne 3))
    (fun S => rSum (cutLaw ε g lam S 0) 1 wDist₁) (fun S => dSum ε g lam S (flowKernel ε r) 1 wDist₁)
    (fun S => rSum (cutLaw ε g lam S 0) 2 wDist₂) (fun S => dSum ε g lam S (flowKernel ε r) 2 wDist₂)
    (fun S => alphaExp ε * cutMass ε S) (massLoop ε g lam) (couplingLoop ε g lam) (fun S => insertedMassLoop ε g lam S r) heatMoment r R₁ A

theorem exists_system {Cw : ℝ} (hCw : 0 ≤ Cw) : ∃ A ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ (ε : ℝ) (g : ℝ≥0∞) (lam r R₁ : ℝ), IsFlowParam ε g lam → 1 ≤ r → r ≤ R₁ →
    (∀ S ∈ Icc r R₁, InRegion Cw η ε g lam S) →
    SumSystem ε g lam r R₁ A ∧ ∀ S ∈ Icc r R₁, 0 < rSum (cutLaw ε g lam S 0) 2 (wOne 2) ∧ insertedMassLoop ε g lam S r ≤ C * runningCoupling ε g lam S *
      (dSum ε g lam S (flowKernel ε r) 2 (wOne 2) * cutChi ε g lam S / (dSum ε g lam S (flowKernel ε r) 1 (wOne 1) * rSum (cutLaw ε g lam S 0) 2 (wOne 2))) := by
  obtain ⟨A, hA, hwb⟩ := exists_weak_bounds hCw
  obtain ⟨B, hB, hk⟩ := heat_second_moment
  obtain ⟨D, hD, hK⟩ := exists_kernel_le
  obtain ⟨_, _, M, hM, hχb⟩ := exists_chi_bounds
  have hC : 0 ≤ 6 * D * M ^ 2 := by positivity
  refine ⟨A + B, by positivity, 6 * D * M ^ 2, hC, 1 / (32 * (6 * D * M ^ 2 + 1)), by positivity, fun ε g lam r R₁ hp hr1 hrR hw => ?_⟩
  have hr : 0 < r := one_pos.trans_le hr1
  have hQ := isInsertion_flowKernel hp hr
  have hd := decays_flowKernel hp hr
  have h1 (S : ℝ) (hS : S ∈ Icc r R₁) : 1 ≤ S := hr1.trans hS.1
  have h0 (S : ℝ) (hS : S ∈ Icc r R₁) : 0 < S := hr.trans_le hS.1
  have hX (S : ℝ) (hS : S ∈ Icc r R₁) : 0 < cutChi ε g lam S := (shapeSeries ε g lam S hp (h0 S hS) (hw S hS).finite).chi_pos
  have hX' (S : ℝ) (hS : S ∈ Icc r R₁) : 0 < dSum ε g lam S (flowKernel ε r) 1 (wOne 1) := by
    rw [← insertedChi_eq hp hQ hd (h0 S hS) (hw S hS).finite]
    exact insertedChi_pos hp (h0 S hS) (hw S hS).finite hr
  have hb (S : ℝ) (hS : S ∈ Icc r R₁) := hwb ε g lam S hp (h0 S hS) (hw S hS).finite (hw S hS).strip (hw S hS).bounds
  have hV' (S : ℝ) (hS : S ∈ Icc r R₁) := dSum_two_nonneg (ε := ε) (g := g) (lam := lam) (R := S) (r := r) hp (h0 S hS) hr
  have hι (S : ℝ) (hS : S ∈ Icc r R₁) := insertedMassLoop_le hp (h0 S hS) (hw S hS).finite hr hD.le (hK S (h1 S hS)) (hχb ε g lam S hp (h0 S hS) (hw S hS).strip).2 (hw S hS).slow (hb S hS).1
  have hσ (S : ℝ) (hS : S ∈ Icc r R₁) : HasSum (fun z => smoothingKernel S z * siteNorm z ^ 2) (heatMoment S) := (hk S (h1 S hS)).1.hasSum
  have hr₀ : r ∈ Icc r R₁ := ⟨le_rfl, hrR⟩
  have hχr := (hw r hr₀).finite
  refine ⟨?_, fun S hS => ⟨(hb S hS).1, hι S hS⟩⟩
  constructor
  case hr => exact hr
  case hA => positivity
  case pos => exact fun S hS => ⟨hX S hS, hX' S hS, (hb S hS).1, (FlowSeries.flowFactor_pos ⟨hp.1, hp.2.1.trans (by norm_num)⟩ (h0 S hS)).le⟩
  case mass => exact fun S hS => by simpa only [mass_eq] using (hw S hS).slow.mass
  case loops => exact fun S hS => ⟨(hw S hS).slow.massLoop.1, (hw S hS).slow.massLoop.2, (hw S hS).slow.couplingLoop.2⟩
  case iota =>
    refine fun S hS => (hι S hS).trans (mul_le_mul_of_nonneg_right ?_ (div_nonneg (mul_nonneg (hV' S hS) (hX S hS).le) (mul_pos (hX' S hS) (hb S hS).1).le))
    have h2 := (hw S hS).small
    rw [le_div_iff₀ (by positivity)] at h2
    linarith [(hw S hS).slow.coupling]
  case dX => exact fun S hS => logD_chi hp (h0 S hS) (hw S hS).finite
  case dX' => exact fun S hS => logD_inserted hp (h0 S hS) (hw S hS).finite hr
  case dV => exact fun S hS => logD_two hp (h0 S hS) (hw S hS).finite (hb S hS).1
  case dV' =>
    intro S hS
    obtain ⟨l, hl, h⟩ := flow_two hp hQ hd (h0 S hS) (hw S hS).finite
    refine ⟨l / 2, div_nonneg hl zero_le_two, h.congr_deriv ?_⟩
    rw [cutChi_eq hp (h0 S hS)]
    ring
  case dW' =>
    intro S hS
    obtain ⟨l, hl, h⟩ := flow_three hp hQ hd (h0 S hS) (hw S hS).finite
    refine ⟨l / 2, div_nonneg hl zero_le_two, h.congr_deriv ?_⟩
    rw [cutChi_eq hp (h0 S hS)]
    ring
  case dM' =>
    intro S hS
    obtain ⟨l, hl, h⟩ := flow_dist₁ hp hQ hd (h0 S hS) (hw S hS).finite (hσ S hS)
    refine ⟨l / 2, div_nonneg hl zero_le_two, h.congr_deriv ?_⟩
    rw [cutChi_eq hp (h0 S hS)]
    ring
  case dD' =>
    intro S hS
    obtain ⟨l, hl, h⟩ := flow_dist₂ hp hQ hd (h0 S hS) (hw S hS).finite (hσ S hS)
    refine ⟨l / 2, div_nonneg hl zero_le_two, h.congr_deriv ?_⟩
    rw [cutChi_eq hp (h0 S hS)]
    ring
  case nonneg => exact hV'
  case bW =>
    intro S hS
    have h := (hb S hS).2.1
    rw [← cutChi_eq hp (h0 S hS)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (sq_nonneg _))
  case bM =>
    intro S hS
    have h := (hb S hS).2.2.1
    rw [← cutChi_eq hp (h0 S hS)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (mul_nonneg (hX S hS).le (sq_nonneg _)))
  case bD => exact fun S hS => (hb S hS).2.2.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) (mul_nonneg (hb S hS).1.le (sq_nonneg _)))
  case bk => exact fun S hS => (hk S (h1 S hS)).2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (sq_nonneg _))
  case startX =>
    have h := response_self hp hr hχr
    rw [response, div_eq_iff (hX r hr₀).ne', insertedChi_eq hp hQ hd hr hχr] at h
    rw [mass_eq]
    exact h
  case startV =>
    rw [cutChi_eq hp hr]
    exact start_two hp hr hχr
  case startW =>
    rw [cutChi_eq hp hr]
    exact start_three hp hr hχr
  case startM =>
    rw [cutChi_eq hp hr]
    exact start_dist₁ hp hr hχr (hσ r hr₀)
  case startD =>
    rw [cutChi_eq hp hr]
    exact start_dist₂ hp hr hχr (hσ r hr₀)

end Phi44Eps.Proofs.InsertionResponse
