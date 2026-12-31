module

public import Phi44Eps.Statements.S10.FixedPoint
import Phi44Eps.Proofs.S1112.Covariance.FixedCov
import Phi44Eps.Proofs.S1112.Covariance.Rotation
import Phi44Eps.Proofs.S10.Calculus.Tests

/-!
# The profile of the fixed point is invariant under orthogonal maps

Paper `paper/phi44eps.tex`, line 3891 ("By the symmetries of `Φ` the measure `ρ` is invariant under orthogonal transformations"). The symmetry comes from (e.fix.decay), line 3496, for the critical law with `g = 1` and its image
under an orthogonal map `O`, at the same lengths. The distance of the two laws contains the norm of the difference of `P_R` and of its image. It tends to zero, so `P_*` is invariant.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.LimitCov

open KernelNorm

/-- **`P_*` is invariant under orthogonal maps**, from (e.fix.decay) and Proposition 10.1 for the measures. -/
theorem fixedProfile_rotate_of (h : CriticalLawDecay.Stmt) (h' : FixedPointUniqueness.partShapes.Stmt) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ O : Space ≃ₗᵢ[ℝ] Space, (fixedProfile ε).map O = fixedProfile ε := by
  obtain ⟨R₁, hR₁, hB⟩ := h
  obtain ⟨c₀, -, hB⟩ := hB R₁ le_rfl
  obtain ⟨ε₁, C, hε₁, H1⟩ := hB c₀ le_rfl
  obtain ⟨ε₂, hε₂, H2⟩ := exists_limits_shapes h'
  obtain ⟨D, hD, hunit⟩ := exists_rotate_bound
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε h0 hlt O => ?_⟩
  obtain ⟨hϖ, H1⟩ := H1 ε h0 (hlt.trans_le (min_le_left _ _))
  set L := lateLength R₁ ε 1
  have hL : 0 < L := mul_pos hR₁ (Real.exp_pos _)
  let N : ℕ → ℝ := fun k => L * k
  have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hL
  obtain ⟨hP, hPc, -⟩ := H2 ε h0 (hlt.trans_le (min_le_right _ _)) N hN
  set P : ℕ → Measure Space := fun k => runningProfile ε 1 (criticalMass ε 1) (N k)
  have hfin : ∀ᶠ k in atTop, IsFiniteMeasure (P k) := by
    filter_upwards [(hPc (fun _ => 1) continuous_const ⟨1, 0, fun z => by simp⟩).2.1] with k hk
    exact (integrable_const_iff.1 hk).resolve_left one_ne_zero
  let η : ℕ → ℝ := fun k => |C| * ε ^ 2 * (k : ℝ) ^ (-rateExp c₀ ε)
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hϖ).comp tendsto_natCast_atTop_atTop).const_mul (|C| * ε ^ 2)
  have hd : ∀ᶠ k in atTop, displacementNorm (signedDiff (P k) ((P k).map O)) ≤ ENNReal.ofReal (η k) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    refine le_trans ?_ ((le_self_add.trans (H1 1 1 L L one_pos one_pos le_rfl le_rfl O k hk')).trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [lawDistance]
      refine le_trans ?_ (le_add_right (le_add_right (le_add_right le_rfl)))
      exact self_le_add_left _ _
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ε)) (Real.rpow_nonneg (zero_le_one.trans hk') _)
  have hmapfin : IsFiniteMeasure ((fixedProfile ε).map O) := Measure.isFiniteMeasure_map _ _
  refine ext_of_unitTests fun a b u v hu hv => ?_
  have hc := isCc_corr ⟨hu.contDiff.continuous, unitTest_compact hu⟩ ⟨hv.contDiff.continuous, unitTest_compact hv⟩
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖corr u v x‖ ≤ M := hc.1.bounded_above_of_compact_support hc.2
  have l1 := (hPc _ hc.1 ⟨M, 0, fun z => by simpa using hM z⟩).2.2
  have l2 := (hPc _ (hc.1.comp O.continuous) ⟨M, 0, fun z => by simpa using hM (O z)⟩).2.2
  rw [integral_map O.continuous.measurable.aemeasurable hc.1.aestronglyMeasurable]
  have key : |∫ z, corr u v z ∂fixedProfile ε - ∫ z, (corr u v ∘ O) z ∂fixedProfile ε| ≤ D * 0 := by
    refine le_of_tendsto_of_tendsto (l1.sub l2).abs (hη.const_mul D) ?_
    filter_upwards [hd, hfin] with k h1 h2
    exact hunit (P k) O (η k) (by positivity) h1 a b u v hu hv
  rw [mul_zero] at key
  exact (sub_eq_zero.1 (abs_nonpos_iff.1 key)).symm

end Phi44Eps.Proofs.LimitCov
