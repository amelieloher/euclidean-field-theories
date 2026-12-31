module

public import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-! # Almost sure norm convergence of an L¹-Cauchy martingale

A subsequence converges almost surely by L¹ convergence. For each fixed time,
the distance from the state at that time is a scalar submartingale on the
remaining times. These distances extend convergence to the full sequence.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace KPZ.Foundations.Noise

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → E}

/-- The norm of a martingale increment, starting from a fixed time, is a submartingale. -/
private theorem submartingale_norm_sub (hS : Martingale S ℱ P) (m : ℕ) :
    Submartingale (fun n ω => ‖S (m + n) ω - S m ω‖)
      ⟨fun n => ℱ (m + n), fun _ _ h => ℱ.mono (Nat.add_le_add_left h m),
        fun _ => ℱ.le _⟩ P := by
  have hm (n : ℕ) := (hS.stronglyMeasurable m).mono (ℱ.mono (Nat.le_add_right m n))
  refine ⟨fun n => ((hS.stronglyMeasurable (m + n)).sub (hm n)).norm, ?_,
    fun n => ((hS.integrable (m + n)).sub (hS.integrable m)).norm⟩
  intro i j hij
  change (fun ω => ‖S (m + i) ω - S m ω‖) ≤ᵐ[P]
    P[(fun ω => ‖S (m + j) ω - S m ω‖) | ℱ (m + i)]
  have he : P[S (m + j) - S m | ℱ (m + i)] =ᵐ[P] S (m + i) - S m := by
    refine (condExp_sub (hS.integrable _) (hS.integrable _) _).trans ?_
    rw [condExp_of_stronglyMeasurable (ℱ.le _) (hm i) (hS.integrable m)]
    exact (hS.condExp_ae_eq (Nat.add_le_add_left hij m)).sub ae_eq_rfl
  filter_upwards [he, norm_condExp_le (μ := P) (m := ℱ (m + i)) (S (m + j) - S m)]
    with ω hω hω'
  simpa only [hω, Pi.sub_apply] using hω'

/-- An L¹-Cauchy martingale in a Banach space converges in norm almost surely. -/
theorem ae_tendsto_of_martingale_cauchy_L1 (hS : Martingale S ℱ P)
    (hc : CauchySeq (fun n => (hS.integrable n).toL1 (S n))) :
    ∀ᵐ ω ∂P, ∃ z, Tendsto (fun n => S n ω) atTop (𝓝 z) := by
  let T (n : ℕ) := (hS.integrable n).toL1 (S n)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨ns, hns, ha⟩ := (tendstoInMeasure_of_tendsto_Lp hz).exists_seq_tendsto_ae
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto T hz).exists_norm_le
  have hd (m : ℕ) : ∀ᵐ ω ∂P, ∃ r : ℝ,
      Tendsto (fun n => dist (S n ω) (S m ω)) atTop (𝓝 r) := by
    have H := (submartingale_norm_sub hS m).exists_ae_tendsto_of_bdd (R := (C + C).toNNReal)
      (fun n => ?_)
    · filter_upwards [H] with ω hω
      obtain ⟨r, hr⟩ := hω
      refine ⟨r, (tendsto_add_atTop_iff_nat m).1 ?_⟩
      simpa only [dist_eq_norm, Nat.add_comm] using hr
    · have hnorm := ((hS.integrable (m + n)).sub (hS.integrable m)).norm.aestronglyMeasurable
      change eLpNorm (fun ω => ‖(S (m + n) - S m) ω‖) 1 P ≤ _
      rw [eLpNorm_one_eq_lintegral_enorm hnorm]
      simp_rw [enorm_norm, Pi.sub_apply, ← edist_eq_enorm_sub]
      rw [← Integrable.edist_toL1_toL1 (S (m + n)) (S m) (hS.integrable _) (hS.integrable _)]
      rw [edist_dist, dist_eq_norm]
      change ENNReal.ofReal _ ≤ ENNReal.ofReal _
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans
        (add_le_add (hC _ ⟨m + n, rfl⟩) (hC _ ⟨m, rfl⟩)))
  have hae : ∀ᵐ ω ∂P, ∀ n, T n ω = S n ω :=
    ae_all_iff.2 fun n => (hS.integrable n).coeFn_toL1
  filter_upwards [ae_all_iff.2 hd, ha, hae] with ω hω hsub he
  have hsub' : Tendsto (fun j => S (ns j) ω) atTop (𝓝 (z ω)) := by
    change Tendsto (fun j => T (ns j) ω) atTop (𝓝 (z ω)) at hsub
    simpa only [he] using hsub
  have hdist (m : ℕ) : Tendsto (fun n => dist (S n ω) (S m ω)) atTop
      (𝓝 (dist (z ω) (S m ω))) := by
    obtain ⟨r, hr⟩ := hω m
    rwa [tendsto_nhds_unique (hr.comp hns.tendsto_atTop) (hsub'.dist tendsto_const_nhds)] at hr
  refine ⟨z ω, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.1 hsub' (ε / 3) (by positivity)
  specialize hj j le_rfl
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hdist (ns j)) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => (dist_triangle _ (S (ns j) ω) _).trans_lt ?_⟩
  have hn' := hN n hn
  rw [Real.dist_eq, abs_lt] at hn'
  rw [dist_comm (z ω)] at hn'
  have hupper := hn'.2
  linarith only [hupper, hj]

end KPZ.Foundations.Noise
