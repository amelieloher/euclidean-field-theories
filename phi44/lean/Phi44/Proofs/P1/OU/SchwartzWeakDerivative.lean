module

public import Phi44.Defs.P1b.Dynamics
import Phi44.Proofs.P1.OU.SchwartzCompleteness
import Phi44.Proofs.P1.OU.NormedRiemannSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar derivatives of Schwartz test orbits

Continuous Schwartz-valued time derivatives have Riemann sums that
converge in each weighted jet. Completeness and pointwise evaluation
identify their limit with the increment of the test orbit.
-/

open Filter MeasureTheory Set Topology
open scoped SchwartzMap Uniformity

namespace Phi44.Proofs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private noncomputable def ou_schwartz_riemann (a b : ℝ) (w : ℝ → 𝓢(E, F)) (n : ℕ) :
    𝓢(E, F) :=
  ((b - a) / (n + 1)) • ∑ i ∈ Finset.range (n + 1), w (a + i * ((b - a) / (n + 1)))

private theorem ou_schwartz_riemann_cauchy {a b : ℝ} (hab : a ≤ b) (w : ℝ → 𝓢(E, F))
    (hw : ContinuousOn w (Icc a b)) : CauchySeq (ou_schwartz_riemann a b w) := by
  let u := ou_schwartz_riemann a b w
  rw [cauchySeq_iff_tendsto, uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
  change Tendsto (fun p : ℕ × ℕ => u p.2 - u p.1) atTop (𝓝 0)
  refine ((schwartz_withSeminorms ℝ E F).tendsto_nhds _ 0).mpr ?_
  rintro ⟨k, n⟩ ε hε
  let J : 𝓢(E, F) →L[ℝ] BoundedContinuousFunction E (E [×n]→L[ℝ] F) :=
    ou_weighted_jet_clm k n
  let _ : NormedAddCommGroup (BoundedContinuousFunction E (E [×n]→L[ℝ] F)) :=
    BoundedContinuousFunction.instNormedAddCommGroup
  have hc : ContinuousOn (fun s => J (w s)) (Icc a b) := J.continuous.comp_continuousOn hw
  have h := ou_tendsto_normed_riemann_sum hab hc
  have he : Tendsto (fun i => J (u i)) atTop (𝓝 (∫ s in a..b, J (w s))) := by
    simpa only [u, ou_schwartz_riemann, map_smul, map_sum] using h
  have hf : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have hs : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hd := ((he.comp hs).sub (he.comp hf)).norm
  rw [sub_self, norm_zero] at hd
  filter_upwards [hd (gt_mem_nhds hε)] with p hp
  change ‖J (u p.2) - J (u p.1)‖ < ε at hp
  rw [← map_sub, show ∀ y, ‖J y‖ = SchwartzMap.seminorm ℝ k n y from
    fun y => (ou_weighted_jet_sem_eq k n y).symm] at hp
  change SchwartzMap.seminorm ℝ k n (u p.2 - u p.1 - 0) < ε
  simpa only [sub_zero] using hp

omit [CompleteSpace F] in
private theorem ou_schwartz_riemann_map {a b : ℝ} (hab : a ≤ b) (w : ℝ → 𝓢(E, F))
    (hw : ContinuousOn w (Icc a b)) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : 𝓢(E, F) →L[ℝ] G) :
    Tendsto (fun n => L (ou_schwartz_riemann a b w n)) atTop (𝓝 (∫ s in a..b, L (w s))) := by
  have hc : ContinuousOn (fun s => L (w s)) (Icc a b) := L.continuous.comp_continuousOn hw
  simpa only [ou_schwartz_riemann, map_smul, map_sum] using ou_tendsto_normed_riemann_sum hab hc

private noncomputable def ou_schwartz_eval (x : E) : 𝓢(E, F) →L[ℝ] F :=
  SchwartzMap.mkCLMtoNormedSpace (σ := RingHom.id ℝ) (fun f => f x) (fun _ _ => rfl)
    (fun _ _ => rfl) ⟨{(0, 0)}, 1, zero_le_one, fun f => by
      rw [Finset.sup_singleton, one_mul]
      exact SchwartzMap.norm_le_seminorm ℝ f x⟩

/-- A continuous Schwartz-valued derivative identified at spatial
points is also the derivative after every continuous linear functional. -/
public theorem ou_schwartz_test_derivative (v w : ℝ → 𝓢(E, F))
    (hw : Continuous w)
    (hd : ∀ t x, HasDerivAt (fun s => v s x) (w t x) t)
    (L : 𝓢(E, F) →L[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (fun s => L (v s)) (L (w t)) t := by
  have hinc {a b : ℝ} (hab : a ≤ b) : L (v b) - L (v a) = ∫ s in a..b, L (w s) := by
    let _ := ou_schwartz_complete (E := E) (F := F)
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (ou_schwartz_riemann_cauchy hab w hw.continuousOn)
    have hZ : z = v b - v a := by
      ext x
      have h := ou_schwartz_riemann_map hab w hw.continuousOn (ou_schwartz_eval x)
      have hh := (ou_schwartz_eval x).continuous.continuousAt.tendsto.comp hz
      have hf : Continuous (fun s => w s x) := ((ou_schwartz_eval x).continuous.comp hw)
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s x) (hf.intervalIntegrable a b)
      exact (tendsto_nhds_unique hh h).trans he
    have hh := tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp hz)
      (ou_schwartz_riemann_map hab w hw.continuousOn L)
    rw [hZ, map_sub] at hh
    exact hh
  have he (s : ℝ) : L (v s) = L (v t) + ∫ z in t..s, L (w z) := by
    rcases le_total t s with h | h
    · linarith only [hinc h]
    · rw [intervalIntegral.integral_symm]
      linarith only [hinc h]
  have hc : Continuous (fun u => L (w u)) := L.continuous.comp hw
  have hi := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable t t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact (hi.const_add _).congr_of_eventuallyEq (Eventually.of_forall he)

end Phi44.Proofs
