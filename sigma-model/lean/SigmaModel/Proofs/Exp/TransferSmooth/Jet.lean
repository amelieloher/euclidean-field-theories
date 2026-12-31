module

public import SigmaModel.Proofs.Obs.Jets.InverseJet
public import SigmaModel.Proofs.Obs.Jets.JetCalculus
public import SigmaModel.Proofs.Bg.Gauss.Charts.LocalBounds

/-! Mixed tests for the parameter derivatives of `DensityTransferSmooth` (L1487, L1514). -/

public section

namespace SigmaModel.TransferSmooth

open ObsJets

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Multilinear norms follow from tests in all unit directions. -/
theorem norm_iteratedFDeriv_of_mixed {j : ℕ} {F : E → W} {C : ℝ}
    (hF : ContDiffAt ℝ j F 0) (hC : 0 ≤ C)
    (h : ∀ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) →
      ‖iteratedFDeriv ℝ j (fun z : Fin j → ℝ => F (∑ i, z i • v i)) 0
        (fun i => Pi.single i 1)‖ ≤ C) :
    ‖iteratedFDeriv ℝ j F 0‖ ≤ C := by
  apply multilinear_norm_le hC
  intro v hv
  let L : (Fin j → ℝ) →L[ℝ] E :=
    ∑ i, (ContinuousLinearMap.proj i).smulRight (v i)
  have hL (z : Fin j → ℝ) : L z = ∑ i, z i • v i := by simp [L]
  have hsingle (i : Fin j) : L (Pi.single i 1) = v i := by simp [hL]
  have he := iterated_linear_precomp L (x := 0) (j := j) (f := F)
    (by simpa only [map_zero] using hF)
  have heval := DFunLike.congr_fun he (fun i => Pi.single i (1 : ℝ))
  simp only [map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply, hsingle] at heval
  have heq : F ∘ L = fun z => F (∑ i, z i • v i) :=
    funext fun z => congrArg F (hL z)
  rw [← heval, heq]
  exact h v hv

section Local

open Filter
open scoped Topology

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A finite collection of continuous jets is bounded on a common neighborhood. -/
theorem eventually_bound_jet {f : U → E} {a : U} {r : ℕ} (hf : ContDiffAt ℝ r f a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ x in 𝓝 a, ContDiffAt ℝ r f x ∧
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤ K := by
  obtain ⟨s, hsa, hs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨u, hu, huo, ha⟩ := mem_nhds_iff.mp hsa
  have hc := hs.mono hu
  let J := fun x => ∑ j ∈ Finset.range (r + 1), ‖iteratedFDerivWithin ℝ j f u x‖
  have hJ : ContinuousOn J u :=
    continuousOn_finsetSum _ fun j hj =>
      (hc.continuousOn_iteratedFDerivWithin
        (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hj)) huo.uniqueDiffOn).norm
  let K := max 1 (J a + 1)
  have hKa : J a < K := (by linarith : J a < J a + 1).trans_le (le_max_right _ _)
  refine ⟨K, le_max_left _ _, ?_⟩
  filter_upwards [huo.mem_nhds ha,
    (hJ.continuousAt (huo.mem_nhds ha)).eventually_lt continuousAt_const hKa] with x hx hK
  refine ⟨hc.contDiffAt (huo.mem_nhds hx), fun j hj => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen j huo hx]
  exact (Finset.single_le_sum (fun k _ => norm_nonneg (iteratedFDerivWithin ℝ k f u x))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans hK.le

/-- Bounds for jets of smooth changes of parameter with the starting point held fixed. -/
theorem eventually_bound_partial_jet {f : U × U → E} {r : ℕ}
    (hf : ContDiffAt ℝ r f (0, 0)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ x in 𝓝 (0 : U),
      ContDiffAt ℝ r (fun y => f (x, y)) x ∧
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (fun y => f (x, y)) x‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := eventually_bound_jet hf
  let L : U →L[ℝ] U × U :=
    (0 : U →L[ℝ] U).prod (ContinuousLinearMap.id ℝ U)
  have hL (y : U) : L y = (0, y) := rfl
  have hLnorm : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by
    rw [hL, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), one_mul]
  have hd : Tendsto (fun x : U => (x, x)) (𝓝 0) (𝓝 (0, 0)) := tendsto_id.prodMk_nhds tendsto_id
  refine ⟨K, hK, (hd.eventually h).mono ?_⟩
  intro x hx
  refine ⟨hx.1.comp x (contDiffAt_const.prodMk contDiffAt_id), fun j hj => ?_⟩
  let g := fun p : U × U => f ((x, x) + p)
  have heq : (fun y => f (x, y)) = fun y => (g ∘ L) (y + -x) := by
    funext y
    simp [g, hL]
  rw [heq, iteratedFDeriv_comp_add_right, add_neg_cancel]
  have hg : ContDiffAt ℝ j g (L 0) := by
    rw [map_zero]
    apply (show ContDiffAt ℝ j f ((x, x) + (0 : U × U)) from by
      simpa only [add_zero] using hx.1.of_le (by exact_mod_cast hj)).comp
    exact contDiffAt_const.add contDiffAt_id
  refine (Bg.ChartEstimates.normLinearCompAt L hg).trans ?_
  rw [map_zero, iteratedFDeriv_comp_add_left, add_zero]
  exact (mul_le_mul (hx.2 j hj) (pow_le_one₀ (norm_nonneg _) hLnorm)
    (by positivity) (zero_le_one.trans hK)).trans_eq (mul_one K)

end Local


section Full

variable [FiniteDimensional ℝ E]

/-- All linear parameter tests include a full finite-dimensional linear coordinate chart. -/
theorem smooth_of_linear_tests (r : ℕ) (F : E → W)
    (h : ∀ j (v : Fin j → E),
      ContDiffAt ℝ r (fun z : Fin j → ℝ => F (∑ i, z i • v i)) 0) :
    ContDiffAt ℝ r F 0 := by
  let b := Module.finBasis ℝ E
  let L := b.equivFun.toContinuousLinearEquiv
  have he (z : Fin (Module.finrank ℝ E) → ℝ) : L.symm z = ∑ i, z i • b i := by
    have heq := b.sum_repr (L.symm z)
    have heq' (i : Fin (Module.finrank ℝ E)) : b.repr (L.symm z) i = z i := by
      exact congrFun (L.apply_symm_apply z) i
    simpa only [heq'] using heq.symm
  have hs : ContDiffAt ℝ r (F ∘ L.symm) 0 := by
    simpa only [Function.comp_def, he] using h _ b
  have hcomp : ContDiffAt ℝ r (F ∘ L.symm) (L 0) := by simpa only [map_zero] using hs
  have hh := hcomp.comp 0 L.contDiff.contDiffAt
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hh

end Full

section Recenter

open Filter
open scoped Topology

variable {U Ω : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Recenter a parameter family using uniformly bounded rotation tests at each nearby
base point. -/
theorem recentered_jet (r : ℕ) (F : U → Ω → W) (P : U → Ω → E → W)
    (L : U × U → E) (hL : ContDiffAt ℝ r L (0, 0)) (hL0 : ∀ x, L (x, x) = 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hP : ∀ᶠ x in 𝓝 (0 : U), ∀ z, ContDiffAt ℝ r (P x z) 0 ∧
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (P x z) 0‖ ≤ C)
    (he : ∀ᶠ p in 𝓝 ((0 : U), (0 : U)), ∀ z, F p.2 z = P p.1 z (L p)) :
    ∃ K ≥ 1, ∀ᶠ x in 𝓝 (0 : U), ∀ z, ContDiffAt ℝ r (F · z) x ∧
      ∀ j ≤ r, ‖iteratedFDeriv ℝ j (F · z) x‖ ≤ K := by
  obtain ⟨D, hD, hd⟩ := eventually_bound_partial_jet hL
  obtain ⟨ε, hε, he'⟩ := Metric.eventually_nhds_iff.mp he
  let K := max 1 ((r.factorial : ℝ) * C * D ^ r)
  refine ⟨K, le_max_left _ _, ?_⟩
  filter_upwards [hd, hP, Metric.ball_mem_nhds (0 : U) hε] with x hx hxP hxε
  intro z
  have hlocal : (fun y => F y z) =ᶠ[𝓝 x] fun y => P x z (L (x, y)) := by
    have hy : Metric.ball (0 : U) ε ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds hxε
    filter_upwards [hy] with y hy
    have hp : dist (x, y) ((0 : U), (0 : U)) < ε := by
      rw [Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hxε) (Metric.mem_ball.mp hy)
    exact he' hp z
  have hs : ContDiffAt ℝ r (P x z) (L (x, x)) := by rw [hL0]; exact (hxP z).1
  refine ⟨(hs.comp x hx.1).congr_of_eventuallyEq hlocal, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  rw [(hlocal.iteratedFDeriv ℝ j).eq_of_nhds]
  have h := Bg.ChartEstimates.normCompAt (hx.1.of_le hj') (hs.of_le hj')
    (C := C) (D := D)
    (fun i hi => by rw [hL0]; exact (hxP z).2 i (hi.trans hj))
    (fun i hi hij => (hx.2 i (hij.trans hj)).trans (le_self_pow₀ hD (by omega)))
  refine h.trans ((?_ : (j.factorial : ℝ) * C * D ^ j ≤
    (r.factorial : ℝ) * C * D ^ r).trans (le_max_right _ _))
  gcongr

end Recenter

end SigmaModel.TransferSmooth
