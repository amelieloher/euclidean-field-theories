module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Taylor along a field segment (P2:L1084–1092)

A second directional derivative bound on an open chart controls the
first-order Taylor remainder along a segment lying inside the chart.
-/

public section

open Set Filter
open scoped Topology

namespace SigmaModel.CompactLocalCentres

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem iteratedDeriv_affineLine (f : E → F) (U : Set E)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (a h : E)
    (t : ℝ) (ht : a + t • h ∈ U) (m : ℕ) (hm : m ≤ 2) :
    iteratedDeriv m (fun t : ℝ => f (a + t • h)) t =
      iteratedFDeriv ℝ m f (a + t • h) (fun _ => h) := by
  let A : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight h
  let G (z : E) := f (a + z)
  let D := (fun z : E => a + z) ⁻¹' U
  have hD : IsOpen D := hU.preimage (continuous_const.add continuous_id)
  have hG : ContDiffOn ℝ 2 G D := hf.comp (by fun_prop) (fun _ hz => hz)
  have hAt : A t ∈ D := ht
  have hc := A.iteratedFDerivWithin_comp_right hG hD.uniqueDiffOn
    (hD.preimage A.continuous).uniqueDiffOn hAt (i := m) (by exact_mod_cast hm)
  rw [iteratedFDerivWithin_of_isOpen m (hD.preimage A.continuous) hAt,
    iteratedFDerivWithin_of_isOpen m hD hAt] at hc
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ m (G ∘ A) t (fun _ => 1) = _
  rw [hc, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  unfold G
  rw [iteratedFDeriv_comp_add_left]
  simp [A]

theorem affineLine_taylor_bound (f : E → F) (U : Set E)
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (a h : E)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + t • h ∈ U)
    (B : ℝ) (hB : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 f (a + t • h) (fun _ => h)‖ ≤ B) :
    ‖f (a + h) - (f a + fderiv ℝ f a h)‖ ≤ B := by
  let G (t : ℝ) := f (a + t • h)
  let D := (fun t : ℝ => a + t • h) ⁻¹' U
  have hD : IsOpen D := hU.preimage (by fun_prop)
  have hG : ContDiffOn ℝ 2 G D := hf.comp (by fun_prop) (fun _ ht => ht)
  have hI : Icc (0 : ℝ) 1 ⊆ D := hseg
  have hwithin (m : ℕ) (hm : m ≤ 2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin m G (Icc (0 : ℝ) 1) t =
      iteratedFDeriv ℝ m f (a + t • h) (fun _ => h) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      ((hG.of_le (by exact_mod_cast hm)).contDiffAt (hD.mem_nhds (hI ht))) ht]
    exact iteratedDeriv_affineLine f U hU hf a h t (hseg t ht) m hm
  have ht := taylor_mean_remainder_bound (n := 1) (C := B) (f := G)
    (a := 0) (b := 1) (x := 1) (by norm_num) (hG.mono hI) (by norm_num)
    (fun t ht => by rw [hwithin 2 (by norm_num) t ht]; exact hB t ht)
  rw [taylorWithinEval_succ, taylor_within_zero_eval,
    hwithin 1 (by norm_num) 0 (by norm_num)] at ht
  simpa [G, iteratedFDeriv_one_apply, Pi.one_def] using ht

end SigmaModel.CompactLocalCentres
