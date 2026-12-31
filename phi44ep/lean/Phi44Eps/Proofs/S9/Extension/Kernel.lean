module

public import Phi44Eps.Defs.Core.Kernels
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact

/-!
# The interpolation kernel for the extension of lattice functions

Background for line 3175 of the paper. Let `Q(t) = (1-t)(1-s(t))`, with the smooth step `s` that is `0` for `t ≤ 0` and `1` for `t ≥ 1`. So `Q(t) = 1-t` for `t ≤ 0` and
`Q(t) = 0` for `t ≥ 1`. The kernels `κ₀(t) = Q(t) - 2Q(t+1) + Q(t+2)`, `κ₁(t) = Q'(t+1) - Q'(t)` and `κ₂ = Q''` are smooth and vanish outside `[-2,1]`; `κ₀(n) = 1_{n=0}` for integers `n`;
and `κ₀'(t) = κ₁(t+1) - κ₁(t)`, `κ₁'(t) = κ₂(t+1) - κ₂(t)`. So a derivative of `∑_x h(x) κ₀(t-x)` is a sum of the same kind with a difference of `h`.
`siteKernel m u = ∏_j κ_{m_j}(u_j)` is the product kernel on `ℝ³`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Phi44Eps.Proofs.LatticeExt

private def ramp (t : ℝ) : ℝ := (1 - t) * (1 - Real.smoothTransition t)

private theorem ramp_contDiff : ContDiff ℝ ∞ ramp :=
  (contDiff_const.sub contDiff_id).mul (contDiff_const.sub Real.smoothTransition.contDiff)

private theorem ramp_of_nonpos {t : ℝ} (h : t ≤ 0) : ramp t = 1 - t := by
  rw [ramp, Real.smoothTransition.zero_of_nonpos h, sub_zero, mul_one]

private theorem ramp_of_one_le {t : ℝ} (h : 1 ≤ t) : ramp t = 0 := by
  rw [ramp, Real.smoothTransition.one_of_one_le h, sub_self, mul_zero]

private theorem ramp'_contDiff : ContDiff ℝ ∞ (deriv ramp) := (contDiff_infty_iff_deriv.1 ramp_contDiff).2

private theorem ramp''_contDiff : ContDiff ℝ ∞ (deriv (deriv ramp)) := (contDiff_infty_iff_deriv.1 ramp'_contDiff).2

private theorem ramp'_of_neg {t : ℝ} (h : t < 0) : deriv ramp t = -1 := by
  have h1 : ramp =ᶠ[𝓝 t] fun s => 1 - s := (eventually_lt_nhds h).mono fun s hs => ramp_of_nonpos hs.le
  rw [h1.deriv_eq]
  simp

private theorem ramp'_of_one_lt {t : ℝ} (h : 1 < t) : deriv ramp t = 0 := by
  have h1 : ramp =ᶠ[𝓝 t] fun _ => 0 := (eventually_gt_nhds h).mono fun s hs => ramp_of_one_le hs.le
  rw [h1.deriv_eq, deriv_const]

private theorem ramp''_of_neg {t : ℝ} (h : t < 0) : deriv (deriv ramp) t = 0 := by
  have h1 : deriv ramp =ᶠ[𝓝 t] fun _ => -1 := (eventually_lt_nhds h).mono fun s hs => ramp'_of_neg hs
  rw [h1.deriv_eq, deriv_const]

private theorem ramp''_of_one_lt {t : ℝ} (h : 1 < t) : deriv (deriv ramp) t = 0 := by
  have h1 : deriv ramp =ᶠ[𝓝 t] fun _ => 0 := (eventually_gt_nhds h).mono fun s hs => ramp'_of_one_lt hs
  rw [h1.deriv_eq, deriv_const]

/-- The kernels `κ₀, κ₁, κ₂` in one dimension; the value for `n ≥ 2` is `κ₂`. -/
private def lineKernel : ℕ → ℝ → ℝ
  | 0, t => ramp t - 2 * ramp (t + 1) + ramp (t + 2)
  | 1, t => deriv ramp (t + 1) - deriv ramp t
  | _ + 2, t => deriv (deriv ramp) t

private theorem lineKernel_contDiff : ∀ n, ContDiff ℝ ∞ (lineKernel n)
  | 0 => (ramp_contDiff.sub (contDiff_const.mul (ramp_contDiff.comp (contDiff_id.add contDiff_const)))).add
      (ramp_contDiff.comp (contDiff_id.add contDiff_const))
  | 1 => (ramp'_contDiff.comp (contDiff_id.add contDiff_const)).sub ramp'_contDiff
  | _ + 2 => ramp''_contDiff

private theorem lineKernel_eq_zero (n : ℕ) {t : ℝ} (h : t < -2 ∨ 1 < t) : lineKernel n t = 0 := by
  match n with
  | 0 =>
    rcases h with h | h
    · rw [lineKernel, ramp_of_nonpos (by linarith), ramp_of_nonpos (by linarith), ramp_of_nonpos (by linarith)]
      ring
    · rw [lineKernel, ramp_of_one_le h.le, ramp_of_one_le (by linarith), ramp_of_one_le (by linarith)]
      ring
  | 1 =>
    rcases h with h | h
    · rw [lineKernel, ramp'_of_neg (by linarith), ramp'_of_neg (by linarith), sub_self]
    · rw [lineKernel, ramp'_of_one_lt h, ramp'_of_one_lt (by linarith), sub_self]
  | n + 2 =>
    rcases h with h | h
    · exact ramp''_of_neg (by linarith)
    · exact ramp''_of_one_lt h

private theorem lineKernel_int (n : ℤ) : lineKernel 0 n = if n = 0 then 1 else 0 := by
  rw [lineKernel]
  rcases lt_trichotomy n 0 with h | rfl | h
  · rw [ite_eq_right h.ne]
    have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    rw [ramp_of_nonpos (by linarith), ramp_of_nonpos (by linarith)]
    rcases (Int.le_sub_one_of_lt h).lt_or_eq with h2 | h2
    · have h3 : (n : ℝ) ≤ -2 := by exact_mod_cast (by omega : n ≤ -2)
      rw [ramp_of_nonpos (by linarith)]
      ring
    · have h3 : (n : ℝ) = -1 := by exact_mod_cast h2
      rw [ramp_of_one_le (by linarith), h3]
      norm_num
  · rw [ite_eq_left rfl, Int.cast_zero, ramp_of_nonpos le_rfl, ramp_of_one_le (by norm_num), ramp_of_one_le (by norm_num)]
    norm_num
  · rw [ite_eq_right h.ne']
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [ramp_of_one_le h1, ramp_of_one_le (by linarith), ramp_of_one_le (by linarith)]
    ring

private theorem lineKernel_hasDerivAt {n : ℕ} (hn : n ≤ 1) (t : ℝ) :
    HasDerivAt (lineKernel n) (lineKernel (n + 1) (t + 1) - lineKernel (n + 1) t) t := by
  have h0 (s : ℝ) : HasDerivAt ramp (deriv ramp s) s := (ramp_contDiff.differentiable (by simp) s).hasDerivAt
  have h1 (s : ℝ) : HasDerivAt (deriv ramp) (deriv (deriv ramp) s) s := (ramp'_contDiff.differentiable (by simp) s).hasDerivAt
  interval_cases n
  · have := ((h0 t).sub (((h0 (t + 1)).comp_add_const t 1).const_mul 2)).add ((h0 (t + 2)).comp_add_const t 2)
    refine this.congr_deriv ?_
    simp only [lineKernel]
    rw [add_assoc t 1 1, one_add_one_eq_two]
    ring
  · exact ((h1 (t + 1)).comp_add_const t 1).sub (h1 t)

private theorem lineKernel_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ n t, |lineKernel n t| ≤ M := by
  have H (n : ℕ) : ∃ M : ℝ, ∀ t, |lineKernel n t| ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 1)).exists_bound_of_continuousOn (lineKernel_contDiff n).continuous.continuousOn
    refine ⟨max M 0, fun t => ?_⟩
    by_cases ht : t ∈ Icc (-2 : ℝ) 1
    · exact (hM t ht).trans (le_max_left _ _)
    · rw [lineKernel_eq_zero n (by by_contra h; push Not at h; exact ht h), abs_zero]
      exact le_max_right _ _
  obtain ⟨M0, h0⟩ := H 0
  obtain ⟨M1, h1⟩ := H 1
  obtain ⟨M2, h2⟩ := H 2
  refine ⟨max 1 (max M0 (max M1 M2)), le_max_left _ _, fun n t => ?_⟩
  match n with
  | 0 => exact (h0 t).trans (by simp)
  | 1 => exact (h1 t).trans (by simp)
  | n + 2 => exact (h2 t).trans (by simp)

/-- The product kernel `∏_j κ_{m_j}(u_j)` on `ℝ³`. -/
public def siteKernel (m : Fin 3 → ℕ) (u : Space) : ℝ := ∏ j, lineKernel (m j) (u j)

public theorem siteKernel_contDiff (m : Fin 3 → ℕ) : ContDiff ℝ ∞ (siteKernel m) :=
  contDiff_prod fun j _ => (lineKernel_contDiff (m j)).comp (contDiff_piLp_apply 2)

public theorem siteKernel_eq_zero (m : Fin 3 → ℕ) {u : Space} (j : Fin 3) (h : u j < -2 ∨ 1 < u j) : siteKernel m u = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ j) (lineKernel_eq_zero _ h)

public theorem siteKernel_site (x : Site) : siteKernel 0 (siteToSpace x) = if x = 0 then 1 else 0 := by
  have h : siteKernel 0 (siteToSpace x) = ∏ j, if x j = 0 then (1 : ℝ) else 0 :=
    Finset.prod_congr rfl fun j _ => lineKernel_int (x j)
  rw [h]
  split_ifs with hx
  · simp [hx]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

public theorem siteKernel_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ m u, |siteKernel m u| ≤ M := by
  obtain ⟨M, h1, hM⟩ := lineKernel_bound
  refine ⟨M ^ 3, one_le_pow₀ h1, fun m u => ?_⟩
  rw [siteKernel, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hM (m j) (u j)).trans_eq ?_
  simp

/-- A partial derivative of the product kernel is a difference of a product kernel. -/
public theorem siteKernel_fderiv {m : Fin 3 → ℕ} {i : Fin 3} (hm : m i ≤ 1) (u : Space) :
    fderiv ℝ (siteKernel m) u (EuclideanSpace.single i 1) =
      siteKernel (m + Pi.single i 1) (u + EuclideanSpace.single i 1) - siteKernel (m + Pi.single i 1) u := by
  let c := ∏ j ∈ Finset.univ.erase i, lineKernel (m j) (u j)
  have hline (t : ℝ) : siteKernel m (u + t • EuclideanSpace.single i 1) = lineKernel (m i) (u i + t) * c := by
    rw [siteKernel, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.1 hj).1]
  have hnext (t : ℝ) : siteKernel (m + Pi.single i 1) (u + t • EuclideanSpace.single i 1) = lineKernel (m i + 1) (u i + t) * c := by
    rw [siteKernel, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.1 hj).1]
  have hd : HasDerivAt (fun t : ℝ => siteKernel m (u + t • EuclideanSpace.single i 1))
      ((lineKernel (m i + 1) (u i + 1) - lineKernel (m i + 1) (u i)) * c) 0 := by
    simp only [hline]
    have := (lineKernel_hasDerivAt hm (u i + 0)).comp_const_add (u i) 0
    rw [add_zero] at this
    exact this.mul_const c
  have hf : HasDerivAt (fun t : ℝ => siteKernel m (u + t • EuclideanSpace.single i 1))
      (fderiv ℝ (siteKernel m) u (EuclideanSpace.single i 1)) 0 :=
    ((siteKernel_contDiff m).differentiable (by simp) u).hasFDerivAt.hasLineDerivAt _
  have h1 := hnext 1
  have h0 := hnext 0
  rw [one_smul] at h1
  rw [zero_smul, add_zero, add_zero] at h0
  rw [hf.unique hd, h1, h0, sub_mul]

end Phi44Eps.Proofs.LatticeExt
