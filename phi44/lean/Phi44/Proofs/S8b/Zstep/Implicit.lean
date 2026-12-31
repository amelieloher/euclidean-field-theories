module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # The real implicit equation used in the fitted coordinates (paper line 2213) -/

open Filter
open scoped Topology

namespace Phi44.Proofs

/-- A family of interior zeros of the fitted equation inherits the local implicit
function. Monotonicity identifies the implicit function with the given zeros. -/
public theorem zstep_contDiffOn_fittedRoot
    {S : Set ℝ} (hS : IsOpen S) {a b : ℝ} {F : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    (hν : ∀ l ∈ S, ν l ∈ Set.Ioo a b)
    (hroot : ∀ l ∈ S, F (l, ν l) = 0)
    (hmono : ∀ l ∈ S, StrictMonoOn (fun v => F (l, v)) (Set.Icc a b))
    (hF : ∀ l ∈ S, ContDiffAt ℝ 1 F (l, ν l))
    (hsecond : ∀ l ∈ S, ∃ d ≠ 0, HasDerivAt (fun v => F (l, v)) d (ν l)) :
    ContDiffOn ℝ 1 ν S := by
  intro l hl
  obtain ⟨d, hd, hder⟩ := hsecond l hl
  have hc := hF l hl
  let L : ℝ →L[ℝ] ℝ := fderiv ℝ F (l, ν l) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hL : L 1 = d := by
    have hg : HasDerivAt (fun v : ℝ => (l, v)) (0, 1) (ν l) :=
      (hasDerivAt_const (ν l) l).prodMk (hasDerivAt_id (ν l))
    exact ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt (ν l) hg).unique hder
  have hinv : L.IsInvertible := by
    let R : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight d⁻¹
    have hmul (x : ℝ) : L x = x * d := by
      rw [← hL, ← smul_eq_mul, ← map_smul]
      simp
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := R)
    · ext1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        R, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hmul]
      rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
    · ext1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        R, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hmul]
      rw [mul_assoc, mul_inv_cancel₀ hd, mul_one]
  let ψ := hc.implicitFunction one_ne_zero hinv
  have hψ : ContDiffAt ℝ 1 ψ l := hc.contDiffAt_implicitFunction one_ne_zero hinv
  have hvalue : ψ l = ν l := hc.implicitFunction_apply_self one_ne_zero hinv
  have hmem : ∀ᶠ u in 𝓝 l, ψ u ∈ Set.Ioo a b :=
    hψ.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rw [hvalue]; exact hν l hl))
  have heq : ν =ᶠ[𝓝 l] ψ := by
    filter_upwards [hS.mem_nhds hl, hmem, hc.eventually_apply_implicitFunction one_ne_zero hinv]
      with u hu hψu hzero
    exact StrictMonoOn.injOn (hmono u hu) (Set.Ioo_subset_Icc_self (hν u hu))
      (Set.Ioo_subset_Icc_self hψu) ((hroot u hu).trans ((hroot l hl) ▸ hzero).symm)
  exact (hψ.congr_of_eventuallyEq heq).contDiffWithinAt

/-- The derivative of a two-parameter function along a differentiable graph. -/
public theorem zstep_hasDerivAt_graph {F : ℝ × ℝ → ℝ} {ν : ℝ → ℝ}
    {l dν d₁ d₂ : ℝ} (hF : DifferentiableAt ℝ F (l, ν l))
    (hν : HasDerivAt ν dν l)
    (h₁ : HasDerivAt (fun u => F (u, ν l)) d₁ l)
    (h₂ : HasDerivAt (fun v => F (l, v)) d₂ (ν l)) :
    HasDerivAt (fun u => F (u, ν u)) (d₁ + d₂ * dν) l := by
  let L := fderiv ℝ F (l, ν l)
  have hL₁ : L (1, 0) = d₁ :=
    (hF.hasFDerivAt.comp_hasDerivAt l
      ((hasDerivAt_id l).prodMk (hasDerivAt_const l (ν l)))).unique h₁
  have hL₂ : L (0, 1) = d₂ :=
    (hF.hasFDerivAt.comp_hasDerivAt (ν l)
      ((hasDerivAt_const (ν l) l).prodMk (hasDerivAt_id (ν l)))).unique h₂
  have he : (1, dν) = (1, 0) + dν • ((0, 1) : ℝ × ℝ) := by
    simp
  have h := hF.hasFDerivAt.comp_hasDerivAt l ((hasDerivAt_id l).prodMk hν)
  change HasDerivAt (fun u => F (u, ν u)) (L (1, dν)) l at h
  rw [he, map_add, map_smul, hL₁, hL₂, smul_eq_mul, mul_comm dν] at h
  exact h

end Phi44.Proofs
