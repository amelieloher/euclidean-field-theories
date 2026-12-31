module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp

/-! Local implicit graphs and their derivatives for paper lines 2373–2381. -/

namespace Phi44.Proofs

open Filter
open scoped Topology

private theorem tangent_scalar_invertible (L : ℝ →L[ℝ] ℝ) {d : ℝ}
    (hL : L 1 = d) (hd : d ≠ 0) : L.IsInvertible := by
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

/-- The implicit graph has the prescribed base point and is the unique local
graph of the level set. Its derivative multiplied by the fitted slope is the
negative of the derivative in the first variable. -/
public theorem tangent_implicit_graph {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : X × ℝ → ℝ} {a : X} {b d : ℝ}
    (hF : ContDiffAt ℝ 1 F (a, b)) (hd : d ≠ 0)
    (hvertical : HasDerivAt (fun v => F (a, v)) d b) :
    ∃ ψ : X → ℝ, ψ a = b ∧ ContDiffAt ℝ 1 ψ a ∧
      (∀ᶠ p in 𝓝 (a, b), F p = F (a, b) ↔ ψ p.1 = p.2) ∧
      (∀ᶠ x in 𝓝 a, F (x, ψ x) = F (a, b)) ∧
      ∀ (γ : ℝ → X) (s D : ℝ) (E : X), γ s = a → HasDerivAt γ E s →
        HasDerivAt (fun u => F (γ u, b)) D s →
        HasDerivAt (fun u => ψ (γ u)) (-D / d) s := by
  let L := fderiv ℝ F (a, b)
  have hL : (L ∘L ContinuousLinearMap.inr ℝ X ℝ) 1 = d := by
    have hg : HasDerivAt (fun v : ℝ => (a, v)) (0, 1) b :=
      (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
    exact ((hF.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt b hg).unique hvertical
  have hinv := tangent_scalar_invertible _ hL hd
  let ψ := hF.implicitFunction one_ne_zero hinv
  have ha : ψ a = b := hF.implicitFunction_apply_self one_ne_zero hinv
  have hψ := hF.contDiffAt_implicitFunction one_ne_zero hinv
  have hroot := hF.eventually_apply_implicitFunction one_ne_zero hinv
  refine ⟨ψ, ha, hψ, hF.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv, hroot,
    fun γ s D E hγ hγd hD => ?_⟩
  have hψγ : DifferentiableAt ℝ ψ (γ s) := by
    rw [hγ]
    exact hψ.differentiableAt one_ne_zero
  have hψd := (hψγ.comp s hγd.differentiableAt).hasDerivAt
  have hbase : HasFDerivAt F L (γ s, ψ (γ s)) := by
    rw [hγ, ha]
    exact (hF.differentiableAt one_ne_zero).hasFDerivAt
  have hconst : (fun u => F (γ u, ψ (γ u))) =ᶠ[𝓝 s] fun _ => F (a, b) :=
    hγd.continuousAt.tendsto.eventually (by rwa [hγ] : ∀ᶠ x in 𝓝 (γ s), F (x, ψ x) = F (a, b))
  have hz : L (E, deriv (fun u => ψ (γ u)) s) = 0 :=
    (hbase.comp_hasDerivAt s (hγd.prodMk hψd)).unique
      ((hasDerivAt_const s (F (a, b))).congr_of_eventuallyEq hconst)
  have hD' : L (E, 0) = D := by
    have hh : HasFDerivAt F L (γ s, b) := by
      rw [hγ]
      exact (hF.differentiableAt one_ne_zero).hasFDerivAt
    exact (hh.comp_hasDerivAt s (hγd.prodMk (hasDerivAt_const s b))).unique hD
  have hs : (E, deriv (fun u => ψ (γ u)) s) =
      (E, 0) + deriv (fun u => ψ (γ u)) s • ((0, 1) : X × ℝ) := by simp
  rw [hs, map_add, map_smul, hD'] at hz
  change L (0, 1) = d at hL
  rw [hL, smul_eq_mul] at hz
  exact hψd.congr_deriv ((eq_div_iff hd).2 (eq_neg_of_add_eq_zero_right hz))

end Phi44.Proofs
