module

public import Phi44.Proofs.S1314.TorusExist.OdeAux
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Local-in-`[0,T]` solutions of `ψ' = F(ψ + w)` (background for `torusLangevinExists`)

On `[0,T]` the equation `ψ' = F(ψ + w(t))`, `ψ(0) = y₀`, with `w` continuous, has a solution: the vector field with the clamped
argument `F(clamp_R(y) + w(t))` is bounded and Lipschitz, so Picard–Lindelöf applies, and the energy estimate shows that for
`R` large the solution never reaches the clamp.
-/

@[expose] public section

namespace Phi44.Proofs.TorusExist

open Metric Set Finset
open scoped NNReal

variable {L : ℕ} [NeZero L]

/-- A solution on `[0,T]` of `ψ' = F(ψ + w)` started at `y₀`. -/
theorem exists_solution_Icc (m g : ℝ) (hg : 0 < g) (w : ℝ → TorusField L) (hw : Continuous w)
    (y₀ : TorusField L) {T : ℝ} (hT : 0 ≤ T) :
    ∃ α : ℝ → TorusField L, α 0 = y₀ ∧
      ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt α (drift L m g (α t + w t)) (Icc 0 T) t := by
  obtain ⟨W₀, hW₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hw.continuousOn
  set W := max W₀ 0 with hWdef
  have hW0 : 0 ≤ W := le_max_right _ _
  have hW : ∀ t ∈ Icc (0 : ℝ) T, ‖w t‖ ≤ W := fun t ht => (hW₀ t ht).trans (le_max_left _ _)
  obtain ⟨C, hC0, hC⟩ := energy_bound (L := L) m g hg
  set Cw := C * (1 + Fintype.card (TorusSite L) * W ^ 4) with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  set E₀ := ∑ x, y₀ x ^ 2 with hE₀
  have hE₀0 : 0 ≤ E₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set R := Real.sqrt (E₀ + (2 * Cw + 1) * T) + 1 with hRdef
  have hR1 : 1 ≤ R := by have := Real.sqrt_nonneg (E₀ + (2 * Cw + 1) * T); linarith
  have hR0 : 0 ≤ R := by linarith
  have hRsq : E₀ + (2 * Cw + 1) * T < R ^ 2 := by
    have h1 := Real.sq_sqrt (show 0 ≤ E₀ + (2 * Cw + 1) * T by positivity)
    nlinarith [Real.sqrt_nonneg (E₀ + (2 * Cw + 1) * T)]
  obtain ⟨K, hK⟩ := drift_lipschitz_ball (L := L) m g (R + W)
  obtain ⟨B, hB⟩ := drift_bound_ball (L := L) m g (R + W)
  set Lc : ℝ≥0 := B.toNNReal with hLc
  set a : ℝ≥0 := Lc * T.toNNReal with ha
  -- the clamped field
  set G : ℝ → TorusField L → TorusField L := fun t y => drift L m g (clamp R y + w t) with hG
  have hmem : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : TorusField L, clamp R y + w t ∈ closedBall (0 : TorusField L) (R + W) := by
    intro t ht y
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le _ _).trans (add_le_add (norm_clamp_le hR0 y) (hW t ht))
  have hPL : IsPicardLindelof G (⟨0, le_rfl, hT⟩ : Icc (0 : ℝ) T) y₀ a 0 Lc K := by
    refine ⟨fun t ht => ?_, fun y _ => ?_, fun t ht y _ => ?_, ?_⟩
    · have h1 : LipschitzOnWith 1 (fun y : TorusField L => clamp R y + w t) (closedBall y₀ a) := by
        refine LipschitzOnWith.of_dist_le_mul fun y _ y' _ => ?_
        have := (clamp_lipschitz (L := L) R).dist_le_mul y y'
        simpa [dist_add_right] using this
      have h2 := hK.comp h1 (fun y _ => hmem t ht y)
      have h3 : LipschitzOnWith K (drift L m g ∘ fun y : TorusField L => clamp R y + w t) (closedBall y₀ a) := by
        simpa using h2
      exact h3
    · exact (drift_contDiff (L := L) m g).continuous.comp_continuousOn
        (continuousOn_const.add hw.continuousOn)
    · have := hB _ (hmem t ht y)
      simp only [hG, hLc]
      exact this.trans (Real.le_coe_toNNReal B)
    · simp only [ha]
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hT]
      simp [hT]
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα0' : α 0 = y₀ := hα0
  -- the energy
  set E : ℝ → ℝ := fun t => ∑ x, α t x ^ 2 with hE
  have hEd : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt E (∑ x, 2 * α t x * G t (α t) x) (Icc 0 T) t := by
    intro t ht
    have h1 := hasDerivWithinAt_pi.1 (hα t ht)
    have h2 : ∀ x ∈ (Finset.univ : Finset (TorusSite L)),
        HasDerivWithinAt (fun s => α s x ^ 2) (2 * α t x * G t (α t) x) (Icc 0 T) t := by
      intro x _
      have := (h1 x).pow 2
      convert this using 1
      simp
    exact HasDerivWithinAt.fun_sum h2
  have hsq : ∀ t ∈ Icc (0 : ℝ) T, E t ≤ E₀ + (2 * Cw + 1) * t → clamp R (α t) = α t := by
    intro t ht hEt
    refine clamp_of_le fun x => ?_
    have h1 : α t x ^ 2 ≤ E t :=
      Finset.single_le_sum (f := fun x => α t x ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    have h2 : (2 * Cw + 1) * t ≤ (2 * Cw + 1) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    have h3 : α t x ^ 2 ≤ R ^ 2 := by linarith
    exact abs_le_of_sq_le_sq h3 hR0
  have hder : ∀ t ∈ Icc (0 : ℝ) T, clamp R (α t) = α t →
      ∑ x, 2 * α t x * G t (α t) x ≤ 2 * Cw := by
    intro t ht hcl
    have hGt : G t (α t) = drift L m g (α t + w t) := by simp only [hG, hcl]
    have h1 := hC (α t) (w t)
    have h2 : ∑ x, w t x ^ 4 ≤ Fintype.card (TorusSite L) * W ^ 4 := by
      calc ∑ x, w t x ^ 4 ≤ ∑ x : TorusSite L, W ^ 4 := by
            refine Finset.sum_le_sum fun x _ => ?_
            have : |w t x| ≤ W := by
              have := norm_le_pi_norm (w t) x
              rw [Real.norm_eq_abs] at this
              exact this.trans (hW t ht)
            have h3 : w t x ^ 4 = |w t x| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
            rw [h3]; exact pow_le_pow_left₀ (abs_nonneg _) this 4
        _ = _ := by simp
    have h3 : ∑ x, 2 * α t x * G t (α t) x = 2 * ∑ x, α t x * drift L m g (α t + w t) x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [hGt]; ring
    rw [h3]
    have : C * (1 + ∑ x, w t x ^ 4) ≤ Cw := by
      rw [hCw]; exact mul_le_mul_of_nonneg_left (by linarith) hC0
    linarith
  have hbound : ∀ t ∈ Icc (0 : ℝ) T, E t ≤ E₀ + (2 * Cw + 1) * t := by
    have hEcont : ContinuousOn E (Icc 0 T) := fun t ht => (hEd t ht).continuousWithinAt
    have hBd : ∀ t : ℝ, HasDerivAt (fun t => E₀ + (2 * Cw + 1) * t) (2 * Cw + 1) t := fun t => by
      simpa using ((hasDerivAt_id t).const_mul (2 * Cw + 1)).const_add E₀
    refine image_le_of_deriv_right_lt_deriv_boundary' (f' := fun t => ∑ x, 2 * α t x * G t (α t) x)
      hEcont (fun t ht => ?_) (by simp [hE, hα0', hE₀]) (Continuous.continuousOn (by fun_prop))
      (fun t _ => (hBd t).hasDerivWithinAt) (fun t ht heq => ?_)
    · exact (hEd t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))
    · have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
      have := hder t ht' (hsq t ht' heq.le)
      linarith

  refine ⟨α, hα0', fun t ht => ?_⟩
  have hcl := hsq t ht (hbound t ht)
  have := hα t ht
  simpa only [hG, hcl] using this

end Phi44.Proofs.TorusExist
