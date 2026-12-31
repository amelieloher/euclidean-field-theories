module

public import Phi44.Proofs.S1314.TorusExist.OdeLocal
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Order.Interval.Set.Basic

/-!
# Global solutions of `ψ' = F(ψ + w)` (background for `torusLangevinExists`)

Local solutions on `[0,N]` (`exists_solution_Icc`) agree where they overlap (uniqueness for the locally Lipschitz field), so they
glue to a solution on `[0,∞)`.
-/

@[expose] public section

namespace Phi44.Proofs.TorusExist

open Metric Set
open scoped NNReal

variable {L : ℕ} [NeZero L]

private lemma rightDeriv {f : ℝ → TorusField L} {f' : TorusField L} {T t : ℝ}
    (h : HasDerivWithinAt f f' (Icc 0 T) t) (ht : t ∈ Ico (0 : ℝ) T) :
    HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))

/-- Uniqueness of solutions on `[0,T]`. -/
theorem solution_unique (m g : ℝ) (w : ℝ → TorusField L) (hw : Continuous w) {T : ℝ} (α β : ℝ → TorusField L)
    (hα : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt α (drift L m g (α t + w t)) (Icc 0 T) t)
    (hβ : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt β (drift L m g (β t + w t)) (Icc 0 T) t)
    (h0 : α 0 = β 0) : EqOn α β (Icc 0 T) := by
  have hαc : ContinuousOn α (Icc 0 T) := fun t ht => (hα t ht).continuousWithinAt
  have hβc : ContinuousOn β (Icc 0 T) := fun t ht => (hβ t ht).continuousWithinAt
  obtain ⟨ρ₁, hρ₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hαc
  obtain ⟨ρ₂, hρ₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hβc
  obtain ⟨W, hW⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hw.continuousOn
  set ρ := max ρ₁ ρ₂
  obtain ⟨K, hK⟩ := drift_lipschitz_ball (L := L) m g (ρ + W)
  refine ODE_solution_unique_of_mem_Icc_right (v := fun t y => drift L m g (y + w t))
    (s := fun _ => closedBall 0 ρ) (K := K) (a := 0) (b := T) (fun t ht => ?_) hαc
    (fun t ht => rightDeriv (hα t ⟨ht.1, ht.2.le⟩) ht) (fun t ht => ?_) hβc
    (fun t ht => rightDeriv (hβ t ⟨ht.1, ht.2.le⟩) ht) (fun t ht => ?_) h0
  · have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.le⟩
    have h1 : LipschitzOnWith 1 (fun y : TorusField L => y + w t) (closedBall 0 ρ) :=
      LipschitzOnWith.of_dist_le_mul fun y _ y' _ => by simp [dist_add_right]
    have h2 := hK.comp h1 (fun y hy => by
      rw [mem_closedBall_zero_iff] at hy ⊢
      exact (norm_add_le _ _).trans (add_le_add hy (hW t ht')))
    have h3 : LipschitzOnWith K (drift L m g ∘ fun y : TorusField L => y + w t) (closedBall 0 ρ) := by
      simpa using h2
    exact h3
  · rw [mem_closedBall_zero_iff]; exact (hρ₁ t ⟨ht.1, ht.2.le⟩).trans (le_max_left _ _)
  · rw [mem_closedBall_zero_iff]; exact (hρ₂ t ⟨ht.1, ht.2.le⟩).trans (le_max_right _ _)

/-- Global solution on `[0,∞)` (right derivative at every `t ≥ 0`). -/
theorem exists_global_solution (m g : ℝ) (hg : 0 < g) (w : ℝ → TorusField L) (hw : Continuous w)
    (y₀ : TorusField L) :
    ∃ ψ : ℝ → TorusField L, ψ 0 = y₀ ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt ψ (drift L m g (ψ t + w t)) (Ici 0) t := by
  choose α hα0 hα using fun N : ℕ => exists_solution_Icc (L := L) m g hg w hw y₀ (Nat.cast_nonneg N)
  -- consistency
  have hcons : ∀ N N' : ℕ, N ≤ N' → EqOn (α N) (α N') (Icc 0 N) := by
    intro N N' hN
    refine solution_unique m g w hw (T := (N : ℝ)) (α N) (α N') (hα N) (fun t ht => ?_) (by rw [hα0, hα0])
    exact (hα N' t ⟨ht.1, ht.2.trans (Nat.cast_le.2 hN)⟩).mono (Icc_subset_Icc le_rfl (Nat.cast_le.2 hN))
  refine ⟨fun t => α (⌊t⌋₊ + 1) t, by simpa using hα0 1, fun t₀ ht₀ => ?_⟩
  set N := ⌊t₀⌋₊ + 2 with hN
  have hlt : t₀ < N := by
    have := Nat.lt_floor_add_one t₀
    rw [hN]; push_cast; linarith
  have heq : ∀ t ∈ Ico (0 : ℝ) N, α (⌊t⌋₊ + 1) t = α N t := by
    intro t ht
    have h1 : ⌊t⌋₊ + 1 ≤ N := by
      have : ⌊t⌋₊ < N := (Nat.floor_lt ht.1).2 ht.2
      omega
    exact hcons _ _ h1 ⟨ht.1, (Nat.lt_floor_add_one t).le.trans (by push_cast; exact le_rfl)⟩
  have hd := hα N t₀ ⟨ht₀, hlt.le⟩
  have hd' : HasDerivWithinAt (α N) (drift L m g (α N t₀ + w t₀)) (Ici 0) t₀ :=
    hd.mono_of_mem_nhdsWithin (by
      have : Icc (0 : ℝ) N ∈ nhdsWithin t₀ (Ici 0) := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        refine ⟨Iio N, Iio_mem_nhds hlt, ?_⟩
        intro t ht; exact ⟨ht.2, ht.1.le⟩
      exact this)
  have hev : (fun t => α (⌊t⌋₊ + 1) t) =ᶠ[nhdsWithin t₀ (Ici 0)] α N := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with t ht1 ht2
    exact heq t ⟨ht1, ht2⟩
  have := hd'.congr_of_eventuallyEq hev (heq t₀ ⟨ht₀, hlt⟩)
  simpa [heq t₀ ⟨ht₀, hlt⟩] using this

end Phi44.Proofs.TorusExist
