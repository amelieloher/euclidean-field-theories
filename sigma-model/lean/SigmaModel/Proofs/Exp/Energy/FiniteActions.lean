module

public import SigmaModel.Proofs.Exp.Energy.KernelAction

/-! Finite regional sums as full kernel actions (EnergyLowerAt, L1262–L1266). -/

public section

namespace SigmaModel.EnergyLowerAt

variable {I J F : Type} [Fintype F] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

open Classical in
/-- Extend a finite field by zero through an injective map. -/
@[expose] noncomputable def extendFinite (inj : F → J) (v : F → V) (j : J) : V :=
  ∑ f, if inj f = j then v f else 0

omit [NormedSpace ℝ V] in
theorem extendFinite_at (inj : F → J) (hi : Function.Injective inj) (v : F → V) (i : F) :
    extendFinite inj v (inj i) = v i := by
  classical
  unfold extendFinite
  rw [Finset.sum_eq_single i]
  · simp
  · intro f _ hf
    exact ite_eq_right (fun h => hf (hi h))
  · simp

omit [NormedSpace ℝ V] in
theorem extendFinite_zero (inj : F → J) (v : F → V) (j : J)
    (h : j ∉ Set.range inj) : extendFinite inj v j = 0 := by
  unfold extendFinite
  apply Finset.sum_eq_zero
  intro f _
  exact ite_eq_right (fun hf => h ⟨f, hf⟩)

omit [NormedSpace ℝ V] in
theorem extendFinite_bound (inj : F → J) (hi : Function.Injective inj) (v : F → V)
    {b : ℝ} (hb : 0 ≤ b) (hv : ∀ f, ‖v f‖ ≤ b) (j : J) :
    ‖extendFinite inj v j‖ ≤ b := by
  classical
  by_cases hj : j ∈ Set.range inj
  · obtain ⟨f, rfl⟩ := hj
    rw [extendFinite_at inj hi]
    exact hv f
  · rw [extendFinite_zero inj v j hj, norm_zero]
    exact hb

theorem act_extendFinite (inj : F → J) (hi : Function.Injective inj)
    (K : I → J → ℝ) (v : F → V) (i : I) :
    act K (extendFinite inj v) i = ∑ f, K i (inj f) • v f := by
  classical
  rw [act, tsum_eq_sum (s := Finset.univ.image inj)]
  · rw [Finset.sum_image (fun _ _ _ _ h => hi h)]
    exact Finset.sum_congr rfl fun f _ => congrArg (K i (inj f) • ·) (extendFinite_at inj hi v f)
  · intro j hj
    rw [extendFinite_zero inj v j (by simpa using hj), smul_zero]

theorem act_finite_support (inj : F → J) (hi : Function.Injective inj)
    (K : I → J → ℝ) (v : J → V) (i : I)
    (h : ∀ j, K i j ≠ 0 → j ∈ Set.range inj) :
    act K v i = ∑ f, K i (inj f) • v (inj f) := by
  classical
  rw [act, tsum_eq_sum (s := Finset.univ.image inj)]
  · rw [Finset.sum_image (fun _ _ _ _ h => hi h)]
  · intro j hj
    have hz : K i j = 0 := by
      by_contra hn
      exact hj (by simpa using h j hn)
    simp [hz]

theorem act_finite_congr (inj : F → J) (hi : Function.Injective inj)
    (K : I → J → ℝ) (v : J → V) (v' : F → V) (i : I)
    (h : ∀ j, K i j ≠ 0 → j ∈ Set.range inj)
    (h' : ∀ f, K i (inj f) ≠ 0 → v' f = v (inj f)) :
    act K v i = ∑ f, K i (inj f) • v' f := by
  rw [act_finite_support inj hi K v i h]
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : K i (inj f) = 0
  · simp [hf]
  · rw [h' f hf]

end SigmaModel.EnergyLowerAt
