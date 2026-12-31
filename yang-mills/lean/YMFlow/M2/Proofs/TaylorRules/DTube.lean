module

public import YMFlow.M2.Proofs.TaylorRules.DInt
public import YMFlow.M2.Proofs.TaylorRules.Slice
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# x.taylorrules (d), part 2: integrals of jointly smooth functions on a slice

`ψ : ℝ × ℝ^K → ℝ`, `C^{n+1}` at every `(θ, 0)`, `θ ∈ [a, b]`: by compactness `ψ` is `C^{n+1}` on a tube
`[a, b] × B̄(0, r)`, its derivatives in `t` are continuous on the tube (the derivatives of `ψ` composed with
`t ↦ (θ, t)`), hence bounded, and `contDiffOn_intervalIntegral` applies on `B(0, r)`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.TaylorRules

open Set Metric

variable {K : ℕ} {ψ : ℝ × (Fin K → ℝ) → ℝ} {a b : ℝ}

/-- A tube on which `ψ` is smooth. -/
theorem tube_exists {m : ℕ} (h : ∀ θ ∈ Icc a b, ContDiffAt ℝ m ψ (θ, 0)) :
    ∃ r : ℝ, 0 < r ∧ Icc a b ×ˢ closedBall (0 : Fin K → ℝ) r ⊆ {p | ContDiffAt ℝ m ψ p} := by
  have hW : IsOpen {p | ContDiffAt ℝ m ψ p} :=
    isOpen_iff_mem_nhds.2 fun p hp => (show ContDiffAt ℝ m ψ p from hp).eventually (by simp)
  have hK0 : IsCompact (Icc a b ×ˢ ({0} : Set (Fin K → ℝ))) := isCompact_Icc.prod isCompact_singleton
  have hsub : Icc a b ×ˢ ({0} : Set (Fin K → ℝ)) ⊆ {p | ContDiffAt ℝ m ψ p} := by
    rintro ⟨θ, t⟩ ⟨h1, h2⟩
    rw [Set.mem_singleton_iff] at h2
    subst h2
    exact h θ h1
  obtain ⟨δ, hδ, hth⟩ := hK0.exists_thickening_subset_open hW hsub
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  rintro ⟨θ, t⟩ ⟨h1, h2⟩
  refine hth (mem_thickening_iff.2 ⟨(θ, 0), ⟨h1, rfl⟩, ?_⟩)
  rw [dist_prod_same_left]
  have : dist t 0 ≤ δ / 2 := h2
  linarith

theorem iteratedFDeriv_slice_eq {i : ℕ} {θ : ℝ} {t : Fin K → ℝ} (hp : ContDiffAt ℝ i ψ (θ, t)) :
    iteratedFDeriv ℝ i (fun u => ψ (θ, u)) t =
      (iteratedFDeriv ℝ i ψ (θ, t)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ (Fin K → ℝ)) := by
  have e : ∀ u : Fin K → ℝ, ((θ, 0) : ℝ × (Fin K → ℝ)) + ContinuousLinearMap.inr ℝ ℝ (Fin K → ℝ) u =
      (θ, u) := fun u => by simp
  have hp' : ContDiffAt ℝ i ψ ((θ, 0) + ContinuousLinearMap.inr ℝ ℝ (Fin K → ℝ) t) := by
    rw [e]; exact hp
  have := iteratedFDeriv_comp_affine (p := ((θ, 0) : ℝ × (Fin K → ℝ)))
    (ContinuousLinearMap.inr ℝ ℝ (Fin K → ℝ)) hp'
  simp only [e] at this
  exact this

/-- The `t`-derivatives as a function on the tube. -/
theorem continuousOn_slice_deriv {i m : ℕ} (hi : i ≤ m) {S : Set (ℝ × (Fin K → ℝ))}
    (hS : S ⊆ {p | ContDiffAt ℝ m ψ p}) :
    ContinuousOn (fun p : ℝ × (Fin K → ℝ) => (iteratedFDeriv ℝ i ψ p).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inr ℝ ℝ (Fin K → ℝ))) S := fun p hp =>
  ((ContinuousMultilinearMap.continuous_precomp _).continuousAt.comp
    ((show ContDiffAt ℝ m ψ p from hS hp).continuousAt_iteratedFDeriv (by exact_mod_cast hi))).continuousWithinAt

/-- **Integrals over `θ` on a slice.** -/
theorem slice_integral (hab : a ≤ b) (n : ℕ) (h : ∀ θ ∈ Icc a b, ContDiffAt ℝ (n + 1 : ℕ) ψ (θ, 0)) :
    ContinuousOn (fun θ => iteratedFDeriv ℝ n (fun t => ψ (θ, t)) 0) (Icc a b) ∧
      iteratedFDeriv ℝ n (fun t => ∫ θ in a..b, ψ (θ, t)) 0 =
        ∫ θ in a..b, iteratedFDeriv ℝ n (fun t => ψ (θ, t)) 0 := by
  obtain ⟨r, hr, hT⟩ := tube_exists h
  have hmem : ∀ θ ∈ Icc a b, ∀ t ∈ ball (0 : Fin K → ℝ) r, ContDiffAt ℝ (n + 1 : ℕ) ψ (θ, t) :=
    fun θ hθ t ht => hT ⟨hθ, ball_subset_closedBall ht⟩
  have hrel : ∀ i ≤ n + 1, ∀ θ ∈ Icc a b, ∀ t ∈ ball (0 : Fin K → ℝ) r,
      iteratedFDeriv ℝ i (fun u => ψ (θ, u)) t = (iteratedFDeriv ℝ i ψ (θ, t)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ (Fin K → ℝ)) := fun i hi θ hθ t ht =>
    iteratedFDeriv_slice_eq ((hmem θ hθ t ht).of_le (by exact_mod_cast hi))
  have hc : ∀ i ≤ n + 1, ∀ t ∈ ball (0 : Fin K → ℝ) r,
      ContinuousOn (fun θ => iteratedFDeriv ℝ i (fun u => ψ (θ, u)) t) (Icc a b) := by
    intro i hi t ht
    refine ContinuousOn.congr ?_ fun θ hθ => hrel i hi θ hθ t ht
    exact (continuousOn_slice_deriv hi hT).comp (Continuous.continuousOn (by fun_prop))
      fun θ hθ => ⟨hθ, ball_subset_closedBall ht⟩
  have hb : ∀ i ≤ n + 1, ∃ C, ∀ θ ∈ Icc a b, ∀ t ∈ ball (0 : Fin K → ℝ) r,
      ‖iteratedFDeriv ℝ i (fun u => ψ (θ, u)) t‖ ≤ C := by
    intro i hi
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
      (continuousOn_slice_deriv hi hT)
    exact ⟨C, fun θ hθ t ht => by
      rw [hrel i hi θ hθ t ht]; exact hC (θ, t) ⟨hθ, ball_subset_closedBall ht⟩⟩
  have hf : ∀ θ ∈ Icc a b, ContDiffOn ℝ (n + 1 : ℕ) (fun t => ψ (θ, t)) (ball 0 r) :=
    fun θ hθ t ht => ((hmem θ hθ t ht).comp t (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have h0 : (0 : Fin K → ℝ) ∈ ball (0 : Fin K → ℝ) r := mem_ball_self hr
  exact ⟨hc n (by omega) 0 h0,
    (contDiffOn_intervalIntegral (f := fun θ t => ψ (θ, t)) hab isOpen_ball hf hc hb).2 n le_rfl 0 h0⟩

end YMFlow.M2.Proofs.TaylorRules
