module

public import SigmaModel.Proofs.Compact.LocalCentres.DerivativeComparison
public import SigmaModel.Proofs.Compact.LocalCentres.PredictionTaylor

/-!
# Alignment and localized first-derivative error (P2:L1084–1087)

A centre fixed by all pole stabilizers is the pole when its chord error
is less than one. Finite differences and exponential jets give a small
product-weighted error in the first derivative.
-/

public section

open SigmaModel.Compact SigmaModel.CompactQuartic

namespace SigmaModel.CompactLocalCentres

theorem aligned_of_equivariant {R n : ℕ} [NeZero R] (F : Config (Site R R) n → Sph n)
    (e : Sph n) (hnear : ‖(F (fun _ => e) : Amb n) - e‖ < 1)
    (hequiv : ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n,
      F (rotConfig a (fun _ => e)) = rotSpin a (F (fun _ => e))) :
    F (fun _ => e) = e := by
  let L := (ℝ ∙ (e : Amb n))
  let a := L.reflection
  have ha : a (e : Amb n) = e :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hconst : rotConfig a (fun _ : Site R R => e) = fun _ => e := by
    funext y
    exact Subtype.ext ha
  have he := hequiv a
  rw [hconst] at he
  have hfix : a (F (fun _ => e) : Amb n) = F (fun _ => e) :=
    congrArg Subtype.val he.symm
  have hmem : (F (fun _ => e) : Amb n) ∈ L :=
    (L.reflection_eq_self_iff _).mp hfix
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hnorm (q : Sph n) : ‖(q : Amb n)‖ = 1 := by
    have h := q.property
    rwa [Metric.mem_sphere, dist_zero_right] at h
  have hcn : |c| = 1 := by
    simpa [norm_smul, Real.norm_eq_abs, hnorm] using congrArg norm hc
  have hc' : c = 1 ∨ c = -1 := by
    by_cases hc₀ : 0 ≤ c
    · rw [abs_of_nonneg hc₀] at hcn
      exact Or.inl hcn
    · rw [abs_of_neg (lt_of_not_ge hc₀)] at hcn
      exact Or.inr (by linarith)
  rcases hc' with h | h
  · apply Subtype.ext
    rw [← hc, h, one_smul]
  · rw [← hc, h] at hnear
    have he' : (-1 : ℝ) • (e : Amb n) - e = (-2 : ℝ) • (e : Amb n) := by module
    rw [he', norm_smul, hnorm] at hnear
    norm_num at hnear

variable {X E : Type*} [Fintype X] [DecidableEq X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem linear_weighted_eval (L : (X → Amb n) →L[ℝ] E)
    (C : ℝ) (W : X → ℝ)
    (h : ∀ x (v : Amb n), ‖v‖ ≤ 1 → ‖L (Pi.single x v)‖ ≤ C * W x)
    (v : X → Amb n) :
    ‖L v‖ ≤ C * ∑ x, W x * ‖v x‖ := by
  have he : v = ∑ x, Pi.single x (v x) := by
    ext x
    simp [Finset.sum_apply, Finset.sum_pi_single]
  conv_lhs => rw [he, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  let u := ‖v x‖⁻¹ • v x
  have hu : ‖u‖ ≤ 1 := by
    by_cases hz : v x = 0
    · simp [u, hz]
    · simp [u, norm_smul, norm_ne_zero_iff.mpr hz]
  have hscale : (Pi.single x (v x) : X → Amb n) =
      ‖v x‖ • (Pi.single x u : X → Amb n) := by
    ext y
    by_cases hy : y = x
    · subst y
      by_cases hz : v x = 0
      · simp [u, hz]
      · simp [u, smul_smul, norm_ne_zero_iff.mpr hz]
    · simp [hy]
  rw [hscale, map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (h x u hu) (norm_nonneg _)).trans_eq (by ring)

theorem first_jet_exp_small {R n : ℕ} [NeZero R] (F G : Config (Site R R) n → Amb n)
    {τ C ρ t : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C) (_hρ : 0 ≤ ρ)
    (ht : 0 < t) (htτ : t ≤ τ / 16) (ht₁ : t ≤ 1 / 4) (ht₂ : t ≤ τ ^ 4)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart (8 * τ))))
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart (chart (8 * τ))))
    (hF₂ : ∀ q ∈ chart (8 * τ), ∀ (I : Fin 2 → Site R R) (v : Fin 2 → Amb n),
      (∀ j, ‖v j‖ ≤ 1) → ‖jet F q I v‖ ≤ C)
    (hG₂ : ∀ q ∈ chart (8 * τ), ∀ (I : Fin 2 → Site R R) (v : Fin 2 → Amb n),
      (∀ j, ‖v j‖ ≤ 1) → ‖jet G q I v‖ ≤ C)
    (hclose : ∀ q ∈ chart (4 * τ), ‖F q - G q‖ ≤ t ^ 2)
    (o : Site R R) (e : Sph n)
    (hF₁ : ∀ Y v, ‖v‖ ≤ 1 → ‖jet F (fun _ => e) ![Y] ![v]‖ ≤
      C * Real.exp (-ρ * siteDist o Y))
    (hG₁ : ∀ Y v, ‖v‖ ≤ 1 → ‖jet G (fun _ => e) ![Y] ![v]‖ ≤
      C * Real.exp (-ρ * siteDist o Y))
    (Y : Site R R) (v : Amb n) (hv : ‖v‖ ≤ 1) :
    ‖jet F (fun _ => e) ![Y] ![v] - jet G (fun _ => e) ![Y] ![v]‖ ≤
      (8 * C + 2) * τ ^ 2 * Real.exp (-(ρ / 2) * siteDist o Y) := by
  let a := ‖jet F (fun _ => e) ![Y] ![v] - jet G (fun _ => e) ![Y] ![v]‖
  have ha : 0 ≤ a := norm_nonneg _
  have h₁ : a ≤ (8 * C + 2) * t :=
    firstJet_diff_at_constant F G hτ hC ht htτ ht₁ hF hG hF₂ hG₂ hclose e Y v hv
  have h₂ : a ≤ (8 * C + 2) * Real.exp (-ρ * siteDist o Y) := by
    refine (norm_sub_le _ _).trans ((add_le_add (hF₁ Y v hv) (hG₁ Y v hv)).trans ?_)
    nlinarith [Real.exp_pos (-ρ * siteDist o Y)]
  have hs : a * a ≤ ((8 * C + 2) * t) *
      ((8 * C + 2) * Real.exp (-ρ * siteDist o Y)) :=
    mul_le_mul h₁ h₂ ha (by positivity)
  have h' : a ^ 2 ≤ ((8 * C + 2) * τ ^ 2 * Real.exp (-(ρ / 2) * siteDist o Y)) ^ 2 := by
    have he : Real.exp (-(ρ / 2) * siteDist o Y) ^ 2 =
        Real.exp (-ρ * siteDist o Y) := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
      ring
    rw [mul_pow, mul_pow, he]
    have hle := mul_le_mul_of_nonneg_right ht₂
      (show 0 ≤ (8 * C + 2) ^ 2 * Real.exp (-ρ * siteDist o Y) by positivity)
    calc
      a ^ 2 ≤ ((8 * C + 2) * t) * ((8 * C + 2) * Real.exp (-ρ * siteDist o Y)) := by
        simpa only [pow_two] using hs
      _ = t * ((8 * C + 2) ^ 2 * Real.exp (-ρ * siteDist o Y)) := by ring
      _ ≤ _ := hle.trans_eq (by ring)
  exact le_of_sq_le_sq h' (by positivity)

end SigmaModel.CompactLocalCentres
