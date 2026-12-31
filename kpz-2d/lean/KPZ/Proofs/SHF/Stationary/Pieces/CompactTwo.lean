module

public import KPZ.Proofs.SHF.Stationary.Pieces.CompactOne

/-!
# Lemma 4.5(iii): two pieces, a compactly supported integrand

`paper-shf/sections/04-stationary.tex:124-128`. For `H ∈ C_c((ℝ² × ℝ⁴) × ℝ⁴)` the integrals
`∫ H d(ν^{(k)}_{s₀} ⊗ 𝒵^{(k)}_{s_1,t_1} ⊗ 𝒵^{(k)}_{s_2,t_2})` converge in law, jointly with the
hypothesis (`compact_two`). The partition of unity in the first two variables is a product
`θ_i(x) θ'_j(z_1)` (`bound_two`), so that its pairings are products of pairings of the hypothesis.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.PiecesProof

open TruncationCutoff

/-- **The deterministic bound for a product partition.** -/
theorem bound_two {X₁ X₂ Y : Type*} [NormedAddCommGroup X₁] [NormedAddCommGroup X₂]
    [NormedAddCommGroup Y] [ProperSpace X₁] [ProperSpace X₂] [ProperSpace Y]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace Y] [BorelSpace X₁]
    [BorelSpace X₂] [BorelSpace Y] [SecondCountableTopology X₁] [SecondCountableTopology X₂]
    (H : C_c((X₁ × X₂) × Y, ℝ)) {ρ : ℝ} (hρ : ∀ u, H u ≠ 0 → ‖u‖ ≤ ρ) {δ r : ℝ} (hδ : 0 ≤ δ)
    (hr : r ≤ 1)
    (hmod : ∀ x x' y, dist x x' < r → |H (x, y) - H (x', y)| ≤ δ * oneCc ρ y)
    {T₁ : Finset X₁} {T₂ : Finset X₂} (θ₁ : T₁ → C_c(X₁, ℝ)) (θ₂ : T₂ → C_c(X₂, ℝ))
    (hθ0₁ : ∀ i x, 0 ≤ θ₁ i x) (hθ0₂ : ∀ i x, 0 ≤ θ₂ i x)
    (hθ1₁ : ∀ x, ∑ i, θ₁ i x ≤ 1) (hθ1₂ : ∀ x, ∑ i, θ₂ i x ≤ 1)
    (hθK₁ : ∀ x, ‖x‖ ≤ ρ → ∑ i, θ₁ i x = 1) (hθK₂ : ∀ x, ‖x‖ ≤ ρ → ∑ i, θ₂ i x = 1)
    (hθr₁ : ∀ i x, θ₁ i x ≠ 0 → dist x i < r) (hθr₂ : ∀ i x, θ₂ i x ≠ 0 → dist x i < r)
    (hTK₁ : ∀ i : T₁, (i : X₁) ∈ closedBall (0 : X₁) ρ)
    (hTK₂ : ∀ i : T₂, (i : X₂) ∈ closedBall (0 : X₂) ρ)
    (α₁ : Measure X₁) [IsLocallyFiniteMeasure α₁] (α₂ : Measure X₂) [IsLocallyFiniteMeasure α₂]
    (β : Measure Y) [IsLocallyFiniteMeasure β] :
    |∑ p : T₁ × T₂, (∫ x, θ₁ p.1 x ∂α₁) * (∫ x, θ₂ p.2 x ∂α₂) *
        (∫ y, secCc H ((p.1 : X₁), (p.2 : X₂)) y ∂β) - ∫ u, H u ∂((α₁.prod α₂).prod β)| ≤
      δ * ((∫ x, oneCc (ρ + 1) x ∂α₁) * (∫ x, oneCc (ρ + 1) x ∂α₂) * ∫ y, oneCc ρ y ∂β) := by
  have hint₁ (f : C_c(X₁, ℝ)) : Integrable f α₁ :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hint₂ (f : C_c(X₂, ℝ)) : Integrable f α₂ :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hsum (u : X₁ × X₂) : ∑ p : T₁ × T₂, θ₁ p.1 u.1 * θ₂ p.2 u.2 =
      (∑ i, θ₁ i u.1) * ∑ j, θ₂ j u.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hθK : ∀ u : X₁ × X₂, ‖u‖ ≤ ρ → ∑ p : T₁ × T₂, θ₁ p.1 u.1 * θ₂ p.2 u.2 = 1 := by
    intro u hu
    rw [hsum, hθK₁ _ ((norm_fst_le u).trans hu), hθK₂ _ ((norm_snd_le u).trans hu), one_mul]
  have hθr : ∀ (p : T₁ × T₂) (u : X₁ × X₂), θ₁ p.1 u.1 * θ₂ p.2 u.2 ≠ 0 →
      dist u ((p.1 : X₁), (p.2 : X₂)) < r := by
    intro p u hp
    rw [Prod.dist_eq]
    exact max_lt (hθr₁ _ _ (left_ne_zero_of_mul hp)) (hθr₂ _ _ (right_ne_zero_of_mul hp))
  have hχ1 : ∀ u : X₁ × X₂, ∑ p : T₁ × T₂, θ₁ p.1 u.1 * θ₂ p.2 u.2 ≤
      oneCc (ρ + 1) u.1 * oneCc (ρ + 1) u.2 := by
    intro u
    rw [hsum]
    exact mul_le_mul (sum_le_oneCc hr (fun i => θ₁ i) hθ1₁ hθr₁ hTK₁ u.1)
      (sum_le_oneCc hr (fun i => θ₂ i) hθ1₂ hθr₂ hTK₂ u.2)
      (Finset.sum_nonneg fun j _ => hθ0₂ j u.2) (oneCc_nonneg _ _)
  have h := bound_gen H hρ hδ hmod (fun p : T₁ × T₂ => ((p.1 : X₁), (p.2 : X₂)))
    (fun p u => θ₁ p.1 u.1 * θ₂ p.2 u.2) (fun p u => mul_nonneg (hθ0₁ _ _) (hθ0₂ _ _)) hθK hθr
    (fun u => oneCc (ρ + 1) u.1 * oneCc (ρ + 1) u.2) hχ1 (α₁.prod α₂) β
    (fun p => (hint₁ _).mul_prod (hint₂ _)) ((hint₁ _).mul_prod (hint₂ _))
  simp only [integral_prod_mul] at h
  exact h

variable {η : Mollifier} {S : StationarySequence η (unitLength η (thetaStar η))}
  {φ : ℕ → ℕ} {F : Set ℝ≥0} {s₀ : ℝ≥0} {J : Type} {Yk : ∀ k, J → S.Ω (φ k) → ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω} {Y : J → Ω → ℝ}

/-- **Two pieces, a compactly supported integrand.** -/
theorem compact_two (hS : IsSeq S) (hs₀ : s₀ ∈ F) (hZ : IsRandomFlow Z)
    (hconv : HypH S φ F Yk P ν Z Y) {s₁ t₁ s₂ t₂ : ℝ} (hs₁ : (s₀ : ℝ) ≤ s₁) (hst₁ : s₁ < t₁)
    (hs₂ : (s₀ : ℝ) ≤ s₂) (hst₂ : s₂ < t₂)
    (H : C_c((Plane × (Plane × Plane)) × (Plane × Plane), ℝ)) :
    FddTendsto (fun k => S.P (φ k))
      (fun k => extend
        (fun ω => ∫ u, H u ∂(((S.measure (φ k) s₀ ω).prod (S.kernels (φ k) s₁ t₁ ω)).prod
          (S.kernels (φ k) s₂ t₂ ω)))
        (Yk k) (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
      P (extend (fun ω => ∫ u, H u ∂(((ν s₀ ω).prod (Z s₁ t₁ ω)).prod (Z s₂ t₂ ω))) Y
        (basicObsOn F ν Z)) := by
  have hs0₁ : 0 ≤ s₁ := s₀.coe_nonneg.trans hs₁
  have hs0₂ : 0 ≤ s₂ := s₀.coe_nonneg.trans hs₂
  obtain ⟨ρ, -, hρ⟩ := exists_norm_bound H
  set δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hδdef
  have hδpos : ∀ m, 0 < δ m := fun m => by positivity
  have hmod : ∀ m : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ x x' y, dist x x' < r →
      |H (x, y) - H (x', y)| ≤ δ m * oneCc ρ y := fun m =>
    exists_modulus H.continuous H.hasCompactSupport (hδpos m) (oneCc_nonneg ρ)
      (fun x y h0 => (oneCc_eq ((norm_snd_le (x, y)).trans (hρ _ h0))).ge)
  choose r hr hrmod using hmod
  have hpart₁ : ∀ m : ℕ, ∃ (T : Finset Plane) (θ : T → C_c(Plane, ℝ)), (∀ i x, 0 ≤ θ i x) ∧
      (∀ x, ∑ i, θ i x ≤ 1) ∧ (∀ x ∈ closedBall (0 : Plane) ρ, ∑ i, θ i x = 1) ∧
      (∀ i x, θ i x ≠ 0 → dist x i < min (r m) 1) ∧
      (∀ i : T, (i : Plane) ∈ closedBall (0 : Plane) ρ) := fun m =>
    exists_partition (isCompact_closedBall 0 ρ) (lt_min (hr m) one_pos)
  choose T₁ θ₁ hθ0₁ hθ1₁ hθK₁ hθr₁ hTK₁ using hpart₁
  have hpart₂ : ∀ m : ℕ, ∃ (T : Finset (Plane × Plane)) (θ : T → C_c(Plane × Plane, ℝ)),
      (∀ i x, 0 ≤ θ i x) ∧
      (∀ x, ∑ i, θ i x ≤ 1) ∧ (∀ x ∈ closedBall (0 : Plane × Plane) ρ, ∑ i, θ i x = 1) ∧
      (∀ i x, θ i x ≠ 0 → dist x i < min (r m) 1) ∧
      (∀ i : T, (i : Plane × Plane) ∈ closedBall (0 : Plane × Plane) ρ) := fun m =>
    exists_partition (isCompact_closedBall 0 ρ) (lt_min (hr m) one_pos)
  choose T₂ θ₂ hθ0₂ hθ1₂ hθK₂ hθr₂ hTK₂ using hpart₂
  have hmod' : ∀ m x x' y, dist x x' < min (r m) 1 →
      |H (x, y) - H (x', y)| ≤ δ m * oneCc ρ y := fun m x x' y h =>
    hrmod m x x' y (lt_of_lt_of_le h (min_le_left _ _))
  refine fddTendsto_new_of_bound (fun k => Yk k)
    (fun k => basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))) Y
    (basicObsOn F ν Z) hconv (idxMeas J hs₀ 0) _ _
    (fun k => aemeasurable_integral_two hS (φ k) s₀ hst₁ hst₂ H)
    ![idxMeas J hs₀ (oneCc (ρ + 1)), idxFlow J hs0₁ hst₁ (oneCc (ρ + 1)),
      idxFlow J hs0₂ hst₂ (oneCc ρ)] (fun v => v 0 * v 1 * v 2)
    (((continuous_apply 0).mul (continuous_apply 1)).mul (continuous_apply 2)) δ
    tendsto_one_div_add_atTop_nhds_zero_nat (fun m => (hδpos m).le)
    (fun m => (↥(T₁ m) ⊕ ↥(T₂ m)) ⊕ (↥(T₁ m) × ↥(T₂ m)))
    (fun m => Sum.elim (Sum.elim (fun i => idxMeas J hs₀ (θ₁ m i))
      (fun j => idxFlow J hs0₁ hst₁ (θ₂ m j)))
      (fun p => idxFlow J hs0₂ hst₂ (secCc H (((p.1 : Plane), (p.2 : Plane × Plane))))))
    (fun m v => ∑ p : ↥(T₁ m) × ↥(T₂ m),
      v (Sum.inl (Sum.inl p.1)) * v (Sum.inl (Sum.inr p.2)) * v (Sum.inr p))
    (fun m => continuous_finsetSum _ fun i _ =>
      ((continuous_apply (Sum.inl (Sum.inl i.1))).mul
        (continuous_apply (Sum.inl (Sum.inr i.2)))).mul (continuous_apply (Sum.inr i)))
    ?_ ?_
  · intro m k
    have hwn := (S.white (φ k)).toIsWhiteNoise
    filter_upwards [ae_locallyFinite_kernelFlow η hwn (S.eps_pos _) (S.v_pos _).le
      (eps_le_side hS _) hst₁, ae_locallyFinite_kernelFlow η hwn (S.eps_pos _) (S.v_pos _).le
      (eps_le_side hS _) hst₂] with ω hω₁ hω₂
    have := locallyFinite_measure (S := S) (φ k) s₀ ω
    have : IsLocallyFiniteMeasure (S.kernels (φ k) s₁ t₁ ω) := hω₁
    have : IsLocallyFiniteMeasure (S.kernels (φ k) s₂ t₂ ω) := hω₂
    exact bound_two H hρ (hδpos m).le (min_le_right _ _) (hmod' m) (θ₁ m) (θ₂ m) (hθ0₁ m)
      (hθ0₂ m) (hθ1₁ m) (hθ1₂ m) (fun x hx => hθK₁ m x (mem_closedBall_zero_iff.2 hx))
      (fun x hx => hθK₂ m x (mem_closedBall_zero_iff.2 hx)) (hθr₁ m) (hθr₂ m) (hTK₁ m)
      (hTK₂ m) (S.measure (φ k) s₀ ω) (S.kernels (φ k) s₁ t₁ ω) (S.kernels (φ k) s₂ t₂ ω)
  · intro m
    filter_upwards [ae_locallyFinite hS hs₀ hconv] with ω hω
    have : IsLocallyFiniteMeasure (ν s₀ ω) := hω
    have : IsLocallyFiniteMeasure (Z s₁ t₁ ω) := hZ.locallyFinite s₁ t₁ hst₁ ω
    have : IsLocallyFiniteMeasure (Z s₂ t₂ ω) := hZ.locallyFinite s₂ t₂ hst₂ ω
    exact bound_two H hρ (hδpos m).le (min_le_right _ _) (hmod' m) (θ₁ m) (θ₂ m) (hθ0₁ m)
      (hθ0₂ m) (hθ1₁ m) (hθ1₂ m) (fun x hx => hθK₁ m x (mem_closedBall_zero_iff.2 hx))
      (fun x hx => hθK₂ m x (mem_closedBall_zero_iff.2 hx)) (hθr₁ m) (hθr₂ m) (hTK₁ m)
      (hTK₂ m) (ν s₀ ω) (Z s₁ t₁ ω) (Z s₂ t₂ ω)

end KPZ.SHF.PiecesProof
