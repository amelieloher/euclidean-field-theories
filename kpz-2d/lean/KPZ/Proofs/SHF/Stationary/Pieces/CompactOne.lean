module

public import KPZ.Proofs.SHF.Stationary.Pieces.Approx
public import KPZ.Proofs.SHF.Stationary.Pieces.Partition
public import KPZ.Proofs.SHF.Stationary.Pieces.MeasProd
public import KPZ.Proofs.SHF.Stationary.Pieces.Four
public import KPZ.Proofs.SHF.Stationary.Truncation.Cutoff

/-!
# Lemma 4.5(iii): one piece, a compactly supported integrand

`paper-shf/sections/04-stationary.tex:124-128`. For `H ∈ C_c(ℝ² × (ℝ² × ℝ²))` the integrals
`∫ H d(ν^{(k)}_{s₀} ⊗ 𝒵^{(k)}_{s,t})` converge in law to `∫ H d(ν_{s₀} ⊗ Z_{s,t})`, jointly with
the hypothesis (`compact_one`). With a partition of unity `θ_i` of mesh `r` in the first variable,
`|∫ H d(α ⊗ β) - Σ_i α(θ_i) β(H(c_i, ·))| ≤ δ α(χ_1) β(χ)` (`bound_gen`), and the sums are
continuous functions of the pairings of the hypothesis (`fddTendsto_new_of_bound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.PiecesProof

open TruncationCutoff

/-- The section `y ↦ H(x, y)` of a compactly supported function. -/
@[expose] def secCc {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (H : C_c(X × Y, ℝ)) (x : X) : C_c(Y, ℝ) where
  toFun y := H (x, y)
  continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
  hasCompactSupport' := by
    refine HasCompactSupport.intro (IsCompact.image H.hasCompactSupport continuous_snd)
      fun y hy => ?_
    by_contra h0
    exact hy ⟨(x, y), subset_tsupport _ h0, rfl⟩

/-- The cut-off `min(1, (N + 1 - |x|)⁺)` as a compactly supported function. -/
@[expose] def oneCc {V : Type*} [NormedAddCommGroup V] [ProperSpace V] (N : ℝ) : C_c(V, ℝ) :=
  truncCc (fun _ => (1 : ℝ)) continuous_const N

section Det

variable {V : Type*} [NormedAddCommGroup V] [ProperSpace V]

theorem oneCc_nonneg (N : ℝ) (x : V) : 0 ≤ oneCc N x :=
  truncCc_nonneg continuous_const (fun _ => zero_le_one) N x

theorem oneCc_eq {N : ℝ} {x : V} (hx : ‖x‖ ≤ N) : oneCc N x = 1 :=
  truncCc_eq continuous_const hx

omit [ProperSpace V] in
/-- A compactly supported function vanishes outside a ball. -/
theorem exists_norm_bound (H : C_c(V, ℝ)) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ∀ u, H u ≠ 0 → ‖u‖ ≤ ρ := by
  obtain ⟨ρ, hρ⟩ := (IsCompact.isBounded H.hasCompactSupport).subset_closedBall 0
  refine ⟨max ρ 0, le_max_right _ _, fun u hu => ?_⟩
  have h := hρ (subset_tsupport _ hu)
  rw [mem_closedBall_zero_iff] at h
  exact h.trans (le_max_left _ _)

end Det

/-- **The deterministic bound.** For a partition `θ_i` of mesh `r` that sums to one on the ball
of radius `ρ` (which contains the support of `H`), and a modulus `|H(x, y) - H(x', y)| ≤ δ χ(y)`
for `|x - x'| < r`, the integral `∫ H d(α ⊗ β)` is `Σ_i α(θ_i) β(H(c_i, ·))` up to
`δ α(χ_1) β(χ)`. -/
theorem bound_gen {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [ProperSpace X]
    [ProperSpace Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (H : C_c(X × Y, ℝ)) {ρ : ℝ} (hρ : ∀ u, H u ≠ 0 → ‖u‖ ≤ ρ) {δ r : ℝ} (hδ : 0 ≤ δ)
    (hmod : ∀ x x' y, dist x x' < r → |H (x, y) - H (x', y)| ≤ δ * oneCc ρ y)
    {ι : Type*} [Fintype ι] (c : ι → X) (θ : ι → X → ℝ) (hθ0 : ∀ i x, 0 ≤ θ i x)
    (hθK : ∀ x, ‖x‖ ≤ ρ → ∑ i, θ i x = 1) (hθr : ∀ i x, θ i x ≠ 0 → dist x (c i) < r)
    (χ1 : X → ℝ) (hχ1 : ∀ x, ∑ i, θ i x ≤ χ1 x) (α : Measure X) [IsLocallyFiniteMeasure α]
    (β : Measure Y) [IsLocallyFiniteMeasure β] (hθi : ∀ i, Integrable (θ i) α)
    (hχ1i : Integrable χ1 α) :
    |∑ i, (∫ x, θ i x ∂α) * (∫ y, secCc H (c i) y ∂β) - ∫ u, H u ∂(α.prod β)| ≤
      δ * ((∫ x, χ1 x ∂α) * ∫ y, oneCc ρ y ∂β) := by
  have hFK : ∀ x ∉ {x : X | ‖x‖ ≤ ρ}, ∀ y, H (x, y) = 0 := fun x hx y => by
    by_contra h0
    exact hx ((norm_fst_le (x, y)).trans (hρ _ h0))
  have hint : Integrable (fun u : X × Y => H (u.1, u.2)) (α.prod β) :=
    H.continuous.integrable_of_hasCompactSupport H.hasCompactSupport
  have hFi : ∀ i, Integrable (fun y => H (c i, y)) β := fun i =>
    (secCc H (c i)).continuous.integrable_of_hasCompactSupport (secCc H (c i)).hasCompactSupport
  have hχ : Integrable (fun y => oneCc ρ y) β :=
    (oneCc ρ).continuous.integrable_of_hasCompactSupport (oneCc ρ).hasCompactSupport
  have h := abs_integral_sub_sum_le (K := {x : X | ‖x‖ ≤ ρ}) (F := fun x y => H (x, y)) c θ hθ0
    hθK hθr hFK hmod hint hθi hFi hχ
  rw [abs_sub_comm]
  have h0 : 0 ≤ ∫ y, oneCc ρ y ∂β := integral_nonneg fun y => oneCc_nonneg ρ y
  have h1 : ∫ x, ∑ i, θ i x ∂α ≤ ∫ x, χ1 x ∂α :=
    integral_mono (integrable_finsetSum _ fun i _ => hθi i) hχ1i hχ1
  calc _ ≤ δ * (∫ x, ∑ i, θ i x ∂α) * ∫ y, oneCc ρ y ∂β := h
    _ ≤ δ * (∫ x, χ1 x ∂α) * ∫ y, oneCc ρ y ∂β := by gcongr
    _ = _ := mul_assoc _ _ _

/-- A partition of mesh `r ≤ 1` centred in the ball of radius `ρ` sums to at most `χ_1`, the
cut-off at radius `ρ + 1`. -/
theorem sum_le_oneCc {X : Type*} [NormedAddCommGroup X] [ProperSpace X] {ρ r : ℝ}
    (hr : r ≤ 1) {T : Finset X} (θ : T → X → ℝ) (hθ1 : ∀ x, ∑ i, θ i x ≤ 1)
    (hθr : ∀ i x, θ i x ≠ 0 → dist x i < r) (hTK : ∀ i : T, (i : X) ∈ closedBall (0 : X) ρ)
    (x : X) : ∑ i, θ i x ≤ oneCc (ρ + 1) x := by
  by_cases hx : ∃ i, θ i x ≠ 0
  · obtain ⟨i, hi⟩ := hx
    have h1 := hθr i x hi
    have h2 := hTK i
    rw [mem_closedBall_zero_iff] at h2
    have h3 : ‖x‖ ≤ ρ + 1 := by
      calc ‖x‖ ≤ ‖(i : X)‖ + ‖x - i‖ := norm_le_insert' x i
        _ ≤ ρ + 1 := add_le_add h2 (by rw [← dist_eq_norm]; linarith)
    rw [oneCc_eq h3]
    exact hθ1 x
  · push Not at hx
    simp only [hx, Finset.sum_const_zero]
    exact oneCc_nonneg _ x

variable {η : Mollifier} {S : StationarySequence η (unitLength η (thetaStar η))}
  {φ : ℕ → ℕ} {F : Set ℝ≥0} {s₀ : ℝ≥0} {J : Type} {Yk : ∀ k, J → S.Ω (φ k) → ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω} {Y : J → Ω → ℝ}

/-- The index of the pairing `ν_{s₀}(f)` among the observables. -/
@[expose] def idxMeas (J : Type) (hs₀ : s₀ ∈ F) (f : C_c(Plane, ℝ)) : J ⊕ BasicObsOn F :=
  Sum.inr (Sum.inl ⟨(s₀, f), hs₀⟩)

/-- The index of the pairing `Z_{s,t}(f)` among the observables. -/
@[expose] def idxFlow (J : Type) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (f : C_c(Plane × Plane, ℝ)) : J ⊕ BasicObsOn F :=
  Sum.inr (Sum.inr ⟨⟨(s, t, f), hst⟩, hs⟩)

/-- **One piece, a compactly supported integrand.** -/
theorem compact_one (hS : IsSeq S) (hs₀ : s₀ ∈ F) (hZ : IsRandomFlow Z)
    (hconv : HypH S φ F Yk P ν Z Y) {s t : ℝ} (hs : (s₀ : ℝ) ≤ s) (hst : s < t)
    (H : C_c(Plane × (Plane × Plane), ℝ)) :
    FddTendsto (fun k => S.P (φ k))
      (fun k => extend
        (fun ω => ∫ u, H u ∂((S.measure (φ k) s₀ ω).prod (S.kernels (φ k) s t ω)))
        (Yk k) (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
      P (extend (fun ω => ∫ u, H u ∂((ν s₀ ω).prod (Z s t ω))) Y (basicObsOn F ν Z)) := by
  have hs0 : 0 ≤ s := s₀.coe_nonneg.trans hs
  obtain ⟨ρ, -, hρ⟩ := exists_norm_bound H
  set δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hδdef
  have hδpos : ∀ m, 0 < δ m := fun m => by positivity
  have hmod : ∀ m : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ x x' y, dist x x' < r →
      |H (x, y) - H (x', y)| ≤ δ m * oneCc ρ y := fun m =>
    exists_modulus H.continuous H.hasCompactSupport (hδpos m) (oneCc_nonneg ρ)
      (fun x y h0 => (oneCc_eq ((norm_snd_le (x, y)).trans (hρ _ h0))).ge)
  choose r hr hrmod using hmod
  have hpart : ∀ m : ℕ, ∃ (T : Finset Plane) (θ : T → C_c(Plane, ℝ)), (∀ i x, 0 ≤ θ i x) ∧
      (∀ x, ∑ i, θ i x ≤ 1) ∧ (∀ x ∈ closedBall (0 : Plane) ρ, ∑ i, θ i x = 1) ∧
      (∀ i x, θ i x ≠ 0 → dist x i < min (r m) 1) ∧
      (∀ i : T, (i : Plane) ∈ closedBall (0 : Plane) ρ) := fun m =>
    exists_partition (isCompact_closedBall 0 ρ) (lt_min (hr m) one_pos)
  choose T θ hθ0 hθ1 hθK hθr hTK using hpart
  have hχ1 : ∀ m x, ∑ i, θ m i x ≤ oneCc (ρ + 1) x := fun m x =>
    sum_le_oneCc (min_le_right _ _) (fun i => θ m i) (hθ1 m) (hθr m) (hTK m) x
  have hθK' : ∀ m x, ‖x‖ ≤ ρ → ∑ i, θ m i x = 1 := fun m x hx =>
    hθK m x (mem_closedBall_zero_iff.2 hx)
  have hmod' : ∀ m x x' y, dist x x' < min (r m) 1 →
      |H (x, y) - H (x', y)| ≤ δ m * oneCc ρ y := fun m x x' y h =>
    hrmod m x x' y (lt_of_lt_of_le h (min_le_left _ _))
  refine fddTendsto_new_of_bound (fun k => Yk k)
    (fun k => basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))) Y
    (basicObsOn F ν Z) hconv (idxMeas J hs₀ 0) _ _
    (fun k => aemeasurable_integral_one hS (φ k) s₀ hst H)
    ![idxMeas J hs₀ (oneCc (ρ + 1)), idxFlow J hs0 hst (oneCc ρ)] (fun v => v 0 * v 1)
    ((continuous_apply 0).mul (continuous_apply 1)) δ tendsto_one_div_add_atTop_nhds_zero_nat
    (fun m => (hδpos m).le) (fun m => ↥(T m) ⊕ ↥(T m))
    (fun m => Sum.elim (fun i => idxMeas J hs₀ (θ m i)) (fun i => idxFlow J hs0 hst (secCc H i)))
    (fun m v => ∑ i, v (Sum.inl i) * v (Sum.inr i))
    (fun m => continuous_finsetSum _ fun i _ => (continuous_apply _).mul (continuous_apply _))
    ?_ ?_
  · intro m k
    filter_upwards [ae_locallyFinite_kernelFlow η (S.white (φ k)).toIsWhiteNoise (S.eps_pos _)
      (S.v_pos _).le (eps_le_side hS _) hst] with ω hω
    have := locallyFinite_measure (S := S) (φ k) s₀ ω
    have : IsLocallyFiniteMeasure (S.kernels (φ k) s t ω) := hω
    exact bound_gen H hρ (hδpos m).le (hmod' m) (fun i : T m => (i : Plane)) (fun i => θ m i)
      (hθ0 m) (hθK' m) (hθr m) _ (hχ1 m) (S.measure (φ k) s₀ ω) (S.kernels (φ k) s t ω)
      (fun i => (θ m i).continuous.integrable_of_hasCompactSupport (θ m i).hasCompactSupport)
      ((oneCc (ρ + 1)).continuous.integrable_of_hasCompactSupport
        (oneCc (ρ + 1)).hasCompactSupport)
  · intro m
    filter_upwards [ae_locallyFinite hS hs₀ hconv] with ω hω
    have : IsLocallyFiniteMeasure (ν s₀ ω) := hω
    have : IsLocallyFiniteMeasure (Z s t ω) := hZ.locallyFinite s t hst ω
    exact bound_gen H hρ (hδpos m).le (hmod' m) (fun i : T m => (i : Plane)) (fun i => θ m i)
      (hθ0 m) (hθK' m) (hθr m) _ (hχ1 m) (ν s₀ ω) (Z s t ω)
      (fun i => (θ m i).continuous.integrable_of_hasCompactSupport (θ m i).hasCompactSupport)
      ((oneCc (ρ + 1)).continuous.integrable_of_hasCompactSupport
        (oneCc (ρ + 1)).hasCompactSupport)

end KPZ.SHF.PiecesProof
