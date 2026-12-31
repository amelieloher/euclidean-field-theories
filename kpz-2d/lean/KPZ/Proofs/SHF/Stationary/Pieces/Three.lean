module

public import KPZ.Proofs.SHF.Stationary.Pieces.Truncate
public import KPZ.Proofs.SHF.Stationary.Pieces.StageOne
public import KPZ.Proofs.SHF.Stationary.Pieces.CompactTwo

/-!
# Lemma 4.5(iii) of the SHF paper

`paper-shf/sections/04-stationary.tex:108-109` and the proof `04:124-128`: `Γ < ∞` almost surely
and `Γ_k → Γ` in law, jointly with the hypothesis (`three`). The expression `Γ` is
`∫ h d(ν_{s₀} ⊗ Z_{s,t})` or `∫ h d(ν_{s₀} ⊗ Z_{s_1,t_1} ⊗ Z_{s_2,t_2})` (`piecesIntegral_one`,
`piecesIntegral_two`), almost surely in the limit (where `ν_{s₀}` is only almost surely locally
finite); the cut-offs converge by `compact_one`, `compact_two`, the tails are controlled by
`tail_one`, `tail_two`, the tightness is `tight_S`, and `fddTendsto_of_trunc` concludes.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.PiecesProof

open TruncationCutoff

/-- One piece as an integral over the product. -/
theorem piecesIntegral_one (μ : Measure Plane) [SFinite μ] (ζ : Measure (Plane × Plane))
    [SFinite ζ] {ς : ℝ} (hς : 0 ≤ ς) {g : Plane → ℝ} (hg : Continuous g) :
    piecesIntegral μ [(ς, ζ)] (fun x => ENNReal.ofReal (g x)) =
      ∫⁻ u, ENNReal.ofReal (hOne ς g u) ∂(μ.prod ζ) := by
  simp only [piecesIntegral, List.foldl_cons, List.foldl_nil]
  have hm : Measurable (fun x => ENNReal.ofReal (g x)) :=
    ENNReal.measurable_ofReal.comp hg.measurable
  rw [lintegral_one μ ς ζ hm]
  simp_rw [ofReal_hOne hς]

/-- Two pieces as an integral over the product. -/
theorem piecesIntegral_two (μ : Measure Plane) [SFinite μ] (ζ₁ ζ₂ : Measure (Plane × Plane))
    [SFinite ζ₁] [SFinite ζ₂] {ς₁ ς₂ : ℝ} (hς₁ : 0 ≤ ς₁) (hς₂ : 0 ≤ ς₂) {g : Plane → ℝ}
    (hg : Continuous g) :
    piecesIntegral μ [(ς₁, ζ₁), (ς₂, ζ₂)] (fun x => ENNReal.ofReal (g x)) =
      ∫⁻ u, ENNReal.ofReal (hTwo ς₁ ς₂ g u) ∂((μ.prod ζ₁).prod ζ₂) := by
  simp only [piecesIntegral, List.foldl_cons, List.foldl_nil]
  have hm : Measurable (fun x => ENNReal.ofReal (g x)) :=
    ENNReal.measurable_ofReal.comp hg.measurable
  rw [lintegral_two μ ς₁ ς₂ ζ₁ ζ₂ hm, ← lintegral_assoc3]
  simp_rw [ofReal_hTwo hς₁ hς₂]

variable {η : Mollifier} {S : StationarySequence η (unitLength η (thetaStar η))}
  {φ : ℕ → ℕ} {F : Set ℝ≥0} {s₀ : ℝ≥0} {J : Type} {Yk : ∀ k, J → S.Ω (φ k) → ℝ}
  {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω} {Y : J → Ω → ℝ}

theorem sFinite_kernels (k : ℕ) (s t : ℝ) (ω : S.Ω k) : SFinite (S.kernels k s t ω) := by
  unfold StationarySequence.kernels
  infer_instance

/-- The conclusion (iii) from the identification of `Γ_k`, `Γ` with `μ_k(h)`, `μ(h)`. -/
theorem three_of {V : Type*} [NormedAddCommGroup V] [ProperSpace V] [MeasurableSpace V]
    [BorelSpace V] (pcs : List (ℝ × ℝ × ℝ)) (g : C_c(Plane, ℝ))
    (μk : ∀ k, S.Ω (φ k) → Measure V) (μ : Ω → Measure V) {h : V → ℝ}
    (hk : ∀ k ω, piecesENN (fun t => S.measure (φ k) t) (S.kernels (φ k)) s₀ pcs g ω =
      ∫⁻ u, ENNReal.ofReal (h u) ∂(μk k ω))
    (hl : ∀ᵐ ω ∂P, piecesENN ν Z s₀ pcs g ω = ∫⁻ u, ENNReal.ofReal (h u) ∂(μ ω))
    (hmain : (∀ᵐ ω ∂P, ∫⁻ u, ENNReal.ofReal (h u) ∂(μ ω) < ⊤) ∧
      FddTendsto (fun k => S.P (φ k))
        (fun k => extend (fun ω => (∫⁻ u, ENNReal.ofReal (h u) ∂(μk k ω)).toReal) (Yk k)
          (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
        P (extend (fun ω => (∫⁻ u, ENNReal.ofReal (h u) ∂(μ ω)).toReal) Y (basicObsOn F ν Z))) :
    (∀ᵐ ω ∂P, piecesENN ν Z s₀ pcs g ω < ⊤) ∧
    FddTendsto (fun k => S.P (φ k))
      (fun k => Sum.elim (Sum.elim (fun (_ : Unit) =>
          piecesValue (fun t => S.measure (φ k) t) (S.kernels (φ k)) s₀ pcs g) (Yk k))
        (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
      P (Sum.elim (Sum.elim (fun (_ : Unit) => piecesValue ν Z s₀ pcs g) Y)
        (basicObsOn F ν Z)) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hmain.1, hl] with ω h1 h2
    rw [h2]
    exact h1
  · have hk' : ∀ k, piecesValue (fun t => S.measure (φ k) t) (S.kernels (φ k)) s₀ pcs g =
        fun ω => (∫⁻ u, ENNReal.ofReal (h u) ∂(μk k ω)).toReal := fun k =>
      funext fun ω => by rw [piecesValue, hk]
    simp only [hk']
    refine fddTendsto_congr_ae hmain.2 fun i => ?_
    rcases i with (i | j) | b
    · filter_upwards [hl] with ω hω
      change _ = (piecesENN ν Z s₀ pcs g ω).toReal
      rw [hω]
      rfl
    · exact ae_of_all _ fun ω => rfl
    · exact ae_of_all _ fun ω => rfl

/-- **Lemma 4.5(iii).** -/
theorem three (hS : IsSeq S) (hs₀ : s₀ ∈ F) (hZ : IsRandomFlow Z)
    (hconv : HypH S φ F Yk P ν Z Y) (g : C_c(Plane, ℝ)) (hg0 : ∀ x, 0 ≤ g x)
    {pcs : List (ℝ × ℝ × ℝ)} (hp : IsPieceList s₀ pcs) :
    (∀ᵐ ω ∂P, piecesENN ν Z s₀ pcs g ω < ⊤) ∧
    FddTendsto (fun k => S.P (φ k))
      (fun k => Sum.elim (Sum.elim (fun (_ : Unit) =>
          piecesValue (fun t => S.measure (φ k) t) (S.kernels (φ k)) s₀ pcs g) (Yk k))
        (basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))))
      P (Sum.elim (Sum.elim (fun (_ : Unit) => piecesValue ν Z s₀ pcs g) Y)
        (basicObsOn F ν Z)) := by
  have hp' := hp
  obtain ⟨hlen, hpos, hpw⟩ := hp
  have hpt : 0 < piecesTime pcs := by
    rcases hlen with h1 | h2
    · obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 h1
      obtain ⟨hς, -, hst⟩ := hpos p (by simp)
      simp only [piecesTime, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      linarith
    · obtain ⟨p, p', rfl⟩ := List.length_eq_two.1 h2
      obtain ⟨hς, -, hst⟩ := hpos p (by simp)
      obtain ⟨hς', -, hst'⟩ := hpos p' (by simp)
      simp only [piecesTime, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      linarith
  have htight0 : ∀ ε : ℝ≥0∞, 0 < ε → ∃ n : ℕ, ∀ k, S.P (φ k) {ω | (n : ℝ≥0∞) <
      piecesENN (fun t => S.measure (φ k) t) (S.kernels (φ k)) s₀ pcs g ω} ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := tight_S hS s₀ g hpt le_rfl hε
    exact ⟨N, fun k => hN N le_rfl (φ k) pcs hp' ⟨le_rfl, le_rfl⟩⟩
  rcases hlen with h1 | h2
  · obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 h1
    obtain ⟨hς, hs, hst⟩ := hpos p (by simp)
    have hk : ∀ k ω, piecesENN (fun t => S.measure (φ k) t) (S.kernels (φ k)) s₀ [p] g ω =
        ∫⁻ u, ENNReal.ofReal (hOne p.1 g u)
          ∂((S.measure (φ k) s₀ ω).prod (S.kernels (φ k) p.2.1 p.2.2 ω)) := by
      intro k ω
      have := locallyFinite_measure (S := S) (φ k) s₀ ω
      have := sFinite_kernels (S := S) (φ k) p.2.1 p.2.2 ω
      exact piecesIntegral_one _ _ hς.le g.continuous
    refine three_of [p] g _ (fun ω => (ν s₀ ω).prod (Z p.2.1 p.2.2 ω)) hk ?_ ?_
    · filter_upwards [ae_locallyFinite hS hs₀ hconv] with ω hω
      have := hZ.locallyFinite p.2.1 p.2.2 hst ω
      exact piecesIntegral_one _ _ hς.le g.continuous
    refine fddTendsto_of_trunc (fun k => Yk k)
      (fun k => basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))) Y
      (basicObsOn F ν Z) _ _ (continuous_hOne g.continuous) (hOne_nonneg hς.le hg0)
      (fun N => compact_one hS hs₀ hZ hconv hs hst _) (fun k => ?_) ?_ ?_ ?_ (fun k => ?_)
    · filter_upwards [ae_locallyFinite_kernelFlow η (S.white (φ k)).toIsWhiteNoise (S.eps_pos _)
        (S.v_pos _).le (eps_le_side hS _) hst] with ω hω
      have := locallyFinite_measure (S := S) (φ k) s₀ ω
      have : IsLocallyFiniteMeasure (S.kernels (φ k) p.2.1 p.2.2 ω) := hω
      infer_instance
    · filter_upwards [ae_locallyFinite hS hs₀ hconv] with ω hω
      have := hZ.locallyFinite p.2.1 p.2.2 hst ω
      infer_instance
    · exact fun δ hδ ε hε => (tail_one hS s₀ hς hs hst g hg0 hδ hε).imp
        fun N₀ h N hN k => h N hN (φ k)
    · intro ε hε
      obtain ⟨n, hn⟩ := htight0 ε hε
      exact ⟨n, fun k => by simpa only [hk] using hn k⟩
    · exact (measurable_lintegral_one hS (φ k) s₀ hst (ENNReal.measurable_ofReal.comp
        (continuous_hOne g.continuous).measurable)).ennreal_toReal.aemeasurable
  · obtain ⟨p, p', rfl⟩ := List.length_eq_two.1 h2
    obtain ⟨hς₁, hs₁, hst₁⟩ := hpos p (by simp)
    obtain ⟨hς₂, hs₂, hst₂⟩ := hpos p' (by simp)
    have hpq : p.2.2 ≤ p'.2.1 :=
      (List.pairwise_pair (R := fun p p' : ℝ × ℝ × ℝ => p.2.2 ≤ p'.2.1)).1 hpw
    have hk : ∀ k ω, piecesENN (fun t => S.measure (φ k) t) (S.kernels (φ k)) s₀ [p, p'] g ω =
        ∫⁻ u, ENNReal.ofReal (hTwo p.1 p'.1 g u)
          ∂(((S.measure (φ k) s₀ ω).prod (S.kernels (φ k) p.2.1 p.2.2 ω)).prod
            (S.kernels (φ k) p'.2.1 p'.2.2 ω)) := by
      intro k ω
      have := locallyFinite_measure (S := S) (φ k) s₀ ω
      have := sFinite_kernels (S := S) (φ k) p.2.1 p.2.2 ω
      have := sFinite_kernels (S := S) (φ k) p'.2.1 p'.2.2 ω
      exact piecesIntegral_two _ _ _ hς₁.le hς₂.le g.continuous
    refine three_of [p, p'] g _
      (fun ω => ((ν s₀ ω).prod (Z p.2.1 p.2.2 ω)).prod (Z p'.2.1 p'.2.2 ω)) hk ?_ ?_
    · filter_upwards [ae_locallyFinite hS hs₀ hconv] with ω hω
      have := hZ.locallyFinite p.2.1 p.2.2 hst₁ ω
      have := hZ.locallyFinite p'.2.1 p'.2.2 hst₂ ω
      exact piecesIntegral_two _ _ _ hς₁.le hς₂.le g.continuous
    refine fddTendsto_of_trunc (fun k => Yk k)
      (fun k => basicObsOn F (fun t => S.measure (φ k) t) (S.kernels (φ k))) Y
      (basicObsOn F ν Z) _ _ (continuous_hTwo g.continuous) (hTwo_nonneg hς₁.le hς₂.le hg0)
      (fun N => compact_two hS hs₀ hZ hconv hs₁ hst₁ hs₂ hst₂ _) (fun k => ?_) ?_ ?_ ?_
      (fun k => ?_)
    · have hwn := (S.white (φ k)).toIsWhiteNoise
      filter_upwards [ae_locallyFinite_kernelFlow η hwn (S.eps_pos _) (S.v_pos _).le
        (eps_le_side hS _) hst₁, ae_locallyFinite_kernelFlow η hwn (S.eps_pos _) (S.v_pos _).le
        (eps_le_side hS _) hst₂] with ω hω₁ hω₂
      have := locallyFinite_measure (S := S) (φ k) s₀ ω
      have : IsLocallyFiniteMeasure (S.kernels (φ k) p.2.1 p.2.2 ω) := hω₁
      have : IsLocallyFiniteMeasure (S.kernels (φ k) p'.2.1 p'.2.2 ω) := hω₂
      infer_instance
    · filter_upwards [ae_locallyFinite hS hs₀ hconv] with ω hω
      have := hZ.locallyFinite p.2.1 p.2.2 hst₁ ω
      have := hZ.locallyFinite p'.2.1 p'.2.2 hst₂ ω
      infer_instance
    · exact fun δ hδ ε hε => (tail_two hS s₀ hς₁ hς₂ hs₁ hst₁ hpq hst₂ g hg0 hδ hε).imp
        fun N₀ h N hN k => h N hN (φ k)
    · intro ε hε
      obtain ⟨n, hn⟩ := htight0 ε hε
      exact ⟨n, fun k => by simpa only [hk] using hn k⟩
    · exact (measurable_lintegral_two hS (φ k) s₀ hst₁ hst₂ (ENNReal.measurable_ofReal.comp
        (continuous_hTwo g.continuous).measurable)).ennreal_toReal.aemeasurable

end KPZ.SHF.PiecesProof
