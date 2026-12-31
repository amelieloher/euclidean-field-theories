module

public import KPZ.Proofs.SHF.Stationary.Pieces.Tight
public import KPZ.Proofs.SHF.Stationary.Pieces.LocFin

/-!
# Lemma 4.5(iii): measurability of integrals against `ν^{(k)}_{s₀} ⊗ 𝒵^{(k)}`

`paper-shf/sections/04-stationary.tex:124-128`. The integrals of a measurable function against
`ν^{(k)}_{s₀} ⊗ 𝒵^{(k)}_{s,t}` and `ν^{(k)}_{s₀} ⊗ 𝒵^{(k)}_{s_1,t_1} ⊗ 𝒵^{(k)}_{s_2,t_2}` are
measurable in `ω` (`measurable_lintegral_one`, `measurable_lintegral_two`), and the Bochner
integrals of a compactly supported continuous function are almost everywhere measurable
(`aemeasurable_integral_one`, `aemeasurable_integral_two`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.PiecesProof


variable {η : Mollifier} {S : StationarySequence η (unitLength η (thetaStar η))}

theorem measurable_lintegral_one (hS : IsSeq S) (k : ℕ) (s₀ : ℝ≥0) {s t : ℝ} (hst : s < t)
    {Fn : Plane × (Plane × Plane) → ℝ≥0∞} (hF : Measurable Fn) :
    Measurable (fun ω => ∫⁻ u, Fn u ∂((S.measure k s₀ ω).prod (S.kernels k s t ω))) := by
  have hρ : Measurable (fun p : Plane × S.Ω k => dens (S.H k) s₀ p.1 p.2) :=
    measurable_density η (S.stationary k) s₀
  have hK : Measurable (fun u : (Plane × Plane) × S.Ω k =>
      pieceK η (S.eps k) (S.v k) (S.ξ k) s t u.1 u.2) :=
    measurable_kernel η (S.white k).toIsWhiteNoise (S.eps_pos k) (S.v_pos k).le
      (eps_le_side hS k) hst
  have h (ω : S.Ω k) : (S.measure k s₀ ω).prod (S.kernels k s t ω) =
      ((volume : Measure Plane).withDensity fun x => dens (S.H k) s₀ x ω).prod
        ((volume : Measure (Plane × Plane)).withDensity
          fun w => pieceK η (S.eps k) (S.v k) (S.ξ k) s t w ω) := by
    rw [measure_eq, heightMeasure_eq, StationarySequence.kernels, kernelFlow_eq]
  simp_rw [h]
  exact measurable_rep _ _ hρ hK hF

theorem measurable_lintegral_two (hS : IsSeq S) (k : ℕ) (s₀ : ℝ≥0) {s₁ t₁ s₂ t₂ : ℝ}
    (hst₁ : s₁ < t₁) (hst₂ : s₂ < t₂)
    {Fn : (Plane × (Plane × Plane)) × (Plane × Plane) → ℝ≥0∞} (hF : Measurable Fn) :
    Measurable (fun ω => ∫⁻ u, Fn u ∂(((S.measure k s₀ ω).prod (S.kernels k s₁ t₁ ω)).prod
      (S.kernels k s₂ t₂ ω))) := by
  have hρ : Measurable (fun p : Plane × S.Ω k => dens (S.H k) s₀ p.1 p.2) :=
    measurable_density η (S.stationary k) s₀
  have hK1 : Measurable (fun u : (Plane × Plane) × S.Ω k =>
      pieceK η (S.eps k) (S.v k) (S.ξ k) s₁ t₁ u.1 u.2) :=
    measurable_kernel η (S.white k).toIsWhiteNoise (S.eps_pos k) (S.v_pos k).le
      (eps_le_side hS k) hst₁
  have hK2 : Measurable (fun u : (Plane × Plane) × S.Ω k =>
      pieceK η (S.eps k) (S.v k) (S.ξ k) s₂ t₂ u.1 u.2) :=
    measurable_kernel η (S.white k).toIsWhiteNoise (S.eps_pos k) (S.v_pos k).le
      (eps_le_side hS k) hst₂
  have hρ1 : Measurable (fun p : (Plane × (Plane × Plane)) × S.Ω k =>
      dens (S.H k) s₀ p.1.1 p.2 * pieceK η (S.eps k) (S.v k) (S.ξ k) s₁ t₁ p.1.2 p.2) :=
    (comp_fst_helper hρ).mul (comp_snd_helper hK1)
  have : SigmaFinite (volume : Measure (Plane × Plane)) := inferInstance
  have : SFinite ((volume : Measure Plane).prod (volume : Measure (Plane × Plane))) :=
    inferInstance
  have h (ω : S.Ω k) : ((S.measure k s₀ ω).prod (S.kernels k s₁ t₁ ω)).prod
      (S.kernels k s₂ t₂ ω) =
      (((volume : Measure Plane).prod (volume : Measure (Plane × Plane))).withDensity
          fun x => dens (S.H k) s₀ x.1 ω * pieceK η (S.eps k) (S.v k) (S.ξ k) s₁ t₁ x.2 ω).prod
        ((volume : Measure (Plane × Plane)).withDensity
          fun w => pieceK η (S.eps k) (S.v k) (S.ξ k) s₂ t₂ w ω) := by
    have hm0 : Measurable (fun x => dens (S.H k) s₀ x ω) := section_helper hρ ω
    have hm1 : Measurable (fun z => pieceK η (S.eps k) (S.v k) (S.ξ k) s₁ t₁ z ω) :=
      section_helper hK1 ω
    rw [measure_eq, heightMeasure_eq, StationarySequence.kernels, kernelFlow_eq, kernelFlow_eq,
      prod_withDensity hm0 hm1]
  simp_rw [h]
  exact measurable_rep _ _ hρ1 hK2 hF

/-- The Bochner integral of `H` agrees with `(∫ H⁺)ʳ - (∫ H⁻)ʳ` almost surely, once the
measures are almost surely locally finite. -/
theorem aemeasurable_integral_of {V Ω₀ : Type*} [MeasurableSpace V] [MeasurableSpace Ω₀]
    {Q : Measure Ω₀} {μ : Ω₀ → Measure V} (f : V → ℝ)
    (hint : ∀ᵐ ω ∂Q, Integrable f (μ ω))
    (h1 : Measurable (fun ω => ∫⁻ u, ENNReal.ofReal (f u) ∂(μ ω)))
    (h2 : Measurable (fun ω => ∫⁻ u, ENNReal.ofReal (-f u) ∂(μ ω))) :
    AEMeasurable (fun ω => ∫ u, f u ∂(μ ω)) Q := by
  refine (h1.ennreal_toReal.sub h2.ennreal_toReal).aemeasurable.congr ?_
  filter_upwards [hint] with ω hω
  exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω).symm

/-- The integral of a compactly supported continuous function against
`ν^{(k)}_{s₀} ⊗ 𝒵^{(k)}_{s,t}` is almost everywhere measurable. -/
theorem aemeasurable_integral_one (hS : IsSeq S) (k : ℕ) (s₀ : ℝ≥0) {s t : ℝ} (hst : s < t)
    (H : C_c(Plane × (Plane × Plane), ℝ)) :
    AEMeasurable (fun ω => ∫ u, H u ∂((S.measure k s₀ ω).prod (S.kernels k s t ω))) (S.P k) := by
  have hm := H.continuous.measurable
  refine aemeasurable_integral_of H ?_ (measurable_lintegral_one hS k s₀ hst
    hm.ennreal_ofReal) (measurable_lintegral_one hS k s₀ hst hm.neg.ennreal_ofReal)
  filter_upwards [ae_locallyFinite_kernelFlow η (S.white k).toIsWhiteNoise (S.eps_pos k)
    (S.v_pos k).le (eps_le_side hS k) hst] with ω hω
  have := locallyFinite_measure (S := S) k s₀ ω
  have : IsLocallyFiniteMeasure (S.kernels k s t ω) := hω
  exact H.continuous.integrable_of_hasCompactSupport H.hasCompactSupport

/-- The integral of a compactly supported continuous function against
`ν^{(k)}_{s₀} ⊗ 𝒵^{(k)}_{s_1,t_1} ⊗ 𝒵^{(k)}_{s_2,t_2}` is almost everywhere measurable. -/
theorem aemeasurable_integral_two (hS : IsSeq S) (k : ℕ) (s₀ : ℝ≥0) {s₁ t₁ s₂ t₂ : ℝ}
    (hst₁ : s₁ < t₁) (hst₂ : s₂ < t₂) (H : C_c((Plane × (Plane × Plane)) × (Plane × Plane), ℝ)) :
    AEMeasurable (fun ω => ∫ u, H u ∂(((S.measure k s₀ ω).prod (S.kernels k s₁ t₁ ω)).prod
      (S.kernels k s₂ t₂ ω))) (S.P k) := by
  have hm := H.continuous.measurable
  refine aemeasurable_integral_of H ?_ (measurable_lintegral_two hS k s₀ hst₁ hst₂
    hm.ennreal_ofReal) (measurable_lintegral_two hS k s₀ hst₁ hst₂ hm.neg.ennreal_ofReal)
  have hwn := (S.white k).toIsWhiteNoise
  filter_upwards [ae_locallyFinite_kernelFlow η hwn (S.eps_pos k) (S.v_pos k).le
    (eps_le_side hS k) hst₁, ae_locallyFinite_kernelFlow η hwn (S.eps_pos k) (S.v_pos k).le
    (eps_le_side hS k) hst₂] with ω hω₁ hω₂
  have := locallyFinite_measure (S := S) k s₀ ω
  have : IsLocallyFiniteMeasure (S.kernels k s₁ t₁ ω) := hω₁
  have : IsLocallyFiniteMeasure (S.kernels k s₂ t₂ ω) := hω₂
  exact H.continuous.integrable_of_hasCompactSupport H.hasCompactSupport

end KPZ.SHF.PiecesProof
