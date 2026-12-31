module

public import Phi44.Proofs.S1314.Cubic.CenteredGrid

/-!
# Centered quadrature with vanishing mass

Uniform continuity on the compact parameter and angular domains
allows the mass to be set to zero in the limiting integral.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44.Proofs

@[expose] public def cubicUnitCube : Set (Fin 8 → ℝ) :=
  Set.univ.pi (fun _ : Fin 8 => Set.Ico (0 : ℝ) 1)

@[expose] public noncomputable def cubicAngularChart (x : Fin 8 → ℝ) :
    (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
  cubicMomentumPair (fun i => 1 / 2 - x i)

private theorem unitCube_closed : cubicUnitCube ⊆ Set.Icc (fun _ => 0) (fun _ => 1) :=
  fun _ hx => ⟨fun i => (hx i (mem_univ i)).1, fun i => (hx i (mem_univ i)).2.le⟩

private theorem angular_chart_continuous : Continuous cubicAngularChart := by
  unfold cubicAngularChart cubicMomentumPair
  fun_prop

public theorem cubic_unitCube_measurable : MeasurableSet cubicUnitCube :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

public theorem cubic_unitCube_volume : volume cubicUnitCube = 1 := by
  rw [cubicUnitCube, volume_pi_pi]
  simp only [Real.volume_Ico, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]

/-- A continuous angular function is integrable on the normalized
fundamental cube. -/
public theorem cubic_unitCube_integrable {F : ((Fin 4 → ℝ) × (Fin 4 → ℝ)) → ℝ} (hF : Continuous F) :
    IntegrableOn (F ∘ cubicAngularChart) cubicUnitCube volume :=
  ((hF.comp angular_chart_continuous).continuousOn.integrableOn_compact
    (isCompact_Icc : IsCompact (Set.Icc (fun _ : Fin 8 => (0 : ℝ)) (fun _ => 1)))).mono_set unitCube_closed

/-- For continuous regularized integrands the Riemann sum converges
uniformly on compact parameter sets as the mass vanishes. -/
public theorem cubic_centered_grid_massless {P : Type*} [PseudoMetricSpace P]
    {s : Set P} (hs : IsCompact s) (F : (P × ℝ) × ((Fin 4 → ℝ) × (Fin 4 → ℝ)) → ℝ)
    (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∃ t₀ > (0 : ℝ), ∀ N ≥ N₀, ∀ [NeZero N], Even N →
      ∀ p ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ t₀ →
      |(∑ k : TorusSite N, ∑ l : TorusSite N, F ((p, t), cubicCenteredMomentum k, cubicCenteredMomentum l)) /
          (N : ℝ) ^ 8 - ∫ x in cubicUnitCube, F ((p, 0), cubicAngularChart x)| ≤ ε := by
  let K := Set.Icc (fun _ : Fin 8 => (0 : ℝ)) (fun _ => 1)
  let A (z : (P × ℝ) × (Fin 8 → ℝ)) := F (z.1, cubicAngularChart z.2)
  have hA : Continuous A := hF.comp (continuous_fst.prodMk (angular_chart_continuous.comp continuous_snd))
  let C := s ×ˢ Icc (0 : ℝ) 1
  have hC : IsCompact C := hs.prod isCompact_Icc
  obtain ⟨N₀, hN₀⟩ := cubic_centered_grid_uniform hC F hF (show 0 < ε / 2 by positivity)
  obtain ⟨δ, hδ, hUnif⟩ := Metric.uniformContinuousOn_iff.mp
    ((hC.prod (isCompact_Icc : IsCompact K)).uniformContinuousOn_of_continuous hA.continuousOn)
      (ε / 2) (by positivity)
  refine ⟨N₀, δ / 2, by positivity, ?_⟩
  intro N hN _ hEven p hp t ht htd
  have hgrid := hN₀ N hN hEven (p, t) ⟨hp, ht⟩
  let I (r : ℝ) := ∫ x in cubicUnitCube, A ((p, r), x)
  have hInt (r : ℝ) : IntegrableOn (fun x => A ((p, r), x)) cubicUnitCube volume :=
    cubic_unitCube_integrable (hF.comp (continuous_const.prodMk continuous_id))
  have hclose : |I t - I 0| ≤ ε / 2 := by
    unfold I
    rw [← integral_sub (hInt t) (hInt 0), ← Real.norm_eq_abs]
    have : IsFiniteMeasure (volume.restrict cubicUnitCube) :=
      ⟨by rw [Measure.restrict_apply_univ, cubic_unitCube_volume]; exact ENNReal.one_lt_top⟩
    have hex : ∀ᵐ x ∂volume.restrict cubicUnitCube, ‖A ((p, t), x) - A ((p, 0), x)‖ ≤ ε / 2 := by
      filter_upwards [ae_restrict_mem cubic_unitCube_measurable] with x hx
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      refine (hUnif ((p, t), x) ⟨⟨hp, ht⟩, unitCube_closed hx⟩
        ((p, 0), x) ⟨⟨hp, le_rfl, zero_le_one⟩, unitCube_closed hx⟩ ?_).le
      rw [Prod.dist_eq, dist_self x, max_eq_left dist_nonneg, Prod.dist_eq, dist_self p,
        max_eq_right dist_nonneg, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact htd.trans_lt (by linarith only [hδ])
    have h := norm_integral_le_of_norm_le_const hex
    rwa [measureReal_def, Measure.restrict_apply_univ, cubic_unitCube_volume, ENNReal.toReal_one, mul_one] at h
  exact ((abs_sub_le _ (I t) (I 0)).trans (add_le_add hgrid.le hclose)).trans_eq (add_halves ε)

end Phi44.Proofs
