module

public import SigmaModel.Proofs.FieldLimit.Coupling.PairedProfiles
public import SigmaModel.Proofs.FieldLimit.Coupling.CovarianceWindow
import all SigmaModel.Proofs.FieldLimit.Coupling.CovarianceWindow
public import SigmaModel.Proofs.FieldLimit.Coupling.NoiseShift
public import SigmaModel.Proofs.FieldLimit.Coupling.PairDifference
public import SigmaModel.Proofs.FieldLimit.Coupling.PastTail
import all SigmaModel.Proofs.FieldLimit.Coupling.HeatTime
import all SigmaModel.Proofs.Bg.Lattice.Heat.PlaneHeatPast
import all SigmaModel.Proofs.FieldLimit.Weights.Localization
import all SigmaModel.Proofs.FieldLimit.Coupling.LimitSamples

/-! # The stopped heat profiles and the Gaussian tail, L8208 and L8236. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace SigmaModel.FieldCouplingProof

noncomputable section

/-- A backward heat profile on the nonnegative window with its own release. -/
def stoppedHeatProfile (τ : ℝ) (f : E2 → ℝ) (z : ℝ × E2) : ℝ :=
  if z.1 ∈ Icc 0 τ then backwardProfile τ f z.1 z.2 else 0

theorem stoppedHeatProfile_memLp (τ : ℝ) (f : E2 → ℝ) (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) :
    MemLp (stoppedHeatProfile τ f) 2 volume := by
  have hmeas : AEStronglyMeasurable (stoppedHeatProfile τ f) (volume : Measure (ℝ × E2)) := by
    rw [Measure.volume_eq_prod]
    have he : stoppedHeatProfile τ f =
        (Prod.fst ⁻¹' Icc 0 τ).indicator (fun z : ℝ × E2 => planeHeat (τ - z.1) f z.2) := by
      funext z
      by_cases hz : z.1 ∈ Icc 0 τ
      · rw [stoppedHeatProfile, ite_eq_left hz,
          indicator_of_mem (show z ∈ Prod.fst ⁻¹' Icc 0 τ from hz)]
        rfl
      · rw [stoppedHeatProfile, ite_eq_right hz,
          indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Icc 0 τ from hz)]
    rw [he]
    exact (Bg.Heat.heat_joint hf (θ := fun u => τ - u) (by fun_prop)).indicator
      (measurable_fst measurableSet_Icc)
  apply (memLp_two_iff_integrable_sq hmeas).mpr
  rw [Measure.volume_eq_prod] at hmeas ⊢
  apply (integrable_prod_iff (hmeas.pow 2)).mpr
  obtain ⟨_, _, H⟩ := Bg.PlaneHeat.proof
  refine ⟨?_, ?_⟩
  · filter_upwards [] with t
    by_cases ht : t ∈ Icc 0 τ
    · have h := (H f hf).2.2.2.2 hf₂ (τ - t) (sub_nonneg.mpr ht.2)
      simpa [stoppedHeatProfile, ht, backwardProfile] using h.1.integrable_sq
    · simp [stoppedHeatProfile, ht]
  · have hbound (t : ℝ) : (∫ x, ‖stoppedHeatProfile τ f (t, x) ^ 2‖) ≤
        (Icc 0 τ).indicator (fun _ => Bg.planeL2 f ^ 2) t := by
      by_cases ht : t ∈ Icc 0 τ
      · have h := (H f hf).2.2.2.2 hf₂ (τ - t) (sub_nonneg.mpr ht.2)
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h.2 2
        unfold Bg.planeL2 at hsq ⊢
        rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
        simpa [stoppedHeatProfile, ht, backwardProfile, Real.norm_of_nonneg,
          sq_nonneg, sq_abs, Set.indicator_of_mem,
          Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] using hsq
      · simp [stoppedHeatProfile, ht]
    have hi : Integrable ((Icc 0 τ).indicator (fun _ => Bg.planeL2 f ^ 2)) :=
      (integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    apply hi.mono' ((hmeas.pow 2).norm.integral_prod_right')
    exact ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hbound t

/-- The slice L² norm of a stopped profile is bounded by its original
spatial L² norm. -/
theorem stoppedHeatProfile_square_le (τ : ℝ) (f : E2 → ℝ) (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) (t : ℝ) :
    (∫ x, stoppedHeatProfile τ f (t, x) ^ 2) ≤ ∫ x, f x ^ 2 := by
  by_cases ht : t ∈ Icc 0 τ
  · obtain ⟨_, _, H⟩ := Bg.PlaneHeat.proof
    have h := (H f hf).2.2.2.2 hf₂ (τ - t) (sub_nonneg.mpr ht.2)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h.2 2
    unfold Bg.planeL2 at hsq
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
    simpa [stoppedHeatProfile, ht, backwardProfile, sq_abs] using hsq
  · simp [stoppedHeatProfile, ht]
    exact integral_nonneg fun x => sq_nonneg (f x)

theorem window_stoppedHeatProfile_eq {τ T : ℝ} (hτ : τ ≤ T) (f : E2 → ℝ) :
    windowProfile (Icc 0 T) (stoppedHeatProfile τ f) = stoppedHeatProfile τ f := by
  ext z
  by_cases hz : z.1 ∈ Icc 0 T
  · unfold windowProfile
    exact Set.indicator_of_mem (show z ∈ Icc 0 T ×ˢ (univ : Set E2) from ⟨hz, mem_univ _⟩) _
  · have hn : z ∉ Icc 0 T ×ˢ (univ : Set E2) := fun h => hz h.1
    have hz' : z.1 ∉ Icc 0 τ := fun h => hz ⟨h.1, h.2.trans hτ⟩
    rw [windowProfile, Set.indicator_of_notMem hn, stoppedHeatProfile, ite_eq_right hz']

/-- Translating the paired stopped profiles back to the anchor time gives
the anchored kernel with the early tail removed. -/
theorem shifted_pair_kernel (h f : E2 → ℝ) {S t : ℝ} :
    (fun z : ℝ × E2 =>
      stoppedHeatProfile (S + t) f (S + z.1, z.2) -
        stoppedHeatProfile S ((∫ x, f x) • h) (S + z.1, z.2)) =
      (Prod.fst ⁻¹' Ici (-S)).indicator (limitKernel h t f) := by
  ext z
  have hheat (v : ℝ) (x : E2) :
      planeHeat v ((∫ y, f y) • h) x = (∫ y, f y) * planeHeat v h x := by
    unfold planeHeat
    split
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1
      ext y
      ring
    · rfl
  have ht₁ : S + z.1 ∈ Icc 0 (S + t) ↔ -S ≤ z.1 ∧ z.1 ≤ t := by
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have ht₂ : S + z.1 ∈ Icc 0 S ↔ -S ≤ z.1 ∧ z.1 ≤ 0 := by
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have he : S + t - (S + z.1) = t - z.1 := by ring
  have he' : S - (S + z.1) = -z.1 := by ring
  simp only [stoppedHeatProfile, backwardProfile, ht₁, ht₂, he, he', hheat]
  by_cases hs : -S ≤ z.1
  · rw [indicator_of_mem (show z ∈ Prod.fst ⁻¹' Ici (-S) from hs)]
    simp only [hs, true_and, limitKernel]
    by_cases ht : z.1 ≤ 0 <;> simp [ht]
  · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' Ici (-S) from hs)]
    simp [hs]

/-- The separately stopped Gaussian samples, after subtraction, are within
the distant-past error of the prescribed anchored samples. -/
theorem stoppedNoise_coupled_limit (n : ℕ) (h : E2 → ℝ) (hh : IsAnchorWeight h)
    (T ρ : ℝ) (hT : 0 ≤ T) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (E : Ω → Amb n)
      (W : (ℝ × E2 → ℝ) → Ω → Amb n), IsLimitData P E W →
      ∀ {J : ℕ} (f : Fin J → E2 → ℝ) (τ : Fin J → ℝ) (K S : ℝ),
        0 ≤ K → 1 ≤ S → (∀ i, τ i ∈ Icc 0 T) →
        (∀ i, MemLp (f i) 2 volume ∧ Integrable (f i) ∧
          eLpNorm (f i) 1 volume ≤ ENNReal.ofReal K ∧
          ∀ x, ρ < ‖x‖ → f i x = 0) →
        let a := fun i => stoppedHeatProfile (S + τ i) (f i)
        let b := fun i => stoppedHeatProfile S ((∫ x, f i x) • h)
        CoupledWithin (P.map fun o => (E o,
          pairDifference (packedProjectedNoise E W (pairedFamily a b) o)))
          (P.map fun o => (E o, fieldLimitSamples E W h f τ o))
          (Real.sqrt J * C * K / Real.sqrt S) := by
  obtain ⟨C₁, hC₁, H₁⟩ := field_limit_kernel_tail h hh T ρ hT hρ
  obtain ⟨C₂, hC₂, H₂⟩ := packedProjectedNoise_coupled n
  obtain ⟨_, _, Hp⟩ := FieldPast.proof h hh T ρ hT hρ
  refine ⟨C₂ * C₁, by positivity, ?_⟩
  intro Ω _ P _ E W hd J f τ K S hK hS hτ hf
  let a := fun i => stoppedHeatProfile (S + τ i) (f i)
  let b := fun i => stoppedHeatProfile S ((∫ x, f i x) • h)
  let g := fun i => limitKernel h (τ i) (f i)
  let g₀ := fun i => (Prod.fst ⁻¹' Ici (-S)).indicator (g i)
  have hhi : Integrable h := by
    by_contra hni
    have hz := integral_undef hni
    rw [hh.integral] at hz
    exact one_ne_zero hz
  have hh₂ : MemLp h 2 volume := by
    apply hh.smooth.continuous.memLp_of_hasCompactSupport
    exact FieldLocalization.compact_of_radius hh.support
  have ha (i : Fin J) : MemLp (a i) 2 volume :=
    stoppedHeatProfile_memLp _ _ (hf i).2.1 (hf i).1
  have hb (i : Fin J) : MemLp (b i) 2 volume :=
    stoppedHeatProfile_memLp _ _ (hhi.const_mul _) (hh₂.const_smul _)
  have hg (i : Fin J) : MemLp (g i) 2 volume :=
    (Hp (f i) (hf i).1 (hf i).2.2.2 (τ i) (hτ i)).1
  have hg₀ (i : Fin J) : MemLp (g₀ i) 2 volume := (hg i).indicator
    (measurable_fst measurableSet_Ici)
  have hpair := pairDifference_noise hd a b ha hb
  have hm : P.map (fun o => (E o, pairDifference
      (packedProjectedNoise E W (pairedFamily a b) o))) =
      P.map (fun o => (E o, packedProjectedNoise E W (fun i => a i - b i) o)) := by
    apply Measure.map_congr
    filter_upwards [hpair] with o ho
    rw [ho]
  have hshift := packed_noise_time_shift P E W hd (fun i => a i - b i)
    (fun i => (ha i).sub (hb i)) S
  have he : (fun (i : Fin J) (z : ℝ × E2) => (a i - b i) (S + z.1, z.2)) = g₀ := by
    funext i
    exact shifted_pair_kernel h (f i)
  rw [he] at hshift
  have htail (i : Fin J) : eLpNorm (g₀ i - g i) 2 volume ≤
      ENNReal.ofReal (C₁ * K / Real.sqrt S) := by
    have heq : g₀ i - g i = -((Prod.fst ⁻¹' Iio (-S)).indicator (g i)) := by
      funext z
      by_cases hz : -S ≤ z.1
      · have h : z ∈ Prod.fst ⁻¹' Ici (-S) := hz
        have h' : z ∉ Prod.fst ⁻¹' Iio (-S) := not_lt.mpr hz
        simp [g₀, h, h']
      · have h : z ∉ Prod.fst ⁻¹' Ici (-S) := hz
        have h' : z ∈ Prod.fst ⁻¹' Iio (-S) := lt_of_not_ge hz
        simp [g₀, h, h']
    rw [heq, eLpNorm_neg]
    exact H₁ (f i) K hK (hf i).1 (hf i).2.2.1 (hf i).2.2.2 (τ i) (hτ i) S hS
  have hcouple := H₂ P E W hd g₀ g (C₁ * K / Real.sqrt S) (by positivity) hg₀ hg htail
  change CoupledWithin (P.map fun o => (E o,
    pairDifference (packedProjectedNoise E W (pairedFamily a b) o))) _ _
  rw [hm, ← hshift]
  have hlim : packedProjectedNoise E W g = fieldLimitSamples E W h f τ := by
    funext o
    ext ij
    rfl
  rw [hlim] at hcouple
  convert hcouple using 1
  ring

end

end SigmaModel.FieldCouplingProof
