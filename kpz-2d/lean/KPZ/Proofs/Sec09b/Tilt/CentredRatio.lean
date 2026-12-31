module

public import KPZ.Proofs.Sec09b.Tilt.Removal
import KPZ.Proofs.Sec09b.Tilt.Normalizer
import KPZ.Proofs.Sec09b.OneInterval.Weights
import KPZ.Proofs.Sec08.RemovalChange.Weights
import KPZ.Proofs.Sec08.Rough.Height
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Measurability.Bridge
import KPZ.Proofs.Foundations.TwoEnded
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The centred change under the two removals

The free mass is determined by the exterior noise. It cancels under the slab
effect in the proof of Lemma 9.20, leaving the change in the log mass.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.TiltProof

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : NoiseSpace ⊤ → Ω → ℝ} {η : Mollifier} {d v a b t : ℝ}

private theorem free_log_version (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (ht : 0 < t) :
    ∃ G : Ω → ℝ, Measurable[offSlabSigma ξ a b] G ∧
      logMass η d v ξ t (intervalFreeSet t a b) =ᵐ[P] G := by
  let I := intervalFreeSet t a b
  have hI : MeasurableSet I :=
    (OneIntervalProof.measurableEndsRemoved t a b).diff measurableSet_Icc
  have hR : I ∩ Icc 0 t ⊆ (Icc a b)ᶜ := fun _ h => h.1.2
  obtain ⟨W, hW, _, heq⟩ := Removal.slab_version hξ η hd hv le_top ht hI hR fixedEnds
  have hR' : (Icc a b)ᶜ ×ˢ (univ : Set Plane) = (timeSlab a b)ᶜ := by
    ext q
    simp [timeSlab]
  rw [hR'] at hW
  have hν (ω : Ω) : (bridgeKernel 0 t ∘ₖ fixedEnds) ω = bridge 0 t 0 0 := by
    ext S hS
    rw [Kernel.comp_apply' _ _ _ hS, Kernel.const_apply, lintegral_dirac,
      Foundations.Measurability.bridgeKernel_apply]
  refine ⟨fun ω => Real.log ((∫⁻ X, W (X, ω) ∂bridge 0 t 0 0).toReal), ?_, ?_⟩
  · let : MeasurableSpace Ω := offSlabSigma ξ a b
    exact (ENNReal.measurable_toReal.comp hW.lintegral_prod_left').log
  · filter_upwards [heq] with ω hω
    rw [hν] at hω
    change Real.log (mass η d v ξ I 0 t fixedEnds ω).toReal = _
    rw [mass, Kernel.const_apply, lintegral_dirac, lintegral_congr_ae (Filter.EventuallyEq.symm hω)]

private theorem centred_transfer (hξ : IsRegularWhiteNoise ⊤ ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) {s γ : ℝ} (hs : 4 ≤ s) {n j : ℕ} (hj : j < n)
    {p : ℝ} (hp : 1 ≤ p) :
    let t : ℝ := n * s
    let a : ℝ := j * s
    let b : ℝ := (j + 1) * s
    let F := twoEndedHeight η d v ξ 0 t 0 0
    let V := intervalTilt η d v ξ γ t a b
    let D := F - logMass η d v ξ t (endsRemovedSet t a b)
    MemLp V (ENNReal.ofReal p) P → MemLp D (ENNReal.ofReal p) P →
      eLpNorm (slabEffect P ξ a b F - slabEffect P ξ a b V) (ENNReal.ofReal p) P ≤
        2 * eLpNorm D (ENNReal.ofReal p) P := by
  intro t a b F V D hV hD
  have hs₀ : 0 < s := by linarith
  have ht : 4 ≤ t := hs.trans (le_mul_of_one_le_left hs₀.le (by exact_mod_cast Nat.one_le_of_lt hj))
  have hpn : 1 ≤ ENNReal.ofReal p := by simpa using hp
  have hF := Foundations.twoEndedIntegrable η d v ⊤ hd hv le_top Ω P ξ hξ.toIsWhiteNoise
    0 t (by linarith) 0 0 (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hH : offSlabSigma ξ a b ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  let Q := F - V - D
  have hiF : Integrable F P := hF.integrable hpn
  have hiV : Integrable V P := hV.integrable hpn
  have hiD : Integrable D P := hD.integrable hpn
  have hiQ : Integrable Q P := (hiF.sub hiV).sub hiD
  obtain ⟨G, hG, heq⟩ := free_log_version (η := η) (a := a) (b := b) hξ hd hv (by linarith : 0 < t)
  have hQ : Q =ᵐ[P] fun ω => G ω + γ * s := by
    filter_upwards [heq, restored_log_mass (η := η) hξ hd hv hs (γ := γ) hj] with ω hω hrest
    change F ω - V ω - (F ω - logMass η d v ξ t (endsRemovedSet t a b) ω) = _
    have hVω := hrest.2.2
    change intervalTilt η d v ξ γ t a b ω =
      logMass η d v ξ t (endsRemovedSet t a b) ω -
      logMass η d v ξ t (intervalFreeSet t a b) ω - γ * s at hVω
    change logMass η d v ξ t (intervalFreeSet t a b) ω = G ω at hω
    change V ω = _ at hVω
    rw [hVω, hω]
    ring
  have hQint : P[Q | offSlabSigma ξ a b] =ᵐ[P] Q := by
    refine condExp_of_aestronglyMeasurable' hH ?_ hiQ
    exact (hG.add_const (γ * s)).stronglyMeasurable.aestronglyMeasurable.congr hQ.symm
  have hel : (slabEffect P ξ a b F - slabEffect P ξ a b V) =ᵐ[P] D - P[D | offSlabSigma ξ a b] := by
    filter_upwards [condExp_sub hiF hiV (offSlabSigma ξ a b), condExp_sub (hiF.sub hiV) hiD (offSlabSigma ξ a b), hQint]
      with ω h₁ h₂ h₃
    change F ω - P[F | offSlabSigma ξ a b] ω - (V ω - P[V | offSlabSigma ξ a b] ω) = D ω - P[D | offSlabSigma ξ a b] ω
    change P[F - V | offSlabSigma ξ a b] ω = P[F | offSlabSigma ξ a b] ω - P[V | offSlabSigma ξ a b] ω at h₁
    change P[Q | offSlabSigma ξ a b] ω = P[F - V | offSlabSigma ξ a b] ω - P[D | offSlabSigma ξ a b] ω at h₂
    change P[Q | offSlabSigma ξ a b] ω = F ω - V ω - D ω at h₃
    linarith only [h₁, h₂, h₃]
  rw [eLpNorm_congr_ae hel, two_mul]
  exact (eLpNorm_sub_le hpn).trans (add_le_add_right (eLpNorm_condExp_le_eLpNorm D hpn) _)

public theorem centred_interval_bound (η : Mollifier) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ K : ℝ → ℝ, (∀ p, 0 ≤ K p) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : NoiseSpace ⊤ → Ω → ℝ), IsRegularWhiteNoise ⊤ ξ P →
    ∀ d v : ℝ, Window C₀ d v → ∀ s : ℝ, 4 ≤ s → ∀ n j : ℕ, j < n →
    ∀ γ p : ℝ, 1 ≤ p →
      let t : ℝ := n * s
      let a : ℝ := j * s
      let b : ℝ := (j + 1) * s
      let F := twoEndedHeight η d v ξ 0 t 0 0
      let V := intervalTilt η d v ξ γ t a b
      MemLp V (ENNReal.ofReal p) P →
      eLpNorm (slabEffect P ξ a b F - slabEffect P ξ a b V) (ENNReal.ofReal p) P ≤
        ENNReal.ofReal (K p) := by
  obtain ⟨B, hB, hratio⟩ := log_ratio_bound η C₀ hC₀
  refine ⟨fun p => 4 * (max p 1 * B ^ (1 / p)), fun _ => by positivity, ?_⟩
  intro Ω _ P _ ξ hξ d v hw s hs n j hj γ p hp t a b F V hV
  let I := Icc 1 (t - 1)
  let E := endsRemovedSet t a b
  let U := p * B ^ (1 / p)
  let D := F - logMass η d v ξ t E
  let D' := logMass η d v ξ t I - logMass η d v ξ t E
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hpn : 1 ≤ ENNReal.ofReal p := by simpa using hp
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have ht : 4 ≤ t := hs.trans (le_mul_of_one_le_left (by linarith : 0 ≤ s)
    (by exact_mod_cast Nat.one_le_of_lt hj))
  have hD : D =ᵐ[P] D' := by
    have hh := Rough.height_ae_eq_log_mass (η := η) hw.d_pos hw.v_pos.le le_top
      hξ.toIsWhiteNoise (by linarith : 0 + 2 ≤ t) 0 0
    filter_upwards [hh] with ω hω
    have hf : F ω = logMass η d v ξ t I ω := by simpa only [zero_add] using hω
    change F ω - logMass η d v ξ t E ω = logMass η d v ξ t I ω - logMass η d v ξ t E ω
    rw [hf]
  have hb : eLpNorm D' (ENNReal.ofReal p) P ≤ ENNReal.ofReal (2 * U) := by
    by_cases hn : 2 ≤ n
    · obtain ⟨r, hr, _, hrr⟩ := partition_removal_windows hs hj hn
      let J (i : Fin 2) := middleHalf (r i - 2) (r i + 2)
      let I' := I \ J 0
      have hI' : MeasurableSet I' := measurableSet_Icc.diff measurableSet_Icc
      have hIb : Bornology.IsBounded I := Metric.isBounded_Icc _ _
      have hI'b : Bornology.IsBounded I' := hIb.subset sdiff_subset
      have he : E = I' \ J 1 := by
        change endsRemovedSet t a b = I' \ J 1
        rw [endsRemoved_eq_windows r hrr]
        change I \ (⋃ i, J i) = (I \ J 0) \ J 1
        have hJ : (⋃ i, J i) = J 0 ∪ J 1 := by
          ext u
          rw [mem_iUnion, mem_union]
          constructor
          · rintro ⟨i, hi⟩
            fin_cases i
            · exact Or.inl hi
            · exact Or.inr hi
          · rintro (h | h)
            · exact ⟨0, h⟩
            · exact ⟨1, h⟩
        rw [hJ, sdiff_sdiff]
      have h₀ := (hratio Ω P ξ hξ d v hw t (by linarith) I measurableSet_Icc hIb
        (r 0) (hr 0).1 (hr 0).2 p hp).2
      have h₁ := (hratio Ω P ξ hξ d v hw t (by linarith) I' hI' hI'b
        (r 1) (hr 1).1 (hr 1).2 p hp).2
      have hsplit : D' = (logMass η d v ξ t I - logMass η d v ξ t I') +
          (logMass η d v ξ t I' - logMass η d v ξ t (I' \ J 1)) := by
        dsimp only [D']
        rw [he]
        abel
      rw [hsplit]
      exact (eLpNorm_add_le hpn).trans (by
        rw [two_mul, ENNReal.ofReal_add hU hU]
        exact add_le_add h₀ h₁)
    · have hn' : n = 1 := by omega
      have hj' : j = 0 := by omega
      have he : E = I := by
        have ha : a = 0 := by simp [a, hj']
        have hbt : b = t := by simp [b, t, hn', hj']
        unfold E
        rw [ha, hbt, endsRemoved_boundary]
      simp only [D', he, sub_self, eLpNorm_zero, zero_le]
  have hb' : eLpNorm D (ENNReal.ofReal p) P ≤ ENNReal.ofReal (2 * U) :=
    (eLpNorm_congr_ae hD).trans_le hb
  have hmD : MemLp D (ENNReal.ofReal p) P := hb'.trans_lt ENNReal.ofReal_lt_top
  refine (centred_transfer hξ hw.d_pos hw.v_pos.le hs hj hp hV hmD).trans ?_
  change 2 * eLpNorm D (ENNReal.ofReal p) P ≤ ENNReal.ofReal (4 * (max p 1 * B ^ (1 / p)))
  rw [max_eq_left hp, show 4 * (p * B ^ (1 / p)) = 2 * (2 * U) by dsimp [U]; ring,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact mul_le_mul_right hb' _

end KPZ.TiltProof
