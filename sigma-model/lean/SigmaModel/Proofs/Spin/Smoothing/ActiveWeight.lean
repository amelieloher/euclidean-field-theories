module

public import SigmaModel.Proofs.Spin.Smoothing.Freeze
public import SigmaModel.Proofs.Spin.Smoothing.Weighted

/-!
# Transfer on a finite active window for SpinActionSmoothing

The density multiplier in L3282 is applied to the average on the active
window and then integrated over the remaining spins.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace SigmaModel.SpinSmoothing

open Bg

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

@[expose] noncomputable def activeAverage (S : Finset ι) (ε : ℝ)
    (f : Config ι n → ℝ) (q : Config ι n) : ℝ :=
  zonalAverage ε (fun v => f (fillConfig S q v)) (fun x : S => q x.1)

private def join (S : Finset ι) (z : Config {x // x ∉ S} n × Config S n) :
    Config ι n := fun x => if hx : x ∈ S then z.2 ⟨x, hx⟩ else z.1 ⟨x, hx⟩

omit [Fintype ι] in
private theorem continuous_join (S : Finset ι) : Continuous (join S (n := n)) := by
  apply continuous_pi
  intro x
  by_cases hx : x ∈ S
  · simp only [join, dite_eq_left hx]
    change Continuous ((fun v : Config S n => v ⟨x, hx⟩) ∘ Prod.snd)
    exact (continuous_apply (⟨x, hx⟩ : S)).comp continuous_snd
  · simp only [join, dite_eq_right hx]
    change Continuous ((fun v : Config {x // x ∉ S} n => v ⟨x, hx⟩) ∘ Prod.fst)
    exact (continuous_apply (⟨x, hx⟩ : {x // x ∉ S})).comp continuous_fst

private def split (S : Finset ι) :
    Config ι n ≃ᵐ Config {x // x ∉ S} n × Config S n :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Sph n) (fun x => x ∈ S)).trans
    (MeasurableEquiv.prodComm)

omit [Fintype ι] in
private theorem split_apply (S : Finset ι) (q : Config ι n) :
    split S q = (fun x => q x.1, fun x => q x.1) := by
  simp only [split, MeasurableEquiv.trans_apply, MeasurableEquiv.piEquivPiSubtypeProd_apply]
  rfl

omit [Fintype ι] in
private theorem join_split (S : Finset ι) (q : Config ι n) :
    join S (split S q) = q := by
  funext x
  by_cases hx : x ∈ S <;> simp [join, split_apply, hx]

omit [Fintype ι] in
private theorem join_fill (S : Finset ι) (q : Config ι n) (v : Config S n) :
    join S ((split S q).1, v) = fillConfig S q v := by
  funext x
  by_cases hx : x ∈ S <;> simp [join, split_apply, fillConfig, hx]

theorem continuous_activeAverage (hn : 0 < n) (S : Finset ι) (ε : ℝ)
    {f : Config ι n → ℝ} (hf : Continuous f) : Continuous (activeAverage S ε f) := by
  have h := continuous_zonal_slices (ε := ε) hn (hf.comp (continuous_join S))
  have hsplit : Continuous (split S (n := n)) := by
    rw [show (⇑(split S (n := n))) = (fun q => (fun x => q x.1, fun x => q x.1)) from
      funext (split_apply S)]

    exact (continuous_pi fun x => continuous_apply x.1).prodMk
      (continuous_pi fun x => continuous_apply x.1)
  have he :
      activeAverage S ε f = (fun z : Config {x // x ∉ S} n × Config S n =>
        zonalAverage ε (fun v => f (join S (z.1, v))) z.2) ∘ split S := by
    funext p
    change zonalAverage ε (fun v => f (fillConfig S p v)) _ = zonalAverage ε _ _
    simp_rw [join_fill, split_apply]
  rw [he]
  exact h.comp hsplit

theorem weighted_activeAverage (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
        (ε p K : ℝ) (u f : Config ι n → ℝ),
        0 < ε → ε ≤ 1 / 2 → 1 ≤ p → 1 ≤ K → Continuous u → Continuous f →
        (∀ z, 0 ≤ u z) →
        (∀ q v : Config ι n, (∀ x ∉ S, q x = v x) →
          (∀ x ∈ S, dist (q x) (v x) ≤ 2 * ε) → u q ≤ K * u v) →
        (∫ q, u q * ‖activeAverage S ε f q‖ ^ p ∂productUnif ι n) ≤
          C ^ p * K * ∫ q, u q * ‖f q‖ ^ p ∂productUnif ι n := by
  obtain ⟨C, hC, hweighted⟩ := weighted_zonal_slices n hn
  refine ⟨C, hC, ?_⟩
  intro ι _ _ S ε p K u f hε hε' hp hK hu hf hu₀ hr
  let μ := productUnif {x // x ∉ S} n
  let ν := productUnif S n
  have : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif hn
  have : IsFiniteMeasure μ := by unfold μ productUnif; infer_instance
  have : IsFiniteMeasure ν := by unfold ν productUnif; infer_instance
  have hsplit : MeasurePreserving (split S) (productUnif ι n) (μ.prod ν) := by
    have he := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => sphUnif n)
      (fun x => x ∈ S)
    have he' : MeasurePreserving
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Sph n) (fun x => x ∈ S))
        (productUnif ι n) (ν.prod μ) := by
      unfold ν μ productUnif
      convert he using 1
      congr 2
      exact Subsingleton.elim _ _
    exact (Measure.measurePreserving_swap (μ := ν) (ν := μ)).comp he'
  have h := hweighted μ ε p K (u ∘ join S) (f ∘ join S) hε hε' hp hK
    (hu.comp (continuous_join S)) (hf.comp (continuous_join S)) (fun z => hu₀ _)
    (fun a q v hd => hr (join S (a, q)) (join S (a, v))
      (fun x hx => by simp only [join, dite_eq_right hx])
      (fun x hx => by simpa only [join, dite_eq_left hx] using hd ⟨x, hx⟩))
  change (∫ z, (u ∘ join S) z *
      ‖zonalAverage ε (fun v => (f ∘ join S) (z.1, v)) z.2‖ ^ p ∂μ.prod ν) ≤
        C ^ p * K * ∫ z, (u ∘ join S) z * ‖(f ∘ join S) z‖ ^ p ∂μ.prod ν at h
  rw [← hsplit.integral_comp', ← hsplit.integral_comp'] at h
  simp only [Function.comp_apply, join_split, join_fill] at h
  simpa only [split_apply, activeAverage] using h

theorem weighted_activeAverage_norm (n : ℕ) (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
        (ε K : ℝ) (p : ℝ≥0) (u f : Config ι n → ℝ),
        0 < ε → ε ≤ 1 / 2 → 1 ≤ p → 1 ≤ K → Continuous u → Continuous f →
        (∀ z, 0 ≤ u z) →
        (∀ q v : Config ι n, (∀ x ∉ S, q x = v x) →
          (∀ x ∈ S, dist (q x) (v x) ≤ 2 * ε) → u q ≤ K * u v) →
        let μ := (productUnif ι n).withDensity (fun q => ENNReal.ofReal (u q))
        eLpNorm (activeAverage S ε f) (p : ℝ≥0∞) μ ≤
          ENNReal.ofReal (C * K) * eLpNorm f (p : ℝ≥0∞) μ := by
  obtain ⟨C, hC, hweighted⟩ := weighted_activeAverage n hn
  refine ⟨C, hC, ?_⟩
  intro ι _ _ S ε K p u f hε hε' hp hK hu hf hu₀ hr μ
  have : IsFiniteMeasure (productUnif ι n) := by unfold productUnif sphUnif; infer_instance
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal
    (hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral
  have ha := continuous_activeAverage hn S ε hf
  have hl (g : Config ι n → ℝ) (hg : Continuous g) : MemLp g (p : ℝ≥0∞) μ := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    exact MemLp.of_bound hg.stronglyMeasurable.aestronglyMeasurable B
      (.of_forall fun q => hB q (Set.mem_univ q))
  have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := zero_lt_one.trans_le hp₁
  have hpF : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp₀.ne'
  have he (g : Config ι n → ℝ) :
      (∫ q, ‖g q‖ ^ (p : ℝ) ∂μ) = ∫ q, u q * ‖g q‖ ^ (p : ℝ) ∂productUnif ι n := by
    rw [integral_withDensity_eq_integral_toReal_smul hu.measurable.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal (hu₀ _), smul_eq_mul]
  rw [(hl _ ha).eLpNorm_eq_integral_rpow_norm hpF ENNReal.coe_ne_top,
    (hl _ hf).eLpNorm_eq_integral_rpow_norm hpF ENNReal.coe_ne_top]
  simp only [ENNReal.coe_toReal, he]
  let I := ∫ q, u q * ‖f q‖ ^ (p : ℝ) ∂productUnif ι n
  have hI : 0 ≤ I := integral_nonneg fun q => mul_nonneg (hu₀ q) (by positivity)
  have hCK : 0 ≤ C * K := mul_nonneg hC.le (zero_le_one.trans hK)
  have hmain := hweighted S ε p K u f hε hε' hp₁ hK hu hf hu₀ hr
  have hpow : K ≤ K ^ (p : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK hp₁
  have he₁ : C ^ (p : ℝ) * K * I ≤ (C * K) ^ (p : ℝ) * I := by
    rw [Real.mul_rpow hC.le (zero_le_one.trans hK)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hI
  have hL : 0 ≤ ∫ q, u q * ‖activeAverage S ε f q‖ ^ (p : ℝ) ∂productUnif ι n :=
    integral_nonneg fun q => mul_nonneg (hu₀ q) (by positivity)
  calc
    _ ≤ ENNReal.ofReal (((C * K) ^ (p : ℝ) * I) ^ (p : ℝ)⁻¹) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hL (hmain.trans he₁) (inv_nonneg.mpr hp₀.le))
    _ = _ := by
      rw [Real.mul_rpow (by positivity) hI, ← Real.rpow_mul hCK, mul_inv_cancel₀ hp₀.ne',
        Real.rpow_one, ENNReal.ofReal_mul hCK]

end SigmaModel.SpinSmoothing
