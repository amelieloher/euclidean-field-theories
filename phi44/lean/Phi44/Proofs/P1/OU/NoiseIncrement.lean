module

public import Phi44.Defs.P1b.Noise
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Gaussian increments of the lattice white noise

For a finite set `F` of sites and weights `a`, the increment `√2 ∑ₓ aₓ (ξ(1_{[0,t]×{x}}) − ξ(1_{[0,s]×{x}}))` of the
noise driving the Langevin dynamics (paper line 199) is centred Gaussian with variance `2 (t−s) ∑ aₓ²`.
Step 1 of Theorem D (paper line 4948).
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Phi44.Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : (ℝ × Site → ℝ) → Ω → ℝ}

private theorem ou_memLp_ind (t : ℝ) (x : Site) :
    MemLp (timeSiteIndicator t x) 2 latticeNoiseIntensity := by
  have hm : MeasurableSet (Set.Icc (0 : ℝ) t ×ˢ ({x} : Set Site)) :=
    measurableSet_Icc.prod (measurableSet_singleton x)
  have hfin : latticeNoiseIntensity (Set.Icc (0 : ℝ) t ×ˢ ({x} : Set Site)) ≠ ∞ := by
    unfold latticeNoiseIntensity
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc]
    simp [Set.inter_eq_left.2 (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0)]
  have := memLp_indicator_const 2 hm (1 : ℝ) (Or.inr hfin)
  simpa [timeSiteIndicator, Set.indicator, Pi.one_def] using this

private theorem ou_ae_zero (hξ : IsWhiteNoise latticeNoiseIntensity ξ P) :
    ξ (fun _ => 0) =ᵐ[P] fun _ => 0 := by
  have h0 : HasLaw (ξ fun _ => 0) (gaussianReal 0 0) P := by
    simpa using hξ.hasLaw (fun _ => 0) (MemLp.zero)
  have : ∀ᵐ x ∂(P.map (ξ fun _ => 0)), x = 0 := by
    rw [h0.map_eq, gaussianReal_zero_var]
    exact (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
  exact ae_of_ae_map h0.aemeasurable this

private theorem ou_ae_sum {ι : Type*} (hξ : IsWhiteNoise latticeNoiseIntensity ξ P) (F : Finset ι)
    (c : ι → ℝ) (g : ι → ℝ × Site → ℝ) (hg : ∀ i ∈ F, MemLp (g i) 2 latticeNoiseIntensity) :
    ξ (fun z => ∑ i ∈ F, c i * g i z) =ᵐ[P] fun ω => ∑ i ∈ F, c i * ξ (g i) ω := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using ou_ae_zero hξ
  | insert x F hx ih =>
    have hF : ∀ i ∈ F, MemLp (g i) 2 latticeNoiseIntensity := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hk : MemLp (fun z => ∑ i ∈ F, c i * g i z) 2 latticeNoiseIntensity :=
      memLp_finsetSum F (f := fun i z => c i * g i z) fun i hi => (hF i hi).const_mul (c i)
    have hlin := hξ.linear (c x) (g x) (fun z => ∑ i ∈ F, c i * g i z) (hg x (Finset.mem_insert_self _ _)) hk
    have heq : (fun z => ∑ i ∈ insert x F, c i * g i z) = c x • g x + fun z => ∑ i ∈ F, c i * g i z := by
      funext z; simp [Finset.sum_insert hx]
    rw [heq]
    filter_upwards [hlin, ih (fun i hi => hF i hi)] with ω h1 h2
    rw [h1, h2, Finset.sum_insert hx]

/-- The test function `∑ₓ aₓ 1_{[0,u]×{x}}`. -/
private noncomputable def ouG (F : Finset Site) (a : Site → ℝ) (u : ℝ) : ℝ × Site → ℝ :=
  fun z => ∑ x ∈ F, a x * timeSiteIndicator u x z

private theorem ou_memLp_G (F : Finset Site) (a : Site → ℝ) (u : ℝ) :
    MemLp (ouG F a u) 2 latticeNoiseIntensity :=
  memLp_finsetSum F (f := fun x z => a x * timeSiteIndicator u x z) fun x _ =>
    (ou_memLp_ind u x).const_mul (a x)

private theorem ou_G_diff (F : Finset Site) (a : Site → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (z : ℝ × Site) :
    ouG F a t z - ouG F a s z = (F : Set Site).indicator a z.2 * (Set.Ioc s t).indicator 1 z.1 := by
  unfold ouG timeSiteIndicator
  have h1 : ∀ u : ℝ, (∑ x ∈ F, a x * (Set.Icc 0 u ×ˢ {x}).indicator (1 : ℝ × Site → ℝ) z) =
      (F : Set Site).indicator a z.2 * (Set.Icc 0 u).indicator 1 z.1 := by
    intro u
    by_cases hz : z.2 ∈ F
    · rw [Finset.sum_eq_single z.2]
      · have hz' : z.2 ∈ (F : Set Site) := hz
        simp [Set.indicator, hz']
      · intro x _ hx
        simp [Set.indicator, Ne.symm hx]
      · intro h; exact absurd hz h
    · have hz' : z.2 ∉ (F : Set Site) := hz
      rw [Finset.sum_eq_zero]
      · simp [hz']
      · intro x hx
        have hne : z.2 ≠ x := fun h => hz (h ▸ hx)
        simp [Set.indicator, hne]
  rw [h1 t, h1 s, ← mul_sub]
  congr 1
  by_cases h2 : z.1 ∈ Set.Ioc s t
  · have : z.1 ∈ Set.Icc 0 t := ⟨by linarith [h2.1], h2.2⟩
    have : z.1 ∉ Set.Icc 0 s := fun h => absurd h.2 (not_le.2 h2.1)
    simp [Set.indicator, *]
  · by_cases h3 : z.1 ∈ Set.Icc 0 s
    · have : z.1 ∈ Set.Icc 0 t := ⟨h3.1, h3.2.trans hst⟩
      simp [Set.indicator, *]
    · have : z.1 ∉ Set.Icc 0 t := fun h => h2 ⟨not_le.1 (fun h4 => h3 ⟨h.1, h4⟩), h.2⟩
      simp [Set.indicator, *]

private theorem ou_integral_count_finset (F : Finset Site) (f : Site → ℝ) (hf : ∀ y ∉ F, f y = 0) :
    ∫ y : Site, f y ∂Measure.count = ∑ x ∈ F, f x := by
  have hsum : Summable (fun x => ‖f x‖) :=
    summable_of_ne_finset_zero (s := F) (fun y hy => by simp [hf y hy])
  have hi : Integrable f Measure.count := integrable_count_iff.2 hsum
  have h2 := integral_countable (μ := (Measure.count : Measure Site)) hi
  rw [h2]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  exact tsum_eq_sum hf

private theorem ou_integral_sq (F : Finset Site) (a : Site → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ z, (ouG F a t z - ouG F a s z) ^ 2 ∂latticeNoiseIntensity = (t - s) * ∑ x ∈ F, a x ^ 2 := by
  have hmem : MemLp (fun z => ouG F a t z - ouG F a s z) 2 latticeNoiseIntensity :=
    (ou_memLp_G F a t).sub (ou_memLp_G F a s)
  have hint := hmem.integrable_sq
  simp_rw [ou_G_diff F a hs hst] at hint ⊢
  unfold latticeNoiseIntensity at hint ⊢
  rw [integral_prod _ hint]
  have hS : ∀ c : ℝ, ∫ y : Site, ((F : Set Site).indicator a y * c) ^ 2 ∂Measure.count =
      c ^ 2 * ∑ x ∈ F, a x ^ 2 := by
    intro c
    rw [ou_integral_count_finset F _ (fun y hy => by
      have : y ∉ (F : Set Site) := hy
      simp [Set.indicator_of_notMem this])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have : y ∈ (F : Set Site) := hy
    simp [Set.indicator_of_mem this]; ring
  simp_rw [hS]
  have : ∀ r : ℝ, ((Set.Ioc s t).indicator (1 : ℝ → ℝ) r) ^ 2 * ∑ x ∈ F, a x ^ 2 =
      (Set.Ioc s t).indicator (fun _ => ∑ x ∈ F, a x ^ 2) r := by
    intro r
    by_cases hr : r ∈ Set.Ioc s t <;> simp [Set.indicator, hr]
  simp_rw [this]
  have hsub : Set.Ioc s t ⊆ Set.Ici (0 : ℝ) := fun r hr => le_of_lt (lt_of_le_of_lt hs hr.1)
  rw [integral_indicator_const _ measurableSet_Ioc, Measure.real, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_left.2 hsub, Real.volume_Ioc]
  rw [ENNReal.toReal_ofReal (by linarith)]
  simp

/-- The noise increment `√2 ∑ₓ aₓ (ξ(1_{[0,t]×{x}}) − ξ(1_{[0,s]×{x}}))` is centred Gaussian of
variance `2 (t − s) ∑ₓ aₓ²`. -/
public theorem ou_noise_increment_law (hξ : IsWhiteNoise latticeNoiseIntensity ξ P) (F : Finset Site)
    (a : Site → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∃ V : ℝ≥0, (V : ℝ) = 2 * ((t - s) * ∑ x ∈ F, a x ^ 2) ∧
      HasLaw (fun ω => Real.sqrt 2 * ∑ x ∈ F, a x *
        (ξ (timeSiteIndicator t x) ω - ξ (timeSiteIndicator s x) ω)) (gaussianReal 0 V) P := by
  have hH : MemLp (fun z => ouG F a t z - ouG F a s z) 2 latticeNoiseIntensity :=
    (ou_memLp_G F a t).sub (ou_memLp_G F a s)
  have hlaw := hξ.hasLaw _ hH
  rw [ou_integral_sq F a hs hst] at hlaw
  have hlin := hξ.linear (-1) (ouG F a s) (ouG F a t) (ou_memLp_G F a s) (ou_memLp_G F a t)
  have hfun : (fun z => ouG F a t z - ouG F a s z) = (-1 : ℝ) • ouG F a s + ouG F a t := by
    funext z; simp [sub_eq_neg_add]
  have ht := ou_ae_sum hξ F a (fun x => timeSiteIndicator t x) (fun x _ => ou_memLp_ind t x)
  have hs' := ou_ae_sum hξ F a (fun x => timeSiteIndicator s x) (fun x _ => ou_memLp_ind s x)
  have hX : HasLaw (fun ω => ∑ x ∈ F, a x * (ξ (timeSiteIndicator t x) ω - ξ (timeSiteIndicator s x) ω))
      (gaussianReal 0 ((t - s) * ∑ x ∈ F, a x ^ 2).toNNReal) P := by
    refine hlaw.congr ?_
    rw [hfun]
    filter_upwards [hlin, ht, hs'] with ω h1 h2 h3
    rw [h1]
    have e2 : ξ (ouG F a t) ω = ∑ i ∈ F, a i * ξ (timeSiteIndicator t i) ω := h2
    have e3 : ξ (ouG F a s) ω = ∑ i ∈ F, a i * ξ (timeSiteIndicator s i) ω := h3
    rw [e2, e3]
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  refine ⟨.mk (Real.sqrt 2 ^ 2) (sq_nonneg _) * ((t - s) * ∑ x ∈ F, a x ^ 2).toNNReal, ?_, ?_⟩
  · have h0 : 0 ≤ (t - s) * ∑ x ∈ F, a x ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun x _ => sq_nonneg _)
    simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ h0, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · have := gaussianReal_const_mul hX (Real.sqrt 2)
    simpa using this

end Phi44.Proofs
