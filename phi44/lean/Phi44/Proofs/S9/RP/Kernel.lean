module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Positivity of the exponential of a finite sum of product kernels. -/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace Phi44.Proofs.RP

variable {ι J : Type*} [Fintype ι] [Fintype J]

private theorem exp_hasSum (r : ℝ) :
    HasSum (fun n : ℕ => r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

private theorem expKernel_compact
    (A : (ι → ℝ) → ℝ) (B : J → (ι → ℝ) → ℝ)
    (hA : Continuous A) (hB : ∀ j, Continuous (B j))
    {K : Set (ι → ℝ)} (hK : IsCompact K) :
    0 ≤ ∫ p in K ×ˢ K, A p.1 * A p.2 * Real.exp (∑ j, B j p.1 * B j p.2)
      ∂((volume : Measure (ι → ℝ)).prod volume) := by
  classical
  let μ : Measure (ι → ℝ) := volume.restrict K
  let P : (ι → ℝ) × (ι → ℝ) → ℝ := fun p => A p.1 * A p.2
  let S : (ι → ℝ) × (ι → ℝ) → ℝ := fun p => ∑ j, B j p.1 * B j p.2
  have hP : Continuous P := (hA.comp continuous_fst).mul (hA.comp continuous_snd)
  have hS : Continuous S := continuous_finsetSum _ fun j _ =>
    ((hB j).comp continuous_fst).mul ((hB j).comp continuous_snd)
  have hμ : μ.prod μ = ((volume : Measure (ι → ℝ)).prod volume).restrict (K ×ˢ K) :=
    Measure.prod_restrict _ _
  let f : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ := fun n p => P p * (S p ^ n / (n.factorial : ℝ))
  let bound : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ :=
    fun n p => |P p| * (|S p| ^ n / (n.factorial : ℝ))
  have hs : ∀ p, HasSum (fun n => bound n p) (|P p| * Real.exp |S p|) :=
    fun p => (exp_hasSum |S p|).mul_left |P p|
  have hBint : Integrable (fun p => ∑' n, bound n p) (μ.prod μ) := by
    simp_rw [(hs _).tsum_eq]
    rw [hμ]
    exact (hP.abs.mul hS.abs.rexp).continuousOn.integrableOn_compact (hK.prod hK)
  have hlim : HasSum (fun n => ∫ p, f n p ∂(μ.prod μ))
      (∫ p, P p * Real.exp (S p) ∂(μ.prod μ)) := by
    refine hasSum_integral_of_dominated_convergence bound ?_ ?_ ?_ hBint ?_
    · intro n
      exact (hP.mul ((hS.pow n).div_const _)).aestronglyMeasurable
    · intro n
      exact Filter.Eventually.of_forall fun p => by
        dsimp [f, bound]
        rw [abs_mul, abs_div, abs_pow, abs_of_nonneg (show 0 ≤ (n.factorial : ℝ) by positivity)]
    · exact Filter.Eventually.of_forall fun p => (hs p).summable
    · exact Filter.Eventually.of_forall fun p => (exp_hasSum (S p)).mul_left (P p)
  rw [← hμ]
  change 0 ≤ ∫ p, P p * Real.exp (S p) ∂(μ.prod μ)
  rw [← hlim.tsum_eq]
  apply tsum_nonneg
  intro n
  let G (j : Fin n → J) (x : ι → ℝ) : ℝ := A x * ∏ a, B (j a) x
  have hG (j : Fin n → J) : Integrable (G j) μ :=
    (hA.mul (continuous_finsetProd _ fun a _ => hB (j a))).continuousOn.integrableOn_compact hK
  have hf (p : (ι → ℝ) × (ι → ℝ)) :
      f n p = (∑ j : Fin n → J, G j p.1 * G j p.2) / (n.factorial : ℝ) := by
    have hpow : S p ^ n = ∑ j : Fin n → J, (∏ a, B (j a) p.1) * (∏ a, B (j a) p.2) := by
      unfold S
      have he : (∏ _ : Fin n, ∑ j, B j p.1 * B j p.2) = (∑ j, B j p.1 * B j p.2) ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← he, Fintype.prod_sum]
      simp only [Finset.prod_mul_distrib]
    dsimp [f, P]
    rw [hpow, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by dsimp [G]; ring
  simp_rw [hf]
  rw [integral_div, integral_finsetSum _ (fun j _ => (hG j).mul_prod (hG j))]
  simp_rw [integral_prod_mul]
  exact div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg _) (by positivity)

/-- The quadratic form of an exponential product kernel is nonnegative. Compact
truncations justify the series and the given integrability removes the truncations. -/
public theorem expKernel_nonneg
    (A : (ι → ℝ) → ℝ) (B : J → (ι → ℝ) → ℝ)
    (hA : Continuous A) (hB : ∀ j, Continuous (B j))
    (h : Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      A p.1 * A p.2 * Real.exp (∑ j, B j p.1 * B j p.2))
      ((volume : Measure (ι → ℝ)).prod volume)) :
    0 ≤ ∫ p, A p.1 * A p.2 * Real.exp (∑ j, B j p.1 * B j p.2)
      ∂((volume : Measure (ι → ℝ)).prod volume) := by
  let K := compactCovering (ι → ℝ)
  have hm : Monotone fun n => K n ×ˢ K n := fun _ _ hmn =>
    Set.prod_mono (compactCovering_subset _ hmn) (compactCovering_subset _ hmn)
  have hu : (⋃ n, K n ×ˢ K n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨m, hm⟩ := exists_mem_compactCovering p.1
    obtain ⟨n, hn⟩ := exists_mem_compactCovering p.2
    exact Set.mem_iUnion.mpr ⟨max m n, compactCovering_subset _ (le_max_left _ _) hm,
      compactCovering_subset _ (le_max_right _ _) hn⟩
  have ht := tendsto_setIntegral_of_monotone
    (μ := (volume : Measure (ι → ℝ)).prod volume)
    (fun n => ((isCompact_compactCovering _ n).prod (isCompact_compactCovering _ n)).measurableSet)
    hm (f := fun p => A p.1 * A p.2 * Real.exp (∑ j, B j p.1 * B j p.2))
    (by rw [hu]; exact h.integrableOn)
  rw [hu, setIntegral_univ] at ht
  exact ge_of_tendsto' ht fun n => expKernel_compact A B hA hB (isCompact_compactCovering _ n)

end Phi44.Proofs.RP
