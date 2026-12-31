module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Sources.Decay
import Phi44Eps.Proofs.S5.Sources.Laplace
import Phi44Eps.Proofs.S5.Sources.Local
import Phi44Eps.Proofs.S5.Sources.Pair
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The free state with an infinite source

Paper `paper/phi44eps.tex`, line 1060. Suppose that `∑_x G(x,z)|h(x)| < ∞` for every `z`. The logarithm of the Laplace transform of finitely many spins in a box changes by at most
`∑_z |t(z)| ∑_{x ∉ B} G(x,z)|h(x)|`, uniformly in the box, if the source is replaced by zero outside the ball `B`. For a source of finite support the box laws converge. So the Laplace
transforms converge for the source `h`, and with them the laws.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Sources

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

/-- The logarithm of the Laplace transform of the spins in `s` under the free law in the box `[-n,n]³`. -/
private noncomputable def logBox (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (s : Finset Site) (t : s → ℝ) (h : Field) (n : ℕ) : ℝ :=
  Real.log (∫ φ, Real.exp (∑ x : s, t x * φ x) ∂boxLaw g b J (box n) h)

private theorem laplace_boxLaw (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) {s Λ : Finset Site} (hs : s ⊆ Λ) (t : s → ℝ) (h : Field) :
    ∫ φ, Real.exp (∑ x : s, t x * φ x) ∂boxLaw g b J Λ h =
      ∫ φ, Real.exp (linearSum univ (fun x : Λ => extendZero s t x) φ) ∂ferroLaw g b (kernelMatrix J Λ) fun x => h x := by
  have hm : Measurable fun φ : Field => Real.exp (∑ x : s, t x * φ x) := by fun_prop
  rw [boxLaw, integral_map (measurable_extendZero Λ).aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun φ => congrArg Real.exp ?_)
  have h1 : ∑ x : s, t x * extendZero Λ φ x = ∑ x ∈ s, extendZero s t x * extendZero Λ φ x := by
    rw [← sum_coe_sort s]
    exact sum_congr rfl fun x _ => by simp [extendZero]
  have h2 : linearSum univ (fun x : Λ => extendZero s t x) φ = ∑ x ∈ Λ, extendZero s t x * extendZero Λ φ x := by
    rw [linearSum, ← sum_coe_sort Λ]
    exact sum_congr rfl fun x _ => by simp [extendZero]
  change ∑ x : s, t x * extendZero Λ φ x = _
  rw [h1, h2]
  exact sum_subset hs fun x _ hx => by simp [extendZero, hx]

/-- The source outside a finite set changes the Laplace transforms by little, uniformly in the box. -/
private theorem abs_logBox_sub_le (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {s : Finset Site} (t : s → ℝ) (h k : Field)
    (hsum : ∀ z, Summable fun x => pairMoment (freeState g b J 0) x z * |h x - k x|) {n : ℕ} (hn : s ⊆ box n) :
    |logBox g b J s t h n - logBox g b J s t k n| ≤ ∑ z : s, |t z| * ∑' x, pairMoment (freeState g b J 0) x z * |h x - k x| := by
  have hF : IsFerromagnetic (kernelMatrix J (box n)) := by
    refine ⟨Matrix.IsSymm.ext fun u v => ?_, fun u v huv => hJ.2.1 _ (sub_ne_zero.2 fun h => huv (Subtype.ext h))⟩
    rw [kernelMatrix, kernelMatrix, ← hJ.1, neg_sub]
  have key := abs_log_laplace_sub_le hgb hF (fun x => k x) (fun x => h x - k x) fun x => extendZero s t x
  have e : (fun x : box n => k x) + (fun x : box n => h x - k x) = fun x : box n => h x := by
    funext x
    simp
  rw [e, ← laplace_boxLaw g b J hn, ← laplace_boxLaw g b J hn] at key
  refine key.trans ?_
  calc ∑ x : box n, |h x - k x| * ∑ z : box n, pairMoment (ferroLaw g b (kernelMatrix J (box n)) 0) x z * |extendZero s t z|
      = ∑ x ∈ box n, |h x - k x| * ∑ z ∈ box n, pairMoment (boxLaw g b J (box n) 0) x z * |extendZero s t z| := by
        rw [← sum_coe_sort (box n)]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_coe_sort (box n)]
        congr 1
        exact sum_congr rfl fun z _ => by rw [pairMoment_boxLaw_of_mem g b J x.2 z.2]
    _ = ∑ x ∈ box n, |h x - k x| * ∑ z ∈ s, pairMoment (boxLaw g b J (box n) 0) x z * |extendZero s t z| := by
        refine sum_congr rfl fun x _ => congrArg _ (sum_subset hn fun z _ hz => ?_).symm
        simp [extendZero, hz]
    _ = ∑ z ∈ s, |extendZero s t z| * ∑ x ∈ box n, pairMoment (boxLaw g b J (box n) 0) x z * |h x - k x| := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by ring
    _ ≤ ∑ z ∈ s, |extendZero s t z| * ∑' x, pairMoment (freeState g b J 0) x z * |h x - k x| := by
        refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (pairMoment_boxLaw_le hgb hJ (box n) x z) (abs_nonneg _)).trans ?_
        exact (hsum z).sum_le_tsum _ fun x _ => mul_nonneg (pairMoment_freeState_nonneg hgb hJ x z) (abs_nonneg _)
    _ = _ := by
        rw [← sum_coe_sort s]
        exact sum_congr rfl fun z _ => by simp [extendZero]

/-- For a source of finite support the Laplace transforms converge. -/
private theorem exists_tendsto_logBox (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {s : Finset Site} (t : s → ℝ) {q : Field}
    (hq : (Function.support q).Finite) : ∃ a : ℝ, Tendsto (logBox g b J s t q) atTop (𝓝 a) := by
  have H := (freeState_add_source hgb.1 (freeStateLimit g b J hgb hJ).1 hq).1
  rw [zero_add] at H
  have hP := H.1
  have h1 := H.2 s (fun z => Real.exp (∑ x, t x * z x)) (by fun_prop) (expBounded_exp_linear t)
  exact ⟨_, h1.2.2.log (integral_exp_pos h1.1).ne'⟩

/-- **The free state with a source exists** if `∑_x G(x,z)|h(x)| < ∞` for every `z`. -/
theorem freeStateExists_of_summable (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {h : Field}
    (hsum : ∀ z, Summable fun x => pairMoment (freeState g b J 0) x z * |h x|) : FreeStateExists g b J h := by
  classical
  have hG0 := pairMoment_freeState_nonneg hgb hJ
  let k (K : ℕ) : Field := fun x => if x ∈ box K then h x else 0
  have hk (K : ℕ) : (Function.support (k K)).Finite := (box K).finite_toSet.subset fun x hx => by
    by_contra h'
    exact hx (ite_eq_right h')
  have hle (K : ℕ) (x : Site) : |h x - k K x| ≤ |h x| := by
    by_cases hx : x ∈ box K <;> simp [k, hx]
  have hterm (K : ℕ) (z x : Site) : pairMoment (freeState g b J 0) x z * |h x - k K x| ≤ pairMoment (freeState g b J 0) x z * |h x| :=
    mul_le_mul_of_nonneg_left (hle K x) (hG0 x z)
  have hsumk (K : ℕ) (z : Site) : Summable fun x => pairMoment (freeState g b J 0) x z * |h x - k K x| :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hG0 x z) (abs_nonneg _)) (hterm K z) (hsum z)
  have hexp := fun n => hasExpMoments_boxLaw hgb.1 b J (box n) h
  obtain ⟨ν, hν, hloc⟩ := exists_limit_of_laplace hexp fun s t => by
    have hδ : Tendsto (fun K : ℕ => ∑ z : s, |t z| * ∑' x, pairMoment (freeState g b J 0) x z * |h x - k K x|) atTop (𝓝 0) := by
      have h1 (z : s) : Tendsto (fun K : ℕ => |t z| * ∑' x, pairMoment (freeState g b J 0) x z * |h x - k K x|) atTop (𝓝 0) := by
        suffices H : Tendsto (fun K : ℕ => ∑' x, pairMoment (freeState g b J 0) x z * |h x - k K x|) atTop (𝓝 (∑' _ : Site, (0 : ℝ))) by
          rw [tsum_zero] at H
          simpa only [mul_zero] using H.const_mul |t z|
        refine tendsto_tsum_of_dominated_convergence (hsum z) (fun x => ?_) (Eventually.of_forall fun K x => ?_)
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [FreeState.tendsto_box.eventually_ge_atTop {x}] with K hK
          have hx : x ∈ box K := hK (mem_singleton_self x)
          simp [k, hx]
        · rw [Real.norm_of_nonneg (mul_nonneg (hG0 x z) (abs_nonneg _))]
          exact hterm K z x
      simpa only [sum_const_zero] using tendsto_finsetSum univ fun z _ => h1 z
    have hC : CauchySeq (logBox g b J s t h) := by
      refine Metric.cauchySeq_iff'.2 fun η hη => ?_
      obtain ⟨K, hK⟩ := (hδ.eventually_lt_const (by positivity : 0 < η / 3)).exists
      obtain ⟨a, ha⟩ := exists_tendsto_logBox hgb hJ t (hk K)
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.1 ha.cauchySeq (η / 3) (by positivity)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (FreeState.tendsto_box.eventually_ge_atTop s)
      refine ⟨max N₀ N₁, fun n hn => ?_⟩
      have h1 := abs_logBox_sub_le hgb hJ t h (k K) (hsumk K) (hN₁ n ((le_max_right _ _).trans hn))
      have h2 := abs_logBox_sub_le hgb hJ t h (k K) (hsumk K) (hN₁ (max N₀ N₁) (le_max_right _ _))
      have h3 := hN₀ n ((le_max_left _ _).trans hn) (max N₀ N₁) (le_max_left _ _)
      rw [Real.dist_eq, abs_lt] at h3 ⊢
      rw [abs_le] at h1 h2
      constructor <;> linarith
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hC
    refine ⟨Real.exp a, ((Real.continuous_exp.tendsto a).comp ha).congr' ?_⟩
    filter_upwards [FreeState.tendsto_box.eventually_ge_atTop s] with n hn
    rw [Function.comp_apply, logBox, Real.exp_log]
    rw [laplace_boxLaw g b J hn]
    have := isProbabilityMeasure_ferroLaw hgb.1 b (kernelMatrix J (box n)) fun x => h x
    exact integral_exp_pos (integrable_exp_linearSum hgb.1 b _ _ _)
  exact freeStateExists_of_isFreeState hgb.1 ⟨hν, hloc⟩

end Phi44Eps.Proofs.Sources
