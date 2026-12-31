module

public import Phi44Eps.Defs.S5.Moments
public import Phi44Eps.Defs.S5.Volume
public import Phi44Eps.Statements.S5.FiniteStatements
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Multilinear
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.GrowingSource.LocalFunctions
import Phi44Eps.Proofs.S5.LeeYang.Proof
import Phi44Eps.Proofs.S5.Sources.Symmetric
import Phi44Eps.Proofs.S7.FiniteFlow.Entry

/-!
# Cumulants of the pairings `⟨k,φ⟩` under the free state

Paper `paper/phi44eps.tex`, lines 2839–2850 (Lemma 9.5). For functions with support in a finite set the cumulants of the pairings are finite sums of cumulants of spins.

* `tsum_signedCumulant_eq`: the left side of (e.src.LY) is `(-1)^{n-1} cum_{2n}(⟨f,φ⟩)`.
* `abs_logZDeriv_le`: if `|k_i| ≤ f`, then `|cum(⟨k_i,φ⟩, i ∈ ι)| ≤ (-1)^{n-1} cum_{2n}(⟨f,φ⟩)` for `2n` indices, since `V_n ≥ 0`.
* `logZDeriv_eq_zero_of_odd`: at zero source the cumulants of odd order vanish.
* `pairing_leeYang`: (e.src.LY) for `⟨f,φ⟩`, which is a limit in law of the variables of Lemma 5.3.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.TaylorSeries

variable {μ : Measure Field} {s : Finset Site}

theorem fieldPairing_eq_linearSum {k : Field} (hk : ∀ x, x ∉ s → k x = 0) (φ : Field) : fieldPairing k φ = linearSum s k φ :=
  tsum_eq_sum fun x hx => by rw [hk x hx, zero_mul]

/-! ### Expansion in the spins -/

section Expansion

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem logZDeriv_eq_sum (hμ : HasExpMoments μ) {k : ι → Field} (hk : ∀ i x, x ∉ s → k i x = 0) :
    logZDeriv μ k = ∑ c : ι → s, (∏ i, k i (c i)) * jointCumulant μ fun i φ => φ (c i) := by
  have := hμ.1
  rw [← (jointCumulantMultilinear Field μ ι s (fun i x => k i x) (fun _ x φ => φ x) fun c Q => FreeInequalities.integrable_prod hμ Q fun i => (c i : Site)).2]
  unfold logZDeriv
  congr 1
  funext i φ
  rw [fieldPairing_eq_linearSum (hk i), linearSum, sum_coe_sort s fun x => k i x * φ x]

private theorem signed_logZDeriv_eq_sum (hμ : HasExpMoments μ) {f : Field} (hf : ∀ x, x ∉ s → f x = 0) :
    (-1) ^ (Fintype.card ι / 2 - 1) * logZDeriv μ (fun _ : ι => f) = ∑ c : ι → s, signedCumulant μ (fun i => (c i : Site)) * ∏ i, f (c i) := by
  rw [logZDeriv_eq_sum hμ fun _ => hf, mul_sum]
  exact sum_congr rfl fun c _ => by rw [signedCumulant]; ring

/-- The left side of (e.src.LY): a finite sum, the signed cumulant of `⟨f,φ⟩`. -/
theorem tsum_signedCumulant_eq (hμ : HasExpMoments μ) {f : Field} (hf : ∀ x, x ∉ s → f x = 0) :
    ∑' x : ι → Site, signedCumulant μ x * ∏ i, f (x i) = (-1) ^ (Fintype.card ι / 2 - 1) * logZDeriv μ (fun _ : ι => f) := by
  have hinj : Function.Injective fun (c : ι → s) i => (c i : Site) := fun c c' h => funext fun i => Subtype.ext (congrFun h i)
  rw [signed_logZDeriv_eq_sum hμ hf, ← hinj.tsum_eq (f := fun x : ι → Site => signedCumulant μ x * ∏ i, f (x i)) fun x hx => ?_, tsum_fintype]
  have h : ∀ i, x i ∈ s := fun i => by
    by_contra hi
    exact hx (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (hf _ hi)))
  exact ⟨fun i => ⟨x i, h i⟩, rfl⟩

/-- `|cum(⟨k_i,φ⟩, i ∈ ι)| ≤ (-1)^{n-1} cum_{2n}(⟨f,φ⟩)` if `|k_i| ≤ f` and the signed cumulants of the spins are nonnegative. -/
theorem abs_logZDeriv_le (hμ : HasExpMoments μ) (hV : ∀ x : ι → Site, 0 ≤ signedCumulant μ x) {f : Field} (hf : ∀ x, x ∉ s → f x = 0)
    {k : ι → Field} (hk : ∀ i x, |k i x| ≤ f x) : |logZDeriv μ k| ≤ (-1) ^ (Fintype.card ι / 2 - 1) * logZDeriv μ (fun _ : ι => f) := by
  have hk0 (i : ι) (x : Site) (hx : x ∉ s) : k i x = 0 := abs_nonpos_iff.1 ((hk i x).trans_eq (hf x hx))
  rw [signed_logZDeriv_eq_sum hμ hf, logZDeriv_eq_sum hμ hk0]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  have h1 : |jointCumulant μ fun i φ => φ (c i)| = signedCumulant μ fun i => (c i : Site) := by
    rw [← abs_of_nonneg (hV fun i => (c i : Site)), signedCumulant, abs_mul, abs_neg_one_pow, one_mul]
  rw [abs_mul, h1, mul_comm, abs_prod]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hk i (c i)) (hV _)

/-- At zero source the cumulants of odd order vanish. -/
theorem logZDeriv_eq_zero_of_odd {g : ℝ≥0∞} (hg : 0 < g) {b : ℝ} {J : Site → ℝ} (H : FreeStateExists g b J 0) {k : ι → Field}
    (hk : ∀ i x, x ∉ s → k i x = 0) (hι : Odd (Fintype.card ι)) : logZDeriv (freeState g b J 0) k = 0 := by
  refine FiniteFlow.jointCumulant_eq_zero_of_odd _ _ (fun Q hQ => ?_) hι
  simp only [fieldPairing_eq_linearSum (hk _)]
  have hc : Continuous fun φ : Field => ∏ i ∈ Q, linearSum s (k i) φ := by unfold linearSum; fun_prop
  have h1 : ∫ φ, ∏ i ∈ Q, linearSum s (k i) φ ∂freeState g b J 0 = ∫ φ, ∏ i ∈ Q, linearSum s (k i) (-φ) ∂freeState g b J 0 := by
    conv_lhs => rw [← Sources.freeState_map_neg hg H]
    exact integral_map measurable_neg.aemeasurable hc.measurable.aestronglyMeasurable
  have h2 (φ : Field) : ∏ i ∈ Q, linearSum s (k i) (-φ) = -∏ i ∈ Q, linearSum s (k i) φ := by
    have h3 (i : ι) : linearSum s (k i) (-φ) = -linearSum s (k i) φ := by simp [linearSum]
    simp only [h3, prod_neg, hQ.neg_one_pow, neg_mul, one_mul]
  simp only [h2, integral_neg] at h1
  linarith

end Expansion

/-! ### The theorem of Lee and Yang for `⟨f,φ⟩` -/

private theorem map_boxLaw_isFerromagneticSum {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site)
    {f : Field} (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x, x ∉ s → f x = 0) : IsFerromagneticSum ((boxLaw g b J Λ 0).map (linearSum s f)) := by
  refine ⟨Λ, inferInstance, g, b, kernelMatrix J Λ, fun x => f x, hgb, isFerromagnetic_kernelMatrix hJ Λ, fun x => hf0 x, ?_⟩
  have hm : Measurable (linearSum s f) := by unfold linearSum; fun_prop
  rw [boxLaw, Measure.map_map hm (measurable_extendZero Λ)]
  refine congrArg (fun T => Measure.map T (ferroLaw g b (kernelMatrix J Λ) 0)) (funext fun φ => ?_)
  have h1 : ∑ x ∈ s, f x * extendZero Λ φ x = ∑ x ∈ s ∪ Λ, f x * extendZero Λ φ x :=
    sum_subset subset_union_left fun x _ hx => by rw [hf x hx, zero_mul]
  have h2 : ∑ x ∈ Λ, f x * extendZero Λ φ x = ∑ x ∈ s ∪ Λ, f x * extendZero Λ φ x :=
    sum_subset subset_union_right fun x _ hx => by simp [extendZero, hx]
  rw [Function.comp_apply, linearSum, h1, ← h2, ← sum_coe_sort Λ]
  exact sum_congr rfl fun x _ => by simp [extendZero]

private theorem isLeeYangLaw_map {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (H : FreeStateExists g b J 0)
    {f : Field} (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x, x ∉ s → f x = 0) : IsLeeYangLaw ((freeState g b J 0).map (linearSum s f)) := by
  have hL := GrowingSource.isLocal_linearSum s f
  have hm : AEMeasurable (linearSum s f) (freeState g b J 0) := hL.continuous.measurable.aemeasurable
  have := H.1
  have h2 := (hL.mul hL).tendsto_integral H.2
  obtain ⟨C, hC⟩ := h2.bddAbove_range
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm).2 H.1, fun n => (boxLaw g b J (box n) 0).map (linearSum s f), C,
    fun n => map_boxLaw_isFerromagneticSum hgb hJ (box n) hf0 hf, fun n => ?_, fun F hF ⟨M, hM⟩ => ?_⟩
  · rw [integral_map hL.continuous.measurable.aemeasurable (by fun_prop)]
    simp only [sq]
    exact hC ⟨n, rfl⟩
  · have hloc : GrowingSource.IsLocal fun φ : Field => F (linearSum s f φ) :=
      GrowingSource.isLocal_of_bounded (s := s) (hF.comp hL.continuous) (fun φ φ' h => congrArg F (sum_congr rfl fun x hx => by rw [h x hx]))
        ((abs_nonneg _).trans (hM 0)) fun φ => hM _
    rw [integral_map hm hF.measurable.aestronglyMeasurable]
    refine (hloc.tendsto_integral H.2).congr fun n => ?_
    rw [integral_map hL.continuous.measurable.aemeasurable hF.measurable.aestronglyMeasurable]

/-- **(e.src.LY)** in the form of cumulants: `(-1)^{n-1} cum_{2n}(⟨f,φ⟩) ≤ ((2n)!/n) (-cum₄(⟨f,φ⟩)/12)^{n/2}` for `n ≥ 2`. -/
theorem pairing_leeYang {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (H : FreeStateExists g b J 0)
    {f : Field} (hf0 : ∀ x, 0 ≤ f x) (hf : ∀ x, x ∉ s → f x = 0) {n : ℕ} (hn : 2 ≤ n) :
    (-1) ^ (n - 1) * logZDeriv (freeState g b J 0) (fun _ : Fin (2 * n) => f) ≤
      (2 * n).factorial / n * (-logZDeriv (freeState g b J 0) (fun _ : Fin 4 => f) / 12) ^ ((n : ℝ) / 2) := by
  have hm : Measurable (linearSum s f) := by unfold linearSum; fun_prop
  have e (m : ℕ) : jointCumulant ((freeState g b J 0).map (linearSum s f)) (fun (_ : Fin m) t => t) = logZDeriv (freeState g b J 0) fun _ : Fin m => f := by
    unfold logZDeriv jointCumulant
    refine sum_congr rfl fun π _ => congrArg _ (prod_congr rfl fun Q _ => ?_)
    simp only [fieldPairing_eq_linearSum hf]
    exact integral_map hm.aemeasurable (by fun_prop)
  obtain ⟨-, v, u, -, -, -, -, -, h⟩ := leeYang _ (isLeeYangLaw_map hgb hJ H hf0 hf)
  obtain ⟨h1, h2⟩ := h n hn
  rw [← h1, e, e] at h2
  have hN : (0 : ℝ) < (2 * n).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hN] at h2
  exact h2.trans_eq (by ring)

end Phi44Eps.Proofs.TaylorSeries
