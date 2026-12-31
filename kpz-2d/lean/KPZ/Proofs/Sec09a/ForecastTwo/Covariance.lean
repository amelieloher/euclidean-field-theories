module

public import KPZ.Statements.Sec08.Association
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# The conditional forecast covariance estimate

Freeze the list and the selected index on their countably many value
events. The nonselected tests have nonnegative covariance with the height.
For the selected test, association with the height clipped from below at
the predictor threshold gives Step 3 of the proof of Lemma 9.11.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

private theorem integral_le_of_partition {Ω J : Type} [MeasurableSpace Ω]
    [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    {P : Measure Ω} {j : Ω → J} (hj : Measurable j)
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ l, (∫ ω in j ⁻¹' {l}, f ω ∂P) ≤ ∫ ω in j ⁻¹' {l}, g ω ∂P) :
    (∫ ω, f ω ∂P) ≤ ∫ ω, g ω ∂P := by
  let A (l : J) := j ⁻¹' {l}
  have hm (l : J) : MeasurableSet (A l) := hj (measurableSet_singleton _)
  have hd : Pairwise (Function.onFun Disjoint A) := fun _ _ h => (Set.disjoint_singleton.mpr h).preimage j
  have he : (⋃ l, A l) = univ := by
    ext ω
    simp only [A, mem_iUnion, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
    exact ⟨j ω, rfl⟩
  have hf' := hasSum_integral_iUnion hm hd hf.integrableOn
  have hg' := hasSum_integral_iUnion hm hd hg.integrableOn
  rw [he, setIntegral_univ] at hf' hg'
  rw [← hf'.tsum_eq, ← hg'.tsum_eq]
  exact Summable.tsum_le_tsum h hf'.summable hg'.summable

private theorem integrable_mul_bdd {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : Integrable f P) (hg : Measurable g)
    {B : ℝ} (h : ∀ ω, |g ω| ≤ B) :
    Integrable (fun ω => f ω * g ω) P := by
  refine (hf.norm.const_mul B).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  exact ae_of_all _ fun ω => by
    simp only [Real.norm_eq_abs, abs_mul]
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (h ω) (abs_nonneg _)

/-- Covariance on a frozen event can be centred at the constant conditional
mean, with `Z` or `max Z b` as the increasing factor. -/
public theorem forecastTwo_assoc_centred (hassoc : Association.partCond.Stmt)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : NoiseSpace ⊤ → Ω → ℝ} (hξ : IsRegularWhiteNoise ⊤ ξ P)
    {S : Set (ℝ × Plane)} (𝓗 : {m : MeasurableSpace Ω // m ≤ mΩ})
    (hind : Indep 𝓗.1 (noiseSigma ξ S) P)
    {Z : Ω → ℝ} (hZ : Integrable Z P) (hZm : IsCondNondecreasingInNoise ξ S 𝓗 P Z)
    {f : Ω → ℝ} (hf : Measurable f) (hf01 : ∀ ω, f ω = 0 ∨ f ω = 1)
    (hfm : IsCondNondecreasingInNoise ξ S 𝓗 P f)
    {β : ℝ} (hβ : condExp 𝓗.1 P f =ᵐ[P] fun _ => β)
    {A : Set Ω} (hA : MeasurableSet[𝓗.1] A) :
    0 ≤ ∫ ω in A, Z ω * (f ω - β) ∂P := by
  have hb (ω : Ω) : |f ω| ≤ 1 := by rcases hf01 ω with h | h <;> simp [h]
  have h := hassoc ⊤ (by simp) Ω P ξ hξ S 𝓗 hind Z f hZm hfm
    (Or.inr ⟨hZ, 1, ae_of_all _ hb⟩) A hA
  have he : (∫ ω in A, condExp 𝓗.1 P Z ω * condExp 𝓗.1 P f ω ∂P) =
      β * ∫ ω in A, Z ω ∂P := by
    have H : (fun ω => condExp 𝓗.1 P Z ω * condExp 𝓗.1 P f ω) =ᵐ[P.restrict A]
        fun ω => β * condExp 𝓗.1 P Z ω := by
      filter_upwards [ae_restrict_of_ae (s := A) hβ] with ω hw
      rw [show condExp 𝓗.1 P f ω = β from hw, mul_comm]
    rw [integral_congr_ae H]
    rw [integral_const_mul, setIntegral_condExp 𝓗.2 hZ hA]
  rw [he] at h
  simp only [mul_sub]
  rw [integral_sub ((integrable_mul_bdd hZ hf hb).integrableOn)
    ((hZ.mul_const β).integrableOn), integral_mul_const, mul_comm _ β]
  exact sub_nonneg.mpr h

/-- The selected-test inequality with a random finite list. -/
public theorem forecastTwo_covariance_lower
    {Ω J : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace J] [Countable J]
    [MeasurableSingletonClass J] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {K : Ω → Finset J} (hK : Measurable[m] K)
    {j : Ω → J} (hj : Measurable[m] j) (hmem : ∀ᵐ ω ∂P, j ω ∈ K ω)
    {Z b : Ω → ℝ} (hZ : Integrable Z P) (hL : Integrable (fun ω => max (b ω - Z ω) 0) P)
    {f : J → Ω → ℝ} (hf : ∀ l, Measurable[mΩ] (f l))
    (hf01 : ∀ l ω, f l ω = 0 ∨ f l ω = 1)
    (β : J → ℝ) {c n : ℝ} (hc : 0 ≤ c) (hβ : ∀ l, c ≤ β l ∧ β l ≤ 1)
    (hcard : ∀ ω, ((K ω).card : ℝ) ≤ n)
    (h₁ : ∀ l {A}, MeasurableSet[m] A → 0 ≤ ∫ ω in A, Z ω * (f l ω - β l) ∂P)
    (h₂ : ∀ l {A}, MeasurableSet[m] A →
      0 ≤ ∫ ω in A, max (Z ω) (b ω) * (f l ω - β l) ∂P) :
    (∫ ω, max (b ω - Z ω) 0 * (c - f (j ω) ω) ∂P) ≤
      ∫ ω, Z ω * ∑ l ∈ K ω, (f l ω - β l) ∂P := by
  classical
  let : MeasurableSpace Ω := mΩ
  let F (l : J) (ω : Ω) := f l ω - β l
  let L (ω : Ω) := max (b ω - Z ω) 0
  let V (ω : Ω) := ∑ l ∈ K ω, F l ω
  let j' (ω : Ω) := (K ω, j ω)
  have hJ' : Measurable[m] j' := hK.prodMk hj
  have hF (l : J) : Measurable (F l) := (hf l).sub_const _
  have hF' (l : J) (ω : Ω) : |F l ω| ≤ 1 := by
    apply abs_le.mpr
    change -1 ≤ f l ω - β l ∧ f l ω - β l ≤ 1
    rcases hf01 l ω with h | h <;> constructor <;> linarith only [h, (hβ l).1, (hβ l).2, hc]
  have hV : Measurable V := by
    let V' (q : Finset J × Ω) := ∑ l ∈ q.1, F l q.2
    have H : Measurable V' := measurable_from_prod_countable_right
      (fun S => Finset.measurable_sum S (fun l _ => hF l))
    exact H.comp ((hK.mono hm le_rfl).prodMk measurable_id)
  have hV' (ω : Ω) : |V ω| ≤ n :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun l _ => hF' l ω)).trans
      (by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hcard ω))
  have hsel : Measurable (fun ω => f (j ω) ω) := by
    have H : Measurable (fun p : J × Ω => f p.1 p.2) := measurable_from_prod_countable_right hf
    exact H.comp ((hj.mono hm le_rfl).prodMk measurable_id)
  have hsel' (ω : Ω) : |c - f (j ω) ω| ≤ 1 := by
    have hcl := (hβ (j ω)).1.trans (hβ (j ω)).2
    apply abs_le.mpr
    rcases hf01 (j ω) ω with h | h <;> constructor <;> linarith
  have hLf : Integrable (fun ω => L ω * (c - f (j ω) ω)) P :=
    integrable_mul_bdd hL (measurable_const.sub hsel) hsel'
  have hLV : Integrable (fun ω => Z ω * V ω) P := integrable_mul_bdd hZ hV hV'
  apply integral_le_of_partition (hJ'.mono hm le_rfl) hLf hLV
  rintro ⟨Q, p⟩
  let A := j' ⁻¹' {(Q, p)}
  have hA : MeasurableSet[m] A := hJ' (measurableSet_singleton _)
  have hAm : MeasurableSet A := hm _ hA
  by_cases hp : p ∈ Q
  swap
  · have hnull : P A = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hmem] with ω hw ha
      have hA' : (K ω, j ω) = (Q, p) := ha
      have hQ : K ω = Q := congrArg Prod.fst hA'
      have hjp : j ω = p := congrArg Prod.snd hA'
      rw [hQ, hjp] at hw
      exact hp hw
    change (∫ ω in A, _ ∂P) ≤ ∫ ω in A, _ ∂P
    rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure, integral_zero_measure]
  have hlow :
      (∫ ω in A, L ω * (c - f (j ω) ω) ∂P) ≤ ∫ ω in A, L ω * (-F p ω) ∂P := by
    apply setIntegral_mono_on hLf.integrableOn
      (integrable_mul_bdd hL (hF p).neg
        (fun ω => by simpa only [Pi.neg_apply, abs_neg] using hF' p ω)).integrableOn hAm
    intro ω hw
    have hJ : (K ω, j ω) = (Q, p) := hw
    have hjp : j ω = p := congrArg Prod.snd hJ
    change L ω * (c - f (j ω) ω) ≤ L ω * (-(f p ω - β p))
    rw [hjp]
    exact mul_le_mul_of_nonneg_left (by linarith only [(hβ p).1]) (le_max_right _ _)
  have hLp : Integrable (fun ω => L ω * F p ω) P :=
    integrable_mul_bdd hL (hF p) (hF' p)
  have hZp : Integrable (fun ω => Z ω * F p ω) P :=
    integrable_mul_bdd hZ (hF p) (hF' p)
  have hZLp : (∫ ω in A, Z ω * F p ω ∂P) + (∫ ω in A, L ω * F p ω ∂P) =
      ∫ ω in A, max (Z ω) (b ω) * F p ω ∂P := by
    rw [← integral_add hZp.integrableOn hLp.integrableOn]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => by
      change Z ω * F p ω + L ω * F p ω = max (Z ω) (b ω) * F p ω
      rw [← add_mul]
      congr 1
      dsimp only [L]
      rcases le_total (Z ω) (b ω) with hl | hl
      · rw [max_eq_right hl, max_eq_left (sub_nonneg.mpr hl)]
        ring
      · rw [max_eq_left hl, max_eq_right (sub_nonpos.mpr hl), add_zero]
  have hlow' : (∫ ω in A, L ω * (-F p ω) ∂P) ≤ ∫ ω in A, Z ω * F p ω ∂P := by
    simp only [mul_neg, integral_neg]
    have := h₂ p hA
    change 0 ≤ ∫ ω in A, max (Z ω) (b ω) * F p ω ∂P at this
    linarith only [hZLp, this]
  refine hlow.trans (hlow'.trans ?_)
  rw [setIntegral_congr_fun hAm (show ∀ ω ∈ A, Z ω * V ω =
    ∑ l ∈ Q, Z ω * F l ω from fun ω hw => by
      have hJ : (K ω, j ω) = (Q, p) := hw
      have hQ : K ω = Q := congrArg Prod.fst hJ
      dsimp only [V]
      rw [hQ, Finset.mul_sum]), integral_finsetSum _ (fun l _ =>
    (integrable_mul_bdd hZ (hF l) (hF' l)).integrableOn)]
  rw [← Finset.sum_erase_add _ _ hp]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun l _ => h₁ l hA)

end KPZ
