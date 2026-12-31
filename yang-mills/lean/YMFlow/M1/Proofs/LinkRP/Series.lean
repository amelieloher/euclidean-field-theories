module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# LinkRP: the positive series

Abstract positivity (note:2015-2019): if `𝔉` is a family of bounded measurable functions closed under
products with `0 ≤ ∫ f(x) f(Rx)` for `f ∈ 𝔉`, then `0 ≤ ∫ a(x) a(Rx) exp(κ ∑ᵢ yᵢ(x) yᵢ(Rx))` for `κ ≥ 0`.
-/

@[expose] public section

namespace YMFlow.M1.LinkRP

open MeasureTheory

variable {X : Type} [MeasurableSpace X]

/-- A bounded measurable real function. -/
def Bdd (f : X → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C

theorem Bdd.mul {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x * g x) := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  refine ⟨hfm.mul hgm, C * D, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

theorem Bdd.add {f g : X → ℝ} (hf : Bdd f) (hg : Bdd g) : Bdd (fun x => f x + g x) := by
  obtain ⟨hfm, C, hC⟩ := hf
  obtain ⟨hgm, D, hD⟩ := hg
  exact ⟨hfm.add hgm, C + D, fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem Bdd.const (c : ℝ) : Bdd (fun _ : X => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem Bdd.comp {f : X → ℝ} (hf : Bdd f) {R : X → X} (hR : Measurable R) :
    Bdd (fun x => f (R x)) :=
  ⟨hf.1.comp hR, hf.2.choose, fun _ => hf.2.choose_spec _⟩

theorem Bdd.pow {f : X → ℝ} (hf : Bdd f) (k : ℕ) : Bdd (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using Bdd.const (X := X) 1
  | succ k ih => simpa [pow_succ] using ih.mul hf

theorem Bdd.sum {ι : Type} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Bdd (f i)) :
    Bdd (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bdd.const (X := X) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem Bdd.integrable {f : X → ℝ} (hf : Bdd f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ :=
  Integrable.of_bound hf.1.aestronglyMeasurable hf.2.choose
    (Filter.Eventually.of_forall fun x => by simpa using hf.2.choose_spec x)

section Pos

variable (μ : Measure X) [IsProbabilityMeasure μ] (R : X → X) (𝔉 : Set (X → ℝ))

/-- One step of the induction: `0 ≤ ∫ f f∘R T^k`. -/
theorem pos_pow (hR : Measurable R) (hb : ∀ f ∈ 𝔉, Bdd f)
    (hmul : ∀ f ∈ 𝔉, ∀ g ∈ 𝔉, (fun x => f x * g x) ∈ 𝔉)
    (h0 : ∀ f ∈ 𝔉, 0 ≤ ∫ x, f x * f (R x) ∂μ)
    {ι : Type} (s : Finset ι) (y : ι → X → ℝ) (hy : ∀ i ∈ s, y i ∈ 𝔉) (k : ℕ) :
    ∀ f ∈ 𝔉, 0 ≤ ∫ x, f x * f (R x) * (∑ i ∈ s, y i x * y i (R x)) ^ k ∂μ := by
  induction k with
  | zero => intro f hf; simpa using h0 f hf
  | succ k ih =>
    intro f hf
    have hT : Bdd (fun x => ∑ i ∈ s, y i x * y i (R x)) :=
      Bdd.sum s fun i hi => (hb _ (hy i hi)).mul ((hb _ (hy i hi)).comp hR)
    have e : ∀ x, f x * f (R x) * (∑ i ∈ s, y i x * y i (R x)) ^ (k + 1) =
        ∑ i ∈ s, (f x * y i x) * (f (R x) * y i (R x)) * (∑ i ∈ s, y i x * y i (R x)) ^ k := by
      intro x
      rw [pow_succ', ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [e]
    rw [integral_finsetSum]
    · refine Finset.sum_nonneg fun i hi => ?_
      exact ih _ (hmul f hf (y i) (hy i hi))
    · intro i hi
      have hfb := hb f hf
      have hyb := hb _ (hy i hi)
      exact (((hfb.mul hyb).mul ((hfb.comp hR).mul (hyb.comp hR))).mul (hT.pow k)).integrable μ

/-- The series: `0 ≤ ∫ a a∘R exp(κ T)`. -/
theorem pos_exp (hR : Measurable R) (hb : ∀ f ∈ 𝔉, Bdd f)
    (hmul : ∀ f ∈ 𝔉, ∀ g ∈ 𝔉, (fun x => f x * g x) ∈ 𝔉)
    (h0 : ∀ f ∈ 𝔉, 0 ≤ ∫ x, f x * f (R x) ∂μ)
    {ι : Type} (s : Finset ι) (y : ι → X → ℝ) (hy : ∀ i ∈ s, y i ∈ 𝔉) {a : X → ℝ} (ha : a ∈ 𝔉)
    {κ : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ ∫ x, a x * a (R x) * Real.exp (κ * ∑ i ∈ s, y i x * y i (R x)) ∂μ := by
  have hT : Bdd (fun x => ∑ i ∈ s, y i x * y i (R x)) :=
    Bdd.sum s fun i hi => (hb _ (hy i hi)).mul ((hb _ (hy i hi)).comp hR)
  have hab : Bdd (fun x => a x * a (R x)) := (hb a ha).mul ((hb a ha).comp hR)
  obtain ⟨B, hB⟩ := hT.2
  obtain ⟨C, hC⟩ := hab.2
  let E : ℕ → X → ℝ := fun n x =>
    a x * a (R x) * ∑ k ∈ Finset.range n, (κ * ∑ i ∈ s, y i x * y i (R x)) ^ k / (k.factorial : ℝ)
  have hnn : ∀ n, 0 ≤ ∫ x, E n x ∂μ := by
    intro n
    have e : ∀ x, E n x = ∑ k ∈ Finset.range n, κ ^ k / (k.factorial : ℝ) *
        (a x * a (R x) * (∑ i ∈ s, y i x * y i (R x)) ^ k) := by
      intro x
      simp only [E]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
    simp_rw [e]
    rw [integral_finsetSum]
    · refine Finset.sum_nonneg fun k _ => ?_
      rw [integral_const_mul]
      exact mul_nonneg (by positivity) (pos_pow μ R 𝔉 hR hb hmul h0 s y hy k a ha)
    · intro k _
      exact (Bdd.const _).mul (hab.mul (hT.pow k)) |>.integrable μ
  have hlim : Filter.Tendsto (fun n => ∫ x, E n x ∂μ) Filter.atTop
      (nhds (∫ x, a x * a (R x) * Real.exp (κ * ∑ i ∈ s, y i x * y i (R x)) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C * Real.exp (κ * B)) ?_ ?_ ?_ ?_
    · intro n
      refine (hab.1.mul (Finset.measurable_sum _ fun k _ => ?_)).aestronglyMeasurable
      exact (((measurable_const.mul hT.1).pow_const k).div_const _)
    · exact integrable_const _
    · intro n
      refine Filter.Eventually.of_forall fun x => ?_
      have h1 : |∑ k ∈ Finset.range n, (κ * ∑ i ∈ s, y i x * y i (R x)) ^ k / (k.factorial : ℝ)| ≤
          Real.exp (κ * B) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h2 : ∀ k ∈ Finset.range n,
            |(κ * ∑ i ∈ s, y i x * y i (R x)) ^ k / (k.factorial : ℝ)| =
              (κ * |∑ i ∈ s, y i x * y i (R x)|) ^ k / (k.factorial : ℝ) := by
          intro k _
          rw [abs_div, abs_pow, abs_mul, abs_of_nonneg hκ, Nat.abs_cast]
        rw [Finset.sum_congr rfl h2]
        refine (Real.sum_le_exp_of_nonneg (by positivity) n).trans ?_
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hB x) hκ)
      rw [Real.norm_eq_abs, show E n x = a x * a (R x) *
        ∑ k ∈ Finset.range n, (κ * ∑ i ∈ s, y i x * y i (R x)) ^ k / (k.factorial : ℝ) from rfl,
        abs_mul]
      exact mul_le_mul (hC x) h1 (abs_nonneg _) ((abs_nonneg _).trans (hC x))
    · refine Filter.Eventually.of_forall fun x => ?_
      have hs := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (κ * ∑ i ∈ s, y i x * y i (R x))
      rw [← Real.exp_eq_exp_ℝ] at hs
      exact (hs.tendsto_sum_nat).const_mul _
  exact ge_of_tendsto' hlim hnn

end Pos

end YMFlow.M1.LinkRP
