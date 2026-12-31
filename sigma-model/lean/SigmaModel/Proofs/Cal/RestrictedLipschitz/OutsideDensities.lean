module

public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Two facts on products

Independent coordinates with their own densities can be removed from an integral which does not
read them, and the difference of two products of bounded factors. Used for
`CalRestrictedLipschitz` (P2:L4803–4807).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalRestrictedLipschitz

/-- The factors outside `K` are probability densities of coordinates which `f` does not read. -/
theorem lintegral_mul_prod_compl {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : Finset I) (f : (I → Ω) → ℝ≥0∞)
    (hf : Measurable f) (hloc : ∀ z z', (∀ i ∈ K, z i = z' i) → f z = f z')
    (q : I → Ω → ℝ) (hq : ∀ i, Measurable (q i)) (hq0 : ∀ i x, 0 ≤ q i x)
    (hqi : ∀ i, Integrable (q i) μ) (hq1 : ∀ i, ∫ x, q i x ∂μ = 1) :
    ∫⁻ z, f z * ENNReal.ofReal (∏ i ∈ Kᶜ, q i (z i)) ∂Measure.pi (fun _ : I => μ) =
      ∫⁻ z, f z ∂Measure.pi (fun _ : I => μ) := by
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨x₀⟩⟩
  · have := μ.eq_zero_of_isEmpty
    have h1 := measure_univ (μ := μ)
    rw [this] at h1
    simp at h1
  set g : (I → Ω) → ℝ≥0∞ := fun z => f z * ENNReal.ofReal (∏ i ∈ Kᶜ, q i (z i)) with hg
  have hgm : Measurable g := by
    refine hf.mul (Measurable.ennreal_ofReal (Finset.measurable_prod _ fun i _ => ?_))
    exact (hq i).comp (measurable_pi_apply i)
  have hunion : K ∪ Kᶜ = Finset.univ := Finset.union_compl K
  have hdis : Disjoint K Kᶜ := disjoint_compl_right
  have hin : ∀ h : (I → Ω) → ℝ≥0∞, Measurable h →
      ∫⁻ z, h z ∂Measure.pi (fun _ : I => μ) =
        (∫⋯∫⁻_K, ∫⋯∫⁻_Kᶜ, h ∂(fun _ => μ) ∂(fun _ => μ)) (fun _ => x₀) := by
    intro h hh
    rw [lintegral_eq_lmarginal_univ (μ := fun _ : I => μ) (fun _ => x₀), ← hunion,
      lmarginal_union _ h hh hdis]
  rw [hin g hgm, hin f hf]
  have key : ∫⋯∫⁻_Kᶜ, g ∂(fun _ => μ) = ∫⋯∫⁻_Kᶜ, f ∂(fun _ => μ) := by
    funext x
    have hfx : ∀ y : (↥(Kᶜ) → Ω), f (Function.updateFinset x Kᶜ y) = f x := by
      intro y
      refine hloc _ _ fun i hi => ?_
      have : i ∉ Kᶜ := fun h => Finset.mem_compl.mp h hi
      simp only [Function.updateFinset, dite_eq_right this]
    have hqx : ∀ y : (↥(Kᶜ) → Ω),
        ∏ i ∈ Kᶜ, q i (Function.updateFinset x Kᶜ y i) = ∏ i : ↥(Kᶜ), q i (y i) := by
      intro y
      rw [← Finset.prod_coe_sort Kᶜ fun i => q i (Function.updateFinset x Kᶜ y i)]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [Function.updateFinset, dite_eq_left i.2, Subtype.coe_eta]
    have h1 : ∫⁻ y : (↥(Kᶜ) → Ω), ENNReal.ofReal (∏ i : ↥(Kᶜ), q i (y i))
        ∂Measure.pi (fun _ : ↥(Kᶜ) => μ) = 1 := by
      have hi : Integrable (fun y : (↥(Kᶜ) → Ω) => ∏ i : ↥(Kᶜ), q i (y i))
          (Measure.pi fun _ : ↥(Kᶜ) => μ) := Integrable.fintype_prod fun i => hqi i
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun y =>
          Finset.prod_nonneg fun i _ => hq0 _ _),
        integral_fintype_prod_eq_prod (fun i : ↥(Kᶜ) => q i),
        Finset.prod_eq_one fun i _ => hq1 _, ENNReal.ofReal_one]
    have h2 : ∫⁻ _ : (↥(Kᶜ) → Ω), f x ∂Measure.pi (fun _ : ↥(Kᶜ) => μ) = f x := by
      rw [lintegral_const, measure_univ, mul_one]
    unfold lmarginal
    simp only [hg, hfx, hqx]
    rw [lintegral_const_mul, h1, h2, mul_one]
    exact (Finset.measurable_prod _ fun i _ =>
      (hq _).comp (measurable_pi_apply i)).ennreal_ofReal
  rw [key]

/-- Two products of factors in `[0, M]`, `1 ≤ M`, which differ factor by factor at most by `e`. -/
theorem abs_prod_sub_prod_le {I : Type*} (s : Finset I) (a b : I → ℝ) {M e : ℝ} (hM : 1 ≤ M)
    (he : 0 ≤ e) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ M) (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ M)
    (h : ∀ i ∈ s, |a i - b i| ≤ e) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ s.card * M ^ s.card * e := by
  classical
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    have hs : ∀ i ∈ s, i ∈ insert x s := fun i hi => Finset.mem_insert_of_mem hi
    have ih' := ih (fun i hi => ha i (hs i hi)) (fun i hi => hb i (hs i hi))
      (fun i hi => h i (hs i hi))
    have hax := ha x (Finset.mem_insert_self x s)
    have hbx := hb x (Finset.mem_insert_self x s)
    have hpa : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg fun i hi => (ha i (hs i hi)).1
    have hpaM : ∏ i ∈ s, a i ≤ M ^ s.card :=
      (Finset.prod_le_prod₀ (fun i hi => (ha i (hs i hi)).1)
        fun i hi => (ha i (hs i hi)).2).trans_eq (by rw [Finset.prod_const])
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    have h1 : |(a x - b x) * ∏ i ∈ s, a i| ≤ M ^ (s.card + 1) * e := by
      rw [abs_mul, abs_of_nonneg hpa, mul_comm (M ^ (s.card + 1))]
      exact mul_le_mul (h x (Finset.mem_insert_self x s))
        (hpaM.trans (pow_le_pow_right₀ hM (Nat.le_succ _))) hpa he
    have h2 : |b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| ≤ s.card * M ^ (s.card + 1) * e := by
      rw [abs_mul, abs_of_nonneg hbx.1]
      refine (mul_le_mul hbx.2 ih' (abs_nonneg _) hM0).trans_eq ?_
      rw [pow_succ]
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    push_cast
    ring

end SigmaModel.CalRestrictedLipschitz
