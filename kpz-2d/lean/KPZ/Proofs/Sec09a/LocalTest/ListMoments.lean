module

public import KPZ.Proofs.Sec09a.LocalTest.ListConditioning
public import KPZ.Proofs.Sec09a.LocalTest.ListVariance
import KPZ.Proofs.Sec09a.LocalTest.CovarianceStability
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Conditional centring and variance for the finite test list

The last assertion of Step 4 of the proof of Lemma 9.10 follows by freezing
the list and applying the deterministic second-moment bound.
-/

open Filter MeasureTheory ProbabilityTheory Set

namespace KPZ.LocalTest

/-- Step 4 with the variance input supplied by the fixed-list estimate. -/
public theorem list_condMoments {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H N : MeasurableSpace Ω}
    (hH : H ≤ mΩ) (hN : N ≤ mΩ) (hind : Indep H N P)
    {α : Type*} [Countable α] (K : Ω → Finset α)
    (hK : ∀ S, MeasurableSet[H] {ω | K ω = S}) {n : ℕ} (hcard : ∀ ω, (K ω).card ≤ n)
    (g : α → Ω → ℝ) (hg : ∀ i, Measurable[N] (g i))
    {A V : ℝ} (hA : 0 ≤ A) (hgA : ∀ i ω, |g i ω| ≤ A)
    (hmean : ∀ i, (∫ ω, g i ω ∂P) = 0)
    (hvar : ∀ ω, (∫ ω', (∑ i ∈ K ω, g i ω') ^ 2 ∂P) ≤ V) :
    let X := fun ω => ∑ i ∈ K ω, g i ω
    Measurable[mΩ] X ∧ (∀ ω, |X ω| ≤ n * A) ∧ Integrable X P ∧ Integrable (fun ω => X ω ^ 2) P ∧
      condExp H P X =ᵐ[P] 0 ∧ condExp H P (fun ω => X ω ^ 2) ≤ᵐ[P] (fun _ => V) := by
  let : MeasurableSpace Ω := mΩ
  let G (S : Finset α) (ω : Ω) := ∑ i ∈ S, g i ω
  let X (ω : Ω) := G (K ω) ω
  have hG (S : Finset α) : Measurable[N] (G S) := by
    let : MeasurableSpace Ω := N
    exact Finset.measurable_sum S (fun i _ => hg i)
  have hM : Measurable X := by
    have hF : Measurable (fun p : Ω × Ω => G (K p.1) p.2) :=
      measurable_countable_choice K (fun S => hH _ (hK S)) G
        (fun S => (hG S).mono hN le_rfl)
    exact hF.comp (measurable_id.prodMk measurable_id)
  have hbound (ω : Ω) : |X ω| ≤ n * A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h := Finset.sum_le_sum (s := K ω) (fun i _ => hgA i ω)
    have hn : ((K ω).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard ω
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right hn hA)
  have hGI (i : α) : Integrable (g i) P :=
    Integrable.of_bound ((hg i).mono hN le_rfl).aestronglyMeasurable A
      (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hgA i ω)
  have hI : Integrable X P := Integrable.of_bound hM.aestronglyMeasurable _ (Eventually.of_forall
    fun ω => by simpa only [Real.norm_eq_abs] using hbound ω)
  have hI₂ : Integrable (fun ω => X ω ^ 2) P :=
    Integrable.of_bound (hM.pow_const 2).aestronglyMeasurable ((n * A) ^ 2) (Eventually.of_forall
      fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound ω) _)
  have hcentr := condExp_frozen_family hH hN hind K hK G hG hI
  have hvar' := condExp_frozen_family hH hN hind K hK (fun S ω => G S ω ^ 2)
    (fun S => (hG S).pow_const 2) hI₂
  refine ⟨hM, hbound, hI, hI₂, hcentr.trans (Eventually.of_forall fun ω => ?_),
    hvar'.mono fun ω hω => hω.le.trans (hvar ω)⟩
  change (∫ ω', ∑ i ∈ K ω, g i ω' ∂P) = 0
  rw [integral_finsetSum _ (fun i _ => hGI i)]
  simp only [hmean, Finset.sum_const_zero]

end KPZ.LocalTest
