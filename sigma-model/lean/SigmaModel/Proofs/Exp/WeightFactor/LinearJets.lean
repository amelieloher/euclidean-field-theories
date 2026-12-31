module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds

/-! # Finite linear combinations of moving jets (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open LiftFlatScore

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem weighted_jet {I : Type*} (S : Finset I) {r : ℕ} {x : E}
    {a : I → ℝ} {f : I → E → W} {A B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ A) (hf : ∀ i ∈ S, JetAt r (f i) x B) :
    JetAt r (fun z => ∑ i ∈ S, a i • f i z) x ((S.card : ℝ)* (A*B)) := by
  have h := JetAt.sum S (fun i hi => ((hf i hi).smul (a i)).mono
    (mul_le_mul_of_nonneg_right (ha i hi) hB))
  simpa only [Finset.sum_const, nsmul_eq_mul] using h

/-- A finite weighted-sum perturbation retains one small factor per summand. -/
theorem weighted_jet_difference {I : Type*} (S : Finset I) {r : ℕ} {x : E}
    {a a' : I → ℝ} {f f' : I → E → W} {A B t u : ℝ}
    (hB : 0 ≤ B) (hu : 0 ≤ u)
    (ha' : ∀ i ∈ S, ‖a' i‖ ≤ A) (ha : ∀ i ∈ S, ‖a i - a' i‖ ≤ t)
    (hf : ∀ i ∈ S, JetAt r (f i) x B)
    (hff' : ∀ i ∈ S, JetAt r (fun z => f i z - f' i z) x u) :
    JetAt r (fun z => (∑ i ∈ S, a i • f i z) - ∑ i ∈ S, a' i • f' i z) x
      ((S.card : ℝ)*(t*B+A*u)) := by
  have h1 := weighted_jet S hB ha hf
  have h2 := weighted_jet S hu ha' hff'
  have h := h1.add h2
  have he : (fun z => (∑ i ∈ S, a i • f i z) - ∑ i ∈ S, a' i • f' i z) =
      fun z => (∑ i ∈ S, (a i - a' i) • f i z) + ∑ i ∈ S, a' i • (f i z - f' i z) := by
    funext z
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [sub_smul, smul_sub]
    abel
  rw [he]
  convert h using 1
  ring

theorem weighted_jet_coeff_difference {I : Type*} (S : Finset I) {r : ℕ} {x : E}
    {a a' : I → ℝ} {f : I → E → W} {B t : ℝ} (hB : 0 ≤ B)
    (ha : ∀ i ∈ S, ‖a i - a' i‖ ≤ t)
    (hf : ∀ i ∈ S, JetAt r (f i) x B) :
    JetAt r (fun z => (∑ i ∈ S, a i • f i z) - ∑ i ∈ S, a' i • f i z) x
      ((S.card : ℝ)*(t*B)) := by
  simp_rw [← Finset.sum_sub_distrib, ← sub_smul]
  exact weighted_jet S hB ha hf

end SigmaModel.WeightFactor
