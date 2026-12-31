module

public import SigmaModel.Proofs.Step.LowExpansion.JetPowers

/-! Weighted finite sums of parameter jets for the short matrix paths (L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite support with a nonnegative coefficient majorant controls the norm
of the sum of the jets by the sum of the majorants. -/
theorem jet_weighted_sum {ι : Type} {r : ℕ} {x : E} (S : Finset ι)
    (f : ι → E → F) (a : ι → ℝ) (D : ℝ)
    (hz : ∀ i ∉ S, f i = 0) (hf : ∀ i ∈ S, LiftFlatScore.JetAt r (f i) x (a i * D)) :
    LiftFlatScore.JetAt r (fun z => ∑' i, f i z) x ((∑ i ∈ S, a i) * D) := by
  classical
  have he : (fun z => ∑' i, f i z) = fun z => ∑ i ∈ S, f i z := by
    funext z
    exact tsum_eq_sum fun i hi => by rw [hz i hi]; rfl
  rw [he, Finset.sum_mul]
  exact LiftFlatScore.JetAt.sum S hf

theorem finite_row_entry {A B : Type} (K : A → B → ℝ) (hK : FiniteKernelRows K)
    (R : ℝ) (hR : ∀ a, ∑' b, |K a b| ≤ R) (a : A) (b : B) :
    |K a b| ≤ R := by
  classical
  let S := (hK a).toFinset
  have he : (∑' b, |K a b|) = ∑ b ∈ S, |K a b| := by
    apply tsum_eq_sum
    intro b hb
    have hz : K a b = 0 := by
      by_contra hn
      exact hb ((Set.Finite.mem_toFinset (hK a)).mpr hn)
    simp [hz]
  by_cases hb : b ∈ S
  · exact (Finset.single_le_sum (fun b _ => abs_nonneg (K a b)) hb).trans
      (he ▸ hR a)
  · have hzero : K a b = 0 := by
      by_contra hn
      exact hb ((Set.Finite.mem_toFinset (hK a)).mpr hn)
    rw [hzero, abs_zero]
    exact (tsum_nonneg fun b => abs_nonneg (K a b)).trans (hR a)

/-- The positive convolution of two finite row kernels has the product row mass. -/
theorem abs_convolution_rows {A B C : Type} (K : A → B → ℝ) (L : B → C → ℝ)
    (hK : FiniteKernelRows K) (hL : FiniteKernelRows L) {R S : ℝ}
    (hR : ∀ a, ∑' b, |K a b| ≤ R) (hS : ∀ b, ∑' c, |L b c| ≤ S)
    (hS₀ : 0 ≤ S) (a : A) :
    ∑' c, kerMul (fun a b => |K a b|) (fun b c => |L b c|) a c ≤ R*S := by
  classical
  let U := (hK a).toFinset
  let V := U.biUnion fun b => (hL b).toFinset
  have hzero (b : B) (hb : b ∉ U) : K a b = 0 := by
    by_contra hn
    exact hb ((Set.Finite.mem_toFinset (hK a)).mpr hn)
  have hz (b : B) (hb : b ∈ U) (c : C) (hc : c ∉ V) : L b c = 0 := by
    by_contra hn
    exact hc (Finset.mem_biUnion.mpr ⟨b,hb,(Set.Finite.mem_toFinset (hL b)).mpr hn⟩)
  have he (c : C) : kerMul (fun a b => |K a b|) (fun b c => |L b c|) a c =
      ∑ b ∈ U, |K a b| * |L b c| :=
    tsum_eq_sum fun b hb => by simp [hzero b hb]
  rw [tsum_eq_sum (s := V)]
  · simp only [he]
    rw [Finset.sum_comm]
    calc
      _ = ∑ b ∈ U, |K a b| * (∑ c ∈ V, |L b c|) := by simp only [Finset.mul_sum]
      _ ≤ ∑ b ∈ U, |K a b| * S := by
        apply Finset.sum_le_sum
        intro b hb
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have h : (∑' c, |L b c|) = ∑ c ∈ V, |L b c| :=
          tsum_eq_sum fun c hc => by simp [hz b hb c hc]
        exact h ▸ hS b
      _ = (∑' b, |K a b|) * S := by
        rw [← Finset.sum_mul]
        have h : (∑' b, |K a b|) = ∑ b ∈ U, |K a b| :=
          tsum_eq_sum fun b hb => by simp [hzero b hb]
        rw [h]
      _ ≤ R*S := mul_le_mul_of_nonneg_right (hR a) hS₀
  · intro c hc
    rw [he]
    exact Finset.sum_eq_zero fun b hb => by simp [hz b hb c hc]

end SigmaModel.LowExpansionAux
