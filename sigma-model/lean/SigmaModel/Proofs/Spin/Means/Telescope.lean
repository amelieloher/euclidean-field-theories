module

public import SigmaModel.Proofs.Spin.Means.Geometry
public import SigmaModel.Statements.Spin.Assembly

/-!
# Averaged history telescope
L3516 and L3620. The pathwise identity keeps the exact alignment coefficients
inside the descendant average.
-/

public section

namespace SigmaModel.SpinMeanProof

open Classical
open scoped BigOperators

noncomputable section

/-- Evaluate a relative-depth test on a history of terminal depth k+h. -/
def historyTest {n l k : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (D : SpinPredictionData n l g b k) (X : TorusChain) (h m : ℕ) (x : Lattice)
    (q : X.LocHistory (k+h) n) : Tensor n l :=
  if hm : m ≤ h then D.eval (X.per (k+m)) m x (q ⟨k+m, by omega⟩) else 0

theorem historyTest_at {n l k : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (D : SpinPredictionData n l g b k) (X : TorusChain) {h m : ℕ} (hm : m ≤ h)
    (x : Lattice) (q : X.LocHistory (k+h) n) :
    historyTest D X h m x q = D.eval (X.per (k+m)) m x (q ⟨k+m, by omega⟩) := by
  simp [historyTest, hm]

theorem historyTest_zero {n l k h : ℕ} {g : ℕ → StepGrid} {b B : ℕ → ℝ}
    {C : ℕ → Lattice → Lattice → ℝ} {A : ℝ} {d : ℕ}
    {D : SpinPredictionData n l g b k} (ht : SpinPredictionTests C B (k+h) A d D)
    (X : TorusChain) (x : Lattice) (q : X.LocHistory (k+h) n) :
    historyTest D X h 0 x q = harmonic l (q ⟨k, by omega⟩ ((X.per k).proj x)) := by
  have hx : x ∈ spinPredWindow g b k 0 x := spinWindow_centre x _
  have he := (ht 0 (by omega) x).2.2.1 rfl
    (spinRestrict (X.per k) (spinPredWindow g b k 0 x) (q ⟨k, by omega⟩)) ⟨x,hx⟩ rfl
  simpa [historyTest, SpinPredictionData.eval, spinRestrict] using he

/-- An arithmetic average of the pathwise telescopes, with the common
normalization Z. -/
theorem average_telescope {ι : Type*} {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : Finset ι) (hS : S.Nonempty) (F : ℕ → ι → E)
    (a : ℕ → ι → ℝ) (h : ℕ) (Z : ℝ) (U : E) :
    let w := fun m x => (∏ i ∈ Finset.range m, a i x) / Z
    Z⁻¹ • ((S.card : ℝ)⁻¹ • ∑ x ∈ S, F 0 x) - U =
      (S.card : ℝ)⁻¹ • ∑ x ∈ S, (w h x • F h x - U) +
        ∑ m ∈ Finset.range h, (averageCoefficients S (w m)).sum
          (fun x c => c • (F m x - a m x • F (m+1) x)) := by
  intro w
  have ht (x : ι) : Z⁻¹ • F 0 x =
      w h x • F h x + ∑ m ∈ Finset.range h, w m x • (F m x - a m x • F (m+1) x) := by
    have ht := congrArg ((Z⁻¹ : ℝ) • ·) (spin_prediction_telescope (fun i => F i x)
      (fun i => a i x) h)
    simpa only [smul_add, Finset.smul_sum, smul_smul, w, div_eq_mul_inv,
      mul_comm Z⁻¹] using ht
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  have hU : (S.card : ℝ)⁻¹ • ∑ _x ∈ S, U = U := by
    rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  calc
    _ = (S.card : ℝ)⁻¹ • (∑ x ∈ S, (Z⁻¹ • F 0 x)) - U := by
      rw [← Finset.smul_sum, smul_comm]
    _ = (S.card : ℝ)⁻¹ • (∑ x ∈ S, (w h x • F h x +
          ∑ m ∈ Finset.range h, w m x • (F m x - a m x • F (m+1) x))) - U := by
      simp_rw [ht]
    _ = _ := by
      have hcoeff (m : ℕ) : (averageCoefficients S (w m)).sum
          (fun x c => c • (F m x - a m x • F (m+1) x)) =
          (S.card : ℝ)⁻¹ • ∑ x ∈ S, w m x • (F m x - a m x • F (m+1) x) := by
        rw [averageCoefficients_sum S (w m) (fun x c => c • (F m x - a m x • F (m+1) x))
          (fun _ => zero_smul ℝ _), Finset.smul_sum]
        simp only [mul_smul]
      simp_rw [hcoeff]
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := S) (t := Finset.range h),
        smul_add, Finset.smul_sum (s := Finset.range h), Finset.sum_sub_distrib, smul_sub, hU]
      abel

end

end SigmaModel.SpinMeanProof
