module

public import SigmaModel.Statements.Bg.Sphere.DerivativeBounds

/-!
# Uniform bounds through a fixed ambient derivative order

This estimate is shared by the closure rules used at L3883–L3900 and L4016–L4020.


-/

public section

namespace SigmaModel.Bg.ModerateProof

theorem ambientUpTo {T O : Type*} {V W : T → Type*}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, NormedSpace ℝ (V t)]
    [∀ t, NormedAddCommGroup (W t)] [∀ t, NormedSpace ℝ (W t)]
    {b : T → ℝ} {U : ∀ t, Set (V t)} {F : O → ∀ t, V t → W t}
    (hb : ∀ t, 1 ≤ b t) (hF : ModerateAmbient b U F) (r : ℕ) :
    ∃ e : ℕ, ∀ o, ∃ C : ℝ, 1 ≤ C ∧ ∀ t, ∀ v ∈ U t, ∀ i ≤ r,
      ‖iteratedFDerivWithin ℝ i (F o t) (U t) v‖ ≤ C * b t ^ e := by
  classical
  choose e he using hF.2
  choose C hC using he
  let s := Finset.range (r + 1)
  refine ⟨∑ i ∈ s, e i, fun o => ⟨1 + ∑ i ∈ s, C i o, ?_, ?_⟩⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => (hC i o).1.le)
  · intro t v hv i hi
    have his : i ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    have hCi : C i o ≤ 1 + ∑ j ∈ s, C j o :=
      (Finset.single_le_sum (fun j _ => (hC j o).1.le) his).trans
        (le_add_of_nonneg_left zero_le_one)
    have hei : e i ≤ ∑ j ∈ s, e j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) his
    exact ((hC i o).2 t v hv).trans
      (mul_le_mul hCi (pow_le_pow_right₀ (hb t) hei)
        (pow_nonneg (zero_le_one.trans (hb t)) _) ((hC i o).1.le.trans hCi))

end SigmaModel.Bg.ModerateProof
