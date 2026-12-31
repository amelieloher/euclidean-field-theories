module

public import SigmaModel.Statements.Cal.Cancel

/-!
# CalCancelRecur, P2:L4953–4969

The coupled recurrence, solved with the weights (3/4)^i.
-/

public section

namespace SigmaModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

theorem CalCancelRecur.proof : CalCancelRecur.Stmt := by
  intro K hK
  have hpos : 0 < 8*(4*K+1) := by positivity
  refine ⟨1/(8*(4*K+1)),12+20*K,by positivity,by positivity,?_⟩
  intro δ hδ hδ₀ h hh a c hnon ha hc
  let A := fun i : ℕ => (3/4 : ℝ)^i * a i
  let B := fun i : ℕ => (3/4 : ℝ)^i * c i
  have hn : (Finset.range h).Nonempty := ⟨0, Finset.mem_range.mpr hh⟩
  let U := (Finset.range h).sup' hn A
  let V := (Finset.range h).sup' hn B
  have hU i (hi : i < h) : A i ≤ U := Finset.le_sup' A (Finset.mem_range.mpr hi)
  have hV i (hi : i < h) : B i ≤ V := Finset.le_sup' B (Finset.mem_range.mpr hi)
  have hU₀ : 0 ≤ U := le_trans (by simpa [A] using (hnon 0 hh).1) (hU 0 hh)
  have hV₀ : 0 ≤ V := le_trans (by simpa [B] using (hnon 0 hh).2) (hV 0 hh)
  let W := A (h-1)
  have hW : 0 ≤ W := mul_nonneg (by positivity) (hnon (h-1) (by omega)).1
  have hc₀ := (hnon 0 hh).2
  have hcv : ∀ i < h, B i ≤ c 0 + 4*δ*(U+V) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [B, pow_zero, one_mul]
      linarith [mul_nonneg hδ (add_nonneg hU₀ hV₀)]
    | succ i ih =>
      intro hi
      have hi' : i < h := by omega
      have hq : 0 ≤ (3/4 : ℝ)^(i+1) := by positivity
      calc
        B (i+1) ≤ (3/4 : ℝ)^(i+1) * (c i + δ*(a (i+1)+c (i+1))) :=
          mul_le_mul_of_nonneg_left (hc i hi) hq
        _ = (3/4 : ℝ)*B i + δ*(A (i+1)+B (i+1)) := by
          unfold A B
          rw [pow_succ (3/4 : ℝ) i]
          ring
        _ ≤ (3/4 : ℝ)*(c 0 + 4*δ*(U+V)) + δ*(U+V) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih hi') (by norm_num))
            (mul_le_mul_of_nonneg_left (add_le_add (hU _ hi) (hV _ hi)) hδ)
        _ ≤ c 0 + 4*δ*(U+V) := by linarith
  have hvb : V ≤ c 0 + 4*δ*(U+V) :=
    Finset.sup'_le hn B (fun i hi => hcv i (Finset.mem_range.mp hi))
  have hua : U ≤ W + (2/3 : ℝ)*U + (4*K/3)*V := by
    apply Finset.sup'_le hn A
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases hlast : i+1 = h
    · have he : i = h-1 := by omega
      rw [he]
      change W ≤ W + (2/3 : ℝ)*U + (4*K/3)*V
      linarith [mul_nonneg hK hV₀]
    · have hn' : i+1 < h := by omega
      have hq : 0 ≤ (3/4 : ℝ)^i := by positivity
      calc
        A i ≤ (3/4 : ℝ)^i * (a (i+1)/2 + K*c (i+1)) :=
          mul_le_mul_of_nonneg_left (ha i hn') hq
        _ = (2/3 : ℝ)*A (i+1) + (4*K/3)*B (i+1) := by
          unfold A B
          rw [pow_succ (3/4 : ℝ) i]
          ring
        _ ≤ (2/3 : ℝ)*U + (4*K/3)*V :=
          add_le_add (mul_le_mul_of_nonneg_left (hU _ hn') (by norm_num))
            (mul_le_mul_of_nonneg_left (hV _ hn') (by positivity))
        _ ≤ W + (2/3 : ℝ)*U + (4*K/3)*V := by linarith
  have hUV : U+V ≤ 3*W+(4*K+1)*V := by linarith
  have hsmall : 4*δ*(4*K+1) ≤ 1/2 := by
    have hhδ := (le_div_iff₀ hpos).mp hδ₀
    linarith
  have hδ₁ : δ ≤ 1/8 := by nlinarith [mul_nonneg hK hδ]
  have hv' : V ≤ c 0+4*δ*(3*W+(4*K+1)*V) :=
    hvb.trans (add_le_add (le_refl (c 0))
      (mul_le_mul_of_nonneg_left hUV (show 0 ≤ 4*δ by positivity)))
  have ht := mul_le_mul_of_nonneg_right hsmall hV₀
  have ht' := mul_le_mul_of_nonneg_right hδ₁ hW
  have hV' : V ≤ 2*c 0+3*W := by nlinarith
  intro i hi
  calc
    (3/4 : ℝ)^i*(a i+c i) = A i+B i := by unfold A B; ring
    _ ≤ U+V := add_le_add (hU i hi) (hV i hi)
    _ ≤ 3*W+(4*K+1)*V := hUV
    _ ≤ 3*W+(4*K+1)*(2*c 0+3*W) :=
      add_le_add (le_refl (3*W)) (mul_le_mul_of_nonneg_left hV' (by positivity))
    _ ≤ (12+20*K)*(c 0+W) := by
      nlinarith [mul_nonneg hK hc₀, mul_nonneg hK hW]

end
end SigmaModel
