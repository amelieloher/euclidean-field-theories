module

public import SigmaModel.Proofs.Spin.Divergence.WeightArithmetic
public import SigmaModel.Proofs.Spin.Divergence.ResidualBound

/-!
# Uniform smallness of the inverse derivative envelope

L3349–L3356. The weighted Hessian and the coordinate score bound give
a polynomial times squared noise, with constants independent of the period.
-/

public section

open scoped Matrix

namespace SigmaModel.SpinDivergence

open Bg

noncomputable section

theorem inverse_budget {I : Type} [Fintype I] [DecidableEq I]
    (dist : I → I → ℝ) (hd : ∀ i j, 0 ≤ dist i j) (hd₀ : ∀ i, dist i i = 0)
    (hd₂ : ∀ i j k, dist i k ≤ dist i j+dist j k)
    (α c σ b D A B N E F P₀ : ℝ) (k : ℕ)
    (hα : 0 ≤ α) (hc : 0 < c) (hσ : 1 ≤ σ) (hb : 0 < b) (hD : 1 ≤ D)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hN : 0 ≤ N) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hP₀ : 1 ≤ P₀) (hcard : (Fintype.card I : ℝ) ≤ N*σ^20)
    (hlarge : 2/c ≤ σ) (hlog : Real.log b ≤ 2*σ)
    (hw : ∀ i j, spinInverseWeight α σ (dist i j) ≤ A*Real.exp (c*dist i j))
    (K : I → I → ℝ)
    (hker : ∀ j, ∑ i, Real.exp (2*c*dist j i) * (|K i j|+|K j i|) ≤ B)
    (P : Matrix I I ℝ)
    (hProw : ∀ i, ∑ j, spinInverseWeight α σ (dist i j)*|P i j| ≤ P₀) :
    let s := fun _ : I => E*spinNoise b^2*σ^k
    let H : Matrix I I ℝ := fun i j => if dist j i ≤ D*σ^6 then s i
      else F*σ^40*(|K i j|+|K j i|)
    let C := P₀*(N*E*((1+α*D)^10*Real.exp (α*D))+A*B*F) +
      N*E*(1+Real.pi/2)*Real.sqrt P₀
    (∀ i, ∑ j, spinInverseWeight α σ (dist i j)*|spinInverseEnvelope P s H i j| ≤
      C*spinNoise b^2*σ^(k+80)) ∧
    (∑ i, s i*(Real.pi/2)*Real.sqrt (P i i)) ≤ C*spinNoise b^2*σ^(k+80) := by
  intro s H C
  let w := fun i j => spinInverseWeight α σ (dist i j)
  let B₀ := N*E*((1+α*D)^10*Real.exp (α*D))+A*B*F
  let Q := spinNoise b^2*σ^(k+80)
  have hs (i : I) : 0 ≤ s i := by dsimp only [s]; positivity
  have hH (i j : I) : 0 ≤ H i j := by
    change 0 ≤ if dist j i ≤ D*σ^6 then s i else F*σ^40*(|K i j|+|K j i|)
    split
    · exact hs i
    · positivity
  have hw₁ (i j : I) : 1 ≤ w i j := weight_ge_one hα (hd i j)
  have hd' (i : I) : w i i = 1 := by simp [w,hd₀,spinInverseWeight]
  have hdiag (i : I) : P i i ≤ P₀ := by
    have hh := Finset.single_le_sum (f := fun j => w i j*|P i j|)
      (fun j _ => mul_nonneg (zero_le_one.trans (hw₁ i j)) (abs_nonneg _))
      (Finset.mem_univ i)
    rw [hd' i,one_mul] at hh
    exact (le_abs_self _).trans (hh.trans (hProw i))
  have hHcol (j : I) : ∑ i, w j i * H i j ≤ B₀*Q := by
    have h := far_near_column dist hd α c σ b D A B N E F k hα hc hσ hb hD hA hB hN
      hE hF hcard hlarge hlog hw K hker j
    exact h.trans_eq (by dsimp only [B₀,Q]; ring)
  have hsbound (t : ℝ) (ht : 0 ≤ t) :
      ∑ i, s i * t * Real.sqrt (P i i) ≤ N*E*t*Real.sqrt P₀*Q := by
    calc
      _ ≤ ∑ _ : I, E*spinNoise b^2*σ^k*t*Real.sqrt P₀ := by
        apply Finset.sum_le_sum
        intro i _
        dsimp only [s]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hdiag i)) (by positivity)
      _ = (Fintype.card I : ℝ)*(E*spinNoise b^2*σ^k*t*Real.sqrt P₀) := by simp
      _ ≤ (N*σ^20)*(E*spinNoise b^2*σ^k*t*Real.sqrt P₀) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (N*E*t*Real.sqrt P₀)*spinNoise b^2*σ^(k+20) := by rw [pow_add]; ring
      _ ≤ _ := by
        dsimp only [Q]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hσ (show k+20 ≤ k+80 by omega)) (by positivity)
  have hscore := hsbound 1 zero_le_one
  simp only [mul_one] at hscore
  refine ⟨fun i => ?_,?_⟩
  · refine (envelope_weighted_row w (fun i j => (hw₁ i j).trans' zero_le_one) hd'
      (fun i j k => weight_triangle hα (zero_lt_one.trans_le hσ) (hd i j) (hd j k)
        (hd i k) (hd₂ i j k)) P H s P₀ (B₀*Q) (N*E*Real.sqrt P₀*Q)
      (zero_le_one.trans hP₀) hH hs hProw hHcol hscore i).trans ?_
    dsimp only [C,B₀,Q]
    nlinarith [mul_nonneg (show 0 ≤ N*E*Real.sqrt P₀*spinNoise b^2*σ^(k+80) by positivity)
      (by positivity : 0 ≤ Real.pi/2)]
  · refine (hsbound (Real.pi/2) (by positivity)).trans ?_
    dsimp only [C,B₀,Q]
    have h : 0 ≤ P₀*(N*E*((1+α*D)^10*Real.exp (α*D))+A*B*F) := by positivity
    nlinarith [mul_nonneg h (show 0 ≤ spinNoise b^2*σ^(k+80) by positivity),
      mul_nonneg (show 0 ≤ N*E*Real.sqrt P₀ by positivity)
        (show 0 ≤ spinNoise b^2*σ^(k+80) by positivity)]

end

end SigmaModel.SpinDivergence
