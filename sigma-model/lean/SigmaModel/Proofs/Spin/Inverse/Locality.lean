module

public import SigmaModel.Proofs.Bg.Gauss2.Inverse.NeumannEnvelope
public import SigmaModel.Statements.Spin.Inverse
public import Mathlib.Tactic.Ring

/-!
# SpinInverseLocality

The spatial weight of L3349 and the locality bound of L3351–L3356 for the
finite Gaussian Neumann inverse.
-/

public section

open scoped Matrix

namespace SigmaModel

private theorem inverse_weight_pos {α σ r : ℝ} (hα : 0 ≤ α) (hr : 0 ≤ r) :
    0 < spinInverseWeight α σ r := by
  unfold spinInverseWeight
  exact mul_pos (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα hr)) _)
    (Real.exp_pos _)

private theorem inverse_weight_triangle {α σ r s t : ℝ} (hα : 0 ≤ α) (hσ : 0 < σ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (h : t ≤ r + s) :
    spinInverseWeight α σ t ≤ spinInverseWeight α σ r * spinInverseWeight α σ s := by
  have ht' : α * t ≤ α * (r + s) := mul_le_mul_of_nonneg_left h hα
  have hpoly : 1 + α * t ≤ (1 + α * r) * (1 + α * s) := calc
    1 + α * t ≤ 1 + α * (r + s) := add_le_add_right ht' 1
    _ ≤ 1 + α * (r + s) + (α * r) * (α * s) :=
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg hα hr) (mul_nonneg hα hs))
    _ = _ := by ring
  have hexp : Real.exp (α * t / σ ^ 6) ≤
      Real.exp (α * r / σ ^ 6) * Real.exp (α * s / σ ^ 6) := by
    rw [← Real.exp_add, ← add_div, ← mul_add]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht' (pow_nonneg hσ.le _))
  unfold spinInverseWeight
  rw [mul_mul_mul_comm, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hα ht)) hpoly _)
    hexp (Real.exp_pos _).le
    (pow_nonneg (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hα hr))
      (add_nonneg zero_le_one (mul_nonneg hα hs))) _)

/-- Moving the observation point costs at most the weight between the two points. -/
private theorem inverse_profile_le {I : Type} [Fintype I] (w : I → I → ℝ)
    (hw : ∀ i j, 0 < w i j) (htri : ∀ i k j, w i j ≤ w i k * w k j)
    (a : I → ℝ) (ha : ∀ j, 0 ≤ a j) (i k : I) :
    ∑ j, (w k j)⁻¹ * a j ≤ w i k * ∑ j, (w i j)⁻¹ * a j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (ha j)
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (hw i j)).mpr
  exact (inv_mul_le_iff₀ (hw k j)).mpr (by simpa only [mul_comm] using htri i k j)

private theorem inverse_weighted_sum_le {I : Type} [Fintype I] (w : I → I → ℝ)
    (b : I → ℝ) (hb : ∀ i j, b j ≤ w i j * b i) (hb0 : ∀ i, 0 ≤ b i)
    (M : Matrix I I ℝ) {A C : ℝ} (hC : 0 ≤ C) (hrow : ∀ i, ∑ j, w i j * |M i j| ≤ A)
    (v : I → ℝ) (hv : ∀ j, v j ≤ C * b j) (i : I) :
    ∑ j, |M i j| * v j ≤ A * (C * b i) := by
  calc
    _ ≤ ∑ j, (w i j * |M i j|) * (C * b i) := by
      refine Finset.sum_le_sum fun j _ => ?_
      calc
        |M i j| * v j ≤ |M i j| * (C * (w i j * b i)) :=
          mul_le_mul_of_nonneg_left ((hv j).trans (mul_le_mul_of_nonneg_left (hb i j) hC))
            (abs_nonneg _)
        _ = _ := by ring
    _ = (∑ j, w i j * |M i j|) * (C * b i) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i) (mul_nonneg hC (hb0 i))

private theorem inverse_mulVec_pow_le {I : Type} [Fintype I] [DecidableEq I]
    (w : I → I → ℝ) (a b : I → ℝ) (hb : ∀ i j, b j ≤ w i j * b i)
    (hb0 : ∀ i, 0 ≤ b i) (ha : ∀ j, |a j| ≤ b j)
    (N : Matrix I I ℝ) {T : ℝ} (hT : 0 ≤ T) (hrow : ∀ i, ∑ j, w i j * |N i j| ≤ T)
    (h : ℕ) (i : I) : |((N ^ h) *ᵥ a) i| ≤ T ^ h * b i := by
  induction h generalizing i with
  | zero => simpa only [pow_zero, Matrix.one_mulVec, one_mul] using ha i
  | succ h ih =>
    rw [pow_succ' N, ← Matrix.mulVec_mulVec]
    calc
      _ ≤ ∑ j, |N i j| * |((N ^ h) *ᵥ a) j| := by
        simpa only [Matrix.mulVec, dotProduct, abs_mul] using
          (Finset.abs_sum_le_sum_abs (fun j => N i j * ((N ^ h) *ᵥ a) j) Finset.univ)
      _ ≤ T * (T ^ h * b i) :=
        inverse_weighted_sum_le w b hb hb0 N (pow_nonneg hT h) hrow _ ih i
      _ = _ := by rw [pow_succ', mul_assoc]

theorem SpinInverseLocality.proof : SpinInverseLocality.Stmt := by
  intro I _ _ d hd hdiag htri α σ hα hσ P m W f a s H A T hP _ hT hW hf hs hH ha
    N w hProw hNrow J z i
  have hw (i j : I) : 0 < w i j := inverse_weight_pos hα.le (hd i j)
  have hsub (i k j : I) : w i j ≤ w i k * w k j :=
    inverse_weight_triangle hα.le hσ (hd i k) (hd k j) (hd i j) (htri i k j)
  have ha0 (j : I) : 0 ≤ a j := (abs_nonneg _).trans (ha 0 j)
  let b (i : I) : ℝ := ∑ j, (w i j)⁻¹ * a j
  have hb (i k : I) : b k ≤ w i k * b i := inverse_profile_le w hw hsub a ha0 i k
  have hb0 (i : I) : 0 ≤ b i :=
    Finset.sum_nonneg fun j _ => mul_nonneg (inv_nonneg.mpr (hw i j).le) (ha0 j)
  have hab (i : I) : |a i| ≤ b i := by
    have hwi : w i i = 1 := by simp [w, hdiag, spinInverseWeight]
    have hsingle := Finset.single_le_sum (f := fun j => (w i j)⁻¹ * a j)
      (fun j _ => mul_nonneg (inv_nonneg.mpr (hw i j).le) (ha0 j)) (Finset.mem_univ i)
    simpa only [hwi, inv_one, one_mul, abs_of_nonneg (ha0 i)] using hsingle
  have hpow := inverse_mulVec_pow_le w a b hb hb0 hab N hT hNrow
  have hfield := Bg.GaussianNeumannEnvelope.proof P m W f a s H hP hW hf hs hH ha
  unfold spinInverse
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ Finset.range (J + 1), A * (T ^ h * b i) := by
      refine Finset.sum_le_sum fun h _ => ?_
      exact ((hfield h).2.2 z i).trans
        (inverse_weighted_sum_le w b hb hb0 P (pow_nonneg hT h) hProw _
          (fun j => (le_abs_self _).trans (hpow h j)) i)
    _ = _ := by simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, b]

end SigmaModel
