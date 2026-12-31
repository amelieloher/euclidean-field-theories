module

public import YMFlow.M2.Proofs.TaylorRules.DTube
public import YMFlow.M2.Proofs.TaylorRules.AE

/-!
# x.taylorrules (d): the insertion commutes with `∫_a^b dθ`

Each derivative `D^n(∫ g_θ dθ)(0)[(f, Y)]` is `∫ D^n g_θ(0)[(f, Y)] dθ` (`slice_integral` on the slice, with the
joint smoothness at the points `(θ, 0)`), continuous in `θ`; with `Y = A ∘ f` the uniform `CoeffBound` gives the
summable majorant `|C| K Π_i w(f_i)`, independent of `θ`, and dominated convergence exchanges `Σ_f` and `∫ dθ`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.TaylorRules

open YMFlow YMFlow.M2 Set MeasureTheory

variable {N : ℕ}

/-- The derivatives of the integral are the integrals of the derivatives. -/
theorem dirDeriv_integral {g : ℝ → Field ℤ (Lie N) → ℝ} {a b : ℝ} (hab : a ≤ b) {n : ℕ}
    (fs : Fin n → Link ℤ) (Ys : Fin n → Lie N)
    (hj : ∀ θ ∈ Icc a b, ContDiffAt ℝ (n + 1 : ℕ)
      (fun p : ℝ × (Fin n → ℝ) => g p.1 (∑ i, p.2 i • atLink (fs i) (Ys i))) (θ, 0)) :
    ContinuousOn (fun θ => dirDeriv (g θ) 0 fs Ys) (Icc a b) ∧
      dirDeriv (fun B => ∫ θ in a..b, g θ B) 0 fs Ys = ∫ θ in a..b, dirDeriv (g θ) 0 fs Ys := by
  obtain ⟨hc, he⟩ := slice_integral hab n hj
  have e1 : ∀ θ, dirDeriv (g θ) 0 fs Ys =
      iteratedFDeriv ℝ n (fun t => g θ (∑ i, t i • atLink (fs i) (Ys i))) 0 (ev n) := by
    intro θ
    simp only [dirDeriv, zero_add]
  have e2 : dirDeriv (fun B => ∫ θ in a..b, g θ B) 0 fs Ys =
      iteratedFDeriv ℝ n (fun t => ∫ θ in a..b, g θ (∑ i, t i • atLink (fs i) (Ys i))) 0 (ev n) := by
    simp only [dirDeriv, zero_add]
  set L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Fin n → ℝ) ℝ (ev n)
  refine ⟨(L.continuous.comp_continuousOn hc).congr fun θ _ => e1 θ, ?_⟩
  rw [e2, he, intervalIntegral_mlm_apply hab hc (ev n)]
  exact intervalIntegral.integral_congr fun θ _ => (e1 θ).symm

/-- A bound by `CoeffBound` and the weights. -/
theorem le_wexp_of_bound {k : ℕ} {v c C K a : ℝ} {x : Pt ℤ} {A : Field ℤ (Lie N)}
    (hKb : ∀ gs : Fin k → Link ℤ,
      Real.exp (-(c * ptDiam (Fin.append ![x] fun i => (gs i).1))) * ∏ i, ‖A (gs i)‖ ≤
        K * ∏ j, wexp a (gs j)) (gs : Fin k → Link ℤ)
    (h : |v| ≤ C * Real.exp (-(c * ptDiam (Fin.append ![x] fun i => (gs i).1))) * ∏ i, ‖A (gs i)‖) :
    |v| ≤ |C| * K * ∏ j, wexp a (gs j) := by
  calc |v| ≤ C * Real.exp (-(c * ptDiam (Fin.append ![x] fun i => (gs i).1))) *
        ∏ i, ‖A (gs i)‖ := h
    _ ≤ |C| * (Real.exp (-(c * ptDiam (Fin.append ![x] fun i => (gs i).1))) *
        ∏ i, ‖A (gs i)‖) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self C)
          (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    _ ≤ |C| * (K * ∏ j, wexp a (gs j)) := mul_le_mul_of_nonneg_left (hKb gs) (abs_nonneg _)
    _ = |C| * K * ∏ j, wexp a (gs j) := by ring

theorem partD : TaylorRules.PartD N := by
  intro g x a b hab hjoint hunif A hA n
  obtain ⟨c, C, hc, hCB⟩ := hunif n
  obtain ⟨K, a', ha, -, hKb⟩ := exp_ptDiam_prod_le hc x hA n
  have hD := fun fs : Fin n → Link ℤ =>
    dirDeriv_integral (g := g) hab fs (fun i => A (fs i)) fun θ hθ => hjoint n fs _ (n + 1) θ hθ
  have hbd : ∀ fs : Fin n → Link ℤ, ∀ θ ∈ Icc a b,
      ‖dirDeriv (g θ) 0 fs fun i => A (fs i)‖ ≤ |C| * K * ∏ j, wexp a' (fs j) :=
    fun fs θ hθ => le_wexp_of_bound hKb fs ((hCB θ hθ).2 fs _)
  have hW := (summable_prod_wexp ha n).mul_left (|C| * K)
  have hS := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun fs θ => dirDeriv (g θ) 0 fs fun i => A (fs i))
    (f := fun θ => ∑' fs : Fin n → Link ℤ, dirDeriv (g θ) 0 fs fun i => A (fs i))
    (μ := volume) (a := a) (b := b)
    (fun fs _ => |C| * K * ∏ j, wexp a' (fs j))
    (fun fs => aesm_of_continuousOn hab (hD fs).1)
    (fun fs => Filter.Eventually.of_forall fun θ hθ => hbd fs θ (mem_Icc_of_uIoc hab hθ))
    (Filter.Eventually.of_forall fun _ _ => hW) intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ hθ =>
      (Summable.of_norm_bounded hW fun fs => hbd fs θ (mem_Icc_of_uIoc hab hθ)).hasSum)
  unfold taylorInsert
  rw [intervalIntegral.integral_const_mul, tsum_congr fun fs => (hD fs).2, hS.tsum_eq]

end YMFlow.M2.Proofs.TaylorRules
