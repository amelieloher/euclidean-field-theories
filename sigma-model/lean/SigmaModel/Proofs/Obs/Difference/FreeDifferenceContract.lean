module

public import SigmaModel.Statements.Obs.Difference
public import SigmaModel.Proofs.Obs.Alias.OneStepAlias
public import SigmaModel.Proofs.Obs.FreeStep.Grid

/-! FreeDifferenceContract, the inverse symbol contraction at L6779–L6784. -/

public section

open scoped Matrix

namespace SigmaModel

open FreeStep

private theorem alias_nonzero {g : StepGrid} (hg : g.IsLawful)
    (p : Fin 2 → ℝ) (hp : latticeSymbol p ≠ 0) (a : Lattice) :
    latticeSymbol (fun i => (Bg.aliasMomentum g.mat (realMomentum p) a i).re) ≠ 0 := by
  let k : Fin 2 → ℝ := fun i => (Bg.aliasMomentum g.mat (realMomentum p) a i).re
  intro hk
  have hcos (i : Fin 2) : Real.cos (k i) = 1 := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) =>
      show 0 ≤ 2 - 2 * Real.cos (k i) by linarith [Real.cos_le_one (k i)]).mp hk
    linarith [hz i (Finset.mem_univ i)]
  choose n hn using fun i => (Real.cos_eq_one_iff (k i)).mp (hcos i)
  apply hp
  unfold latticeSymbol
  apply Finset.sum_eq_zero
  intro i _
  have he := real_relation_after_shift hg (realMomentum p) a n 0
    (fun j => by simpa only [Pi.zero_apply, zero_add] using (hn j).symm) i
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, realMomentum,
    Complex.ofReal_re] at he
  have hpi : p i = (-(a - g.matᵀ *ᵥ n) i : ℤ) * (2 * Real.pi) := by
    push_cast
    linarith
  rw [hpi, Real.cos_int_mul_two_pi]
  norm_num

private theorem real_parseval {A : ℕ → ℝ} {g : StepGrid} (hg : g.IsRegular A)
    {D : Finset Lattice} (hD : Bg.IsDigitSet g.matᵀ D) (p : Fin 2 → ℝ) :
    (∑ a : D, ‖Bg.blockAmplitude g.block (fun x => g.weight x)
      (Bg.aliasMomentum g.mat (realMomentum p) a)‖ ^ 2) =
      (g.side : ℝ) ^ 2 * ∑ x ∈ g.block, g.weight x ^ 2 := by
  have hN : g.block.card = g.side ^ 2 := by
    rw [(Bg.GridDigits.proof g.mat (grid_det_ne hg.lawful)).2 g.block
      (block_digits hg.lawful), grid_det hg.lawful]
    simp
  have h := ((Bg.BlockFourier.proof g.mat g.block D (grid_det_ne hg.lawful)
    (block_digits hg.lawful) hD).2.2 (realMomentum p)).2.2.1
      (fun x => (g.weight x : ℂ))
  unfold Bg.blockAmplitude
  rw [h, ← alias_real_im_zero hg.lawful p 0]
  simp only [norm_mul, wave_real_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, hN, Nat.cast_pow]
  rw [Finset.sum_coe_sort g.block (fun x => g.weight x ^ 2)]

theorem FreeDifferenceContract.proof : FreeDifferenceContract.Stmt := by
  intro A F g hg κ κ' C C' t ht hκ hκ' hC hC' hd p hp
  have hdet : g.matᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact grid_det_ne hg.lawful
  obtain ⟨D, hD⟩ := (Bg.GridDigits.proof g.matᵀ hdet).1
  let k (a : D) : Fin 2 → ℝ := fun i => (Bg.aliasMomentum g.mat (realMomentum p) a i).re
  let w (a : D) := ‖Bg.blockAmplitude g.block (fun x => g.weight x)
    (Bg.aliasMomentum g.mat (realMomentum p) a)‖ ^ 2 / (g.side : ℝ) ^ 2
  have hside : (0 : ℝ) < g.side := by exact_mod_cast hg.lawful.side_pos
  have h1 := (OneStepAlias.proof A F g hg κ C hκ hC D hD p hp).2
  have h2 := (OneStepAlias.proof A F g hg κ' C' hκ' hC' D hD p hp).2
  change (formSymbol (g.nextForm C) p)⁻¹ = 1 + ∑ a : D,
    ‖Bg.blockAmplitude g.block (fun x => g.weight x) (realMomentum (k a))‖ ^ 2 /
      ((g.side : ℝ) ^ 2 * formSymbol κ (k a)) at h1
  change (formSymbol (g.nextForm C') p)⁻¹ = 1 + ∑ a : D,
    ‖Bg.blockAmplitude g.block (fun x => g.weight x) (realMomentum (k a))‖ ^ 2 /
      ((g.side : ℝ) ^ 2 * formSymbol κ' (k a)) at h2
  simp only [k, alias_real_im_zero hg.lawful, ← div_div] at h1 h2
  change (formSymbol (g.nextForm C) p)⁻¹ =
    1 + ∑ a : D, w a / formSymbol κ (k a) at h1
  change (formSymbol (g.nextForm C') p)⁻¹ =
    1 + ∑ a : D, w a / formSymbol κ' (k a) at h2
  change |(formSymbol (g.nextForm C) p)⁻¹ - (formSymbol (g.nextForm C') p)⁻¹| ≤ _
  rw [h1, h2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  simp only [div_eq_mul_inv, ← mul_sub]
  calc
    _ ≤ ∑ a : D, |w a * ((formSymbol κ (k a))⁻¹ - (formSymbol κ' (k a))⁻¹)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : D, w a * t := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul, abs_of_nonneg (show 0 ≤ w a by dsimp [w]; positivity)]
      exact mul_le_mul_of_nonneg_left (hd (k a) (alias_nonzero hg.lawful p hp a))
        (by dsimp [w]; positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ ht
      dsimp only [w]
      rw [← Finset.sum_div, real_parseval hg hD p, mul_div_cancel_left₀ _
        (pow_ne_zero 2 hside.ne')]
      exact weight_sq_sum hg

end SigmaModel
