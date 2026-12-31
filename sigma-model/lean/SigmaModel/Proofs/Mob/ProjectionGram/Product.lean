module

public import SigmaModel.Proofs.Mob.ProjectionGram.Matrix
public import SigmaModel.Proofs.Mob.ProjectionGram.Offsets
public import SigmaModel.Proofs.Mob.ProjectionGram.Denom
public import SigmaModel.Proofs.Mob.ProjectionGram.Scales

/-! The recursion on lifted offsets in L5313–L5333. -/

public section

open MeasureTheory Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace SigmaModel.MobProjectionGramAux

noncomputable section

theorem projection_product_zero {n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ)
    (q : Config (MobOffset (L ^ 0)) n) (x : MobOffset (L ^ 0)) :
    mobProjectionProduct ρ c B 0 q x = mobProjection (meanDir q Finset.univ) := by
  rw [mobProjectionProduct]
  have h : ∑ y : MobOffset (L ^ 0), (q y : Amb n) = q x := by
    have : Subsingleton (MobOffset (L ^ 0)) := by simp only [pow_zero]; infer_instance
    rw [Fintype.sum_eq_single x]
    intro y hy
    exact (hy (Subsingleton.elim _ _)).elim
  unfold meanDir
  rw [h]
  simp

theorem projection_product_child {n L j : ℕ} [NeZero L] (hj : j ≠ 0)
    (ρ : ℝ → ℝ) (c : ℝ) (B : ℕ → ℝ) (q : Config (MobOffset (L ^ j)) n)
    (a : MobOffset (L ^ (j - costNextLevel B j))) (x : MobOffset (L ^ costNextLevel B j)) :
    let k := costNextLevel B j
    let z := mobChild (sParent := L ^ j) a x
    let m := ‖mobChildDirections (s := L ^ k) (d := L ^ (j - k)) q‖
    mobProjectionProduct ρ c B j q z =
      (Real.sqrt (B j / B k) / mobDenom ρ c (B j) m) •
        (mobProjectionProduct ρ c B k (fun y => q (mobChild a y)) x *
          mobProjection (meanDir q Finset.univ)) := by
  have hs : L ^ costNextLevel B j * L ^ (j - costNextLevel B j) = L ^ j := by
    rw [← pow_add, Nat.add_sub_of_le (CostAngleSpeed.next_lt hj).le]
  have hd := child_decode hs a x
  dsimp only at hd ⊢
  rw [mobProjectionProduct, dite_eq_right hj]
  dsimp only
  rw [hd.1, hd.2]

theorem product_right_projection {n L : ℕ} [NeZero L] (ρ : ℝ → ℝ) (c : ℝ)
    (B : ℕ → ℝ) (j : ℕ) (q : Config (MobOffset (L ^ j)) n)
    (x : MobOffset (L ^ j)) :
    mobProjectionProduct ρ c B j q x * mobProjection (meanDir q Finset.univ) =
      mobProjectionProduct ρ c B j q x := by
  by_cases hj : j = 0
  · subst j
    rw [projection_product_zero]
    exact projection_sq _ (meanDir_norm_cases _ _)
  · have hs : L ^ costNextLevel B j * L ^ (j - costNextLevel B j) = L ^ j := by
      rw [← pow_add, Nat.add_sub_of_le (CostAngleSpeed.next_lt hj).le]
    obtain ⟨⟨a, y⟩, rfl⟩ := (childEquiv hs).surjective x
    rw [childEquiv_apply hs, projection_product_child hj, smul_mul_assoc, Matrix.mul_assoc,
      projection_sq _ (meanDir_norm_cases _ _)]

theorem meanDir_norm_le {ι : Type*} {n : ℕ} (q : Config ι n) (S : Finset ι) :
    ‖meanDir q S‖ ≤ 1 := by
  rcases meanDir_norm_cases q S with h | h <;> simp [h]

theorem childDirections_norm_le {n s d S : ℕ} [NeZero S]
    (q : Config (MobOffset S) n) : ‖mobChildDirections (s := s) (d := d) q‖ ≤ 1 := by
  unfold mobChildDirections
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_)
  have hh : (∑ a : MobOffset d, ‖meanDir (fun x : MobOffset s =>
      q (mobChild a x)) Finset.univ‖) ≤ ∑ _ : MobOffset d, (1 : ℝ) :=
    Finset.sum_le_sum fun _ _ => meanDir_norm_le _ _
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_mul]
  rw [← pow_two]
  exact inv_mul_le_one

theorem measurable_meanDir {ι : Type*} {n : ℕ} (S : Finset ι) :
    Measurable (fun q : Config ι n => meanDir q S) := by
  have hm : Measurable (fun q : Config ι n => ∑ x ∈ S, (q x : Amb n)) :=
    Finset.measurable_sum _ fun x _ => continuous_subtype_val.measurable.comp
      (measurable_pi_apply x)
  exact hm.norm.inv.smul hm

theorem measurable_projection {n : ℕ} : Measurable (mobProjection : Amb n → _) := by
  apply Continuous.measurable
  unfold mobProjection
  fun_prop

theorem measurable_childDirections {n s d S : ℕ} [NeZero S] :
    Measurable (mobChildDirections (n := n) (s := s) (d := d) (sParent := S)) := by
  unfold mobChildDirections
  have hm : Measurable (fun q : Config (MobOffset S) n => ∑ a : MobOffset d,
      meanDir (fun x : MobOffset s => q (mobChild a x)) Finset.univ) :=
    Finset.measurable_sum _ fun a _ => (measurable_meanDir _).comp
      (Measurable.of_eval fun _ => measurable_pi_apply _)
  exact (measurable_const (a := ((d : ℝ) ^ 2)⁻¹)).smul hm

theorem measurable_product {n L : ℕ} [NeZero L] {ρ : ℝ → ℝ}
    (hρ : IsMobMollifier ρ) (c : ℝ) (B : ℕ → ℝ) (j : ℕ)
    (x : MobOffset (L ^ j)) :
    Measurable (fun q : Config (MobOffset (L ^ j)) n => mobProjectionProduct ρ c B j q x) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j = 0
    · subst j
      simp_rw [projection_product_zero]
      exact measurable_projection.comp (measurable_meanDir _)
    have hs : L ^ costNextLevel B j * L ^ (j - costNextLevel B j) = L ^ j := by
      rw [← pow_add, Nat.add_sub_of_le (CostAngleSpeed.next_lt hj).le]
    obtain ⟨⟨a, y⟩, rfl⟩ := (childEquiv hs).surjective x
    simp_rw [childEquiv_apply hs, projection_product_child hj]
    have hm : Continuous (mobDenom ρ c (B j)) := by
      apply LipschitzWith.continuous (K := 1)
      apply LipschitzWith.of_dist_le_mul
      intro r s
      simpa [Real.dist_eq] using denom_lipschitz hρ c (B j) r s
    have hd := hm.measurable.comp (measurable_childDirections (n := n)
      (s := L ^ costNextLevel B j) (d := L ^ (j - costNextLevel B j))
      (S := L ^ j)).norm
    have hread : Measurable (fun q : Config (MobOffset (L ^ j)) n =>
        fun x : MobOffset (L ^ costNextLevel B j) => q (mobChild a x)) :=
      Measurable.of_eval fun x => measurable_pi_apply (mobChild a x)
    have hchild := (ih _ (CostAngleSpeed.next_lt hj) y).comp hread
    exact (measurable_const.div hd).smul
      (hchild.mul (measurable_projection.comp (measurable_meanDir _)))

end

end SigmaModel.MobProjectionGramAux
