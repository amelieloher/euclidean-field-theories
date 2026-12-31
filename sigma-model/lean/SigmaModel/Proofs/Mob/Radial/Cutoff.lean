module

public import SigmaModel.Proofs.Mob.Radial.ShiftTest
public import SigmaModel.Proofs.Mob.Radial.Flow
public import SigmaModel.Proofs.Spin.Cutoff.Closed.SpinCutoff
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Defs.Spin.Divergence

/-!
# Cutoff remainders
L5253. A centered test with seminorm budget d has a global cutoff
extension with a fixed logarithmic cost and one inverse noise factor in its derivative.
-/

public section

namespace SigmaModel.MobRadialBounds

open Bg SpinPredictionBounds
open scoped ENNReal

/-- The cutoff extension at each eligible centre. -/
theorem cutoff_centered (n : ℕ) (hn : 3 ≤ n) (J : ℝ) (hJ : 1 ≤ J) :
    ∃ C b₀ : ℝ, ∃ K : ℕ, 0 < C ∧ 1 < b₀ ∧
    ∀ b ≥ b₀, ∀ o : Lattice,
      let S := spinWindow o (spinRadius 1 b)
      ∀ Y : S, Y.1 = o → ∀ d ≥ (0:ℝ),
      ∀ R : CenteredTest (n := n) (l := 1) Y b J d,
      let f := fun q => spinChordCutoff (descendingCutoff 1 2) b q • R.val q
      SpinCOne f ∧ ∀ q : Config S n,
        ‖f (ambientConfig q)‖ ≤ C * (1+Real.log b)^K * d ∧
        ∀ y, spinSiteDeriv f q y ≤
          ENNReal.ofReal (C * (1+Real.log b)^K * d / spinNoise b) := by
  obtain ⟨_,_,h⟩ := RescaledCutoff.proof 1
  obtain ⟨hχ,hr,h₁,h₂,_⟩ := h 1 2 (by norm_num)
  obtain ⟨C,b₀,K,hC,hb₀,hcut⟩ := SpinCutoff.proof n 1 6 hn le_rfl _ hχ hr h₁ h₂ J hJ
  refine ⟨C,b₀,K,hC,hb₀,?_⟩
  intro b hb o S Y hY d hd R f
  obtain ⟨hnear,hbound⟩ := hcut b hb o Y hY R.val R.near R.equiv R.aligned
  have hbpos : 0 < b := by linarith
  have hg := noise_pos hbpos
  have hlog : 0 ≤ 1+Real.log b := by linarith [Real.log_nonneg (by linarith : 1 ≤ b)]
  refine ⟨hnear,fun q => ?_⟩
  have hh := (hbound q).trans (mul_le_mul_right R.full _)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C * (1+Real.log b)^K)] at hh
  refine ⟨(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_self_add.trans hh),fun y => ?_⟩
  have hsum := ((mul_le_mul_right (Finset.single_le_sum
    (fun z _ => (show 0 ≤ spinSiteDeriv f q z from zero_le)) (Finset.mem_univ y)) _).trans
      le_add_self).trans hh
  have heq : ENNReal.ofReal (C * (1+Real.log b)^K*d) =
      ENNReal.ofReal (spinNoise b) *
        ENNReal.ofReal (C * (1+Real.log b)^K*d / spinNoise b) := by
    rw [← ENNReal.ofReal_mul hg.le]
    congr 1
    field_simp
  rw [heq] at hsum
  exact (ENNReal.mul_le_mul_iff_right
    (ne_of_gt (ENNReal.ofReal_pos.mpr hg)) ENNReal.ofReal_ne_top).1 hsum

/-- Uniform bounds and translation identity for the cutoff tests at all lattice centres. -/
theorem translated_cutoff (n : ℕ) (hn : 3 ≤ n) (J : ℝ) (hJ : 1 ≤ J) :
    ∃ C b₀ : ℝ, ∃ K : ℕ, 0 < C ∧ 1 < b₀ ∧
    ∀ b ≥ b₀, ∀ d ≥ (0:ℝ),
    ∀ R : CenteredTest (n := n) (l := 1) (origin b) b J d,
    ∀ o : Lattice,
      let S := spinWindow o (spinRadius 1 b)
      ∃ F : (S → Amb n) → Tensor n 1, SpinCOne F ∧
        (∀ q : Config S n, ‖F (ambientConfig q)‖ ≤ C*(1+Real.log b)^K*d ∧
          ∀ y, spinSiteDeriv F q y ≤ ENNReal.ofReal (C*(1+Real.log b)^K*d/spinNoise b)) ∧
        ∀ q : Config Lattice n, F (fun y => q y.1) =
          spinChordCutoff (descendingCutoff 1 2) b (fun y : spinWindow 0 (spinRadius 1 b) =>
            (q (y.1+o) : Amb n)) • R.val (fun y => q (y.1+o)) := by
  obtain ⟨C,b₀,K,hC,hb₀,h⟩ := cutoff_centered n hn J hJ
  refine ⟨C,b₀,K,hC,hb₀,?_⟩
  intro b hb d hd R o S
  have hshift : ∀ z : Lattice, z = 0+o →
      ∃ U : CenteredTest (n := n) (l := 1) (⟨z,spinWindow_centre _ _⟩ :
        spinWindow z (spinRadius 1 b)) b J d,
      ∀ q : Config Lattice n, U.val (fun y => q y.1) = R.val (fun y => q (y.1+o)) := by
    intro z hz
    subst z
    refine ⟨R.shift (by omega) _ o,fun q => ?_⟩
    rw [CenteredTest.shift_val]
    rfl
  obtain ⟨U,hU⟩ := hshift o (zero_add o).symm
  obtain ⟨h₁,h₂⟩ := h b hb o ⟨_,spinWindow_centre _ _⟩ rfl d hd U
  refine ⟨_,h₁,h₂,fun q => ?_⟩
  change spinChordCutoff (descendingCutoff 1 2) b (fun y : S => (q y.1 : Amb n)) •
    U.val (fun y => q y.1) = _
  rw [hU]
  have hcut (z : Lattice) (hz : z = 0+o) :
      spinChordCutoff (descendingCutoff 1 2) b (fun y : spinWindow z (spinRadius 1 b) =>
        (q y.1 : Amb n)) =
      spinChordCutoff (descendingCutoff 1 2) b (fun y : spinWindow 0 (spinRadius 1 b) =>
        (q (y.1+o) : Amb n)) := by
    subst z
    exact MobRadialTranslation.cutoff_up 0 o (spinRadius 1 b)
      (descendingCutoff 1 2) b (fun y => (q y : Amb n))
  rw [hcut o (zero_add o).symm]

/-- On the smallest good set the cutoff is exactly one. -/
theorem cutoff_good_one {S : Finset Lattice} {n : ℕ} {b : ℝ}
    (hb : 1 < b) (q : Config S n) (hq : spinGood b 1 q) :
    spinChordCutoff (descendingCutoff 1 2) b (ambientConfig q) = 1 := by
  unfold spinChordCutoff
  apply Finset.prod_eq_one
  intro e he
  have hpos : 0 < spinNoise b * Real.log b^2 :=
    mul_pos (noise_pos (by linarith)) (pow_pos (Real.log_pos hb) _)
  have hh : ‖(q e.2 : Amb n)-q e.1‖ / (spinNoise b * Real.log b^2) ≤ 1 :=
    (div_le_iff₀ hpos).2 (by simpa [one_mul] using hq e he)
  change 1 - Real.smoothTransition ((‖(q e.2 : Amb n)-q e.1‖ /
    (spinNoise b * Real.log b^2)-1)/(2-1)) = 1
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num; linarith),sub_zero]

theorem good_one_three {S : Finset Lattice} {n : ℕ} {b : ℝ}
    (q : Config S n) (h : spinGood b 1 q) : spinGood b 3 q := by
  intro e he
  exact (h e he).trans (by
    have hp : 0 ≤ spinNoise b := by unfold spinNoise; positivity
    nlinarith [mul_nonneg hp (sq_nonneg (Real.log b))])

end SigmaModel.MobRadialBounds
