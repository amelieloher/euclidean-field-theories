module

public import SigmaModel.Proofs.Del.SampleMollification.Lattice
public import SigmaModel.Proofs.Del.SampleMollification.Convolution
public import SigmaModel.Proofs.Del.SampleMollification.Normalize

/-!
# The mollification of one sample in its window
Pointwise estimates for `DelSampleMollification.Stmt` (P2:L4461–4474) at the points
whose cell is well inside the window on which all chords are small.
-/

@[expose] public section

namespace SigmaModel.DelSampleMollification

open Compact Stiff Del MeasureTheory Set
open scoped RealInnerProductSpace

variable {R : ℕ} [NeZero R] {ρ : E2 → ℝ} {g δ : ℝ} {o : Site R R} {q : Spins R 3} {M0 M : ℤ}

/-- The data of one sample: a mollifier, the spacing, and the small chords. -/
structure Window (ρ : E2 → ℝ) (g δ : ℝ) (o : Site R R) (q : Spins R 3) (M0 M : ℤ) :
    Prop where
  mol : SmoothMollifier ρ
  pos : 0 < g
  le_one : g ≤ 1
  flat : Flat o q M δ
  room : M0+4 ≤ M
  nonneg : 0 ≤ M0
  small : 12*δ ≤ 1

/-- The cell of y has index of size at most M0. -/
def Near (g : ℝ) (M0 : ℤ) (y : E2) : Prop := |⌊y 0/g⌋| ≤ M0 ∧ |⌊y 1/g⌋| ≤ M0

/-- The cells of y' and y are equal or neighbours. -/
def Adjacent (g : ℝ) (y' y : E2) : Prop :=
  |⌊y' 0/g⌋ - ⌊y 0/g⌋| ≤ 1 ∧ |⌊y' 1/g⌋ - ⌊y 1/g⌋| ≤ 1

theorem adjacent_self (g : ℝ) (y : E2) : Adjacent g y y := by simp [Adjacent]

theorem adjacent_shift (hg : 0 < g) (y : E2) {x : E2} (hx : ‖x‖ < 1) :
    Adjacent g (y-g • x) y := by
  have key : ∀ i : Fin 2, |⌊(y-g • x) i/g⌋ - ⌊y i/g⌋| ≤ 1 := by
    intro i
    have hi : |x i| ≤ 1 := (PiLp.norm_apply_le x i).trans hx.le
    rw [abs_le] at hi
    have e : (y-g • x) i/g = y i/g - x i := by
      simp [sub_div, mul_div_cancel_left₀ _ hg.ne']
    have h1 : ⌊y i/g - x i⌋ ≤ ⌊y i/g⌋ + 1 := by
      rw [← Int.floor_add_one]
      exact Int.floor_mono (by linarith [hi.1])
    have h2 : ⌊y i/g⌋ - 1 ≤ ⌊y i/g - x i⌋ := by
      rw [← Int.floor_sub_one]
      exact Int.floor_mono (by linarith [hi.2])
    rw [e, abs_le]
    omega
  exact ⟨key 0, key 1⟩

variable (W : Window ρ g δ o q M0 M)
include W

omit [NeZero R] in
theorem Window.delta_nonneg : 0 ≤ δ := by
  have hM : |(0:ℤ)| ≤ M := by
    have := W.room
    have := W.nonneg
    rw [abs_zero]; omega
  exact (norm_nonneg _).trans (W.flat 0 0 hM hM 0)

private theorem Window.value {y y' : E2} (hy : Near g M0 y) (h : Adjacent g y' y) :
    ‖affineField g o q y' - q (node o ⌊y 0/g⌋ ⌊y 1/g⌋)‖ ≤ 6*δ := by
  have hr := W.room
  unfold Near at hy
  unfold Adjacent at h
  set m := ⌊y 0/g⌋
  set n := ⌊y 1/g⌋
  set m' := ⌊y' 0/g⌋ with hm'
  set n' := ⌊y' 1/g⌋ with hn'
  rw [abs_le, abs_le] at hy
  rw [abs_le, abs_le] at h
  have b : ∀ k : ℤ, -(M0+1) ≤ k → k ≤ M0+2 → |k| ≤ M := fun k h1 h2 =>
    abs_le.mpr (by have := W.nonneg; omega)
  have m'b : |m'| ≤ M := b _ (by omega) (by omega)
  have n'b : |n'| ≤ M := b _ (by omega) (by omega)
  have h1 : ‖affineField g o q y' - q (node o m' n')‖ ≤ 4*δ := by
    rw [affineField_floor, ← hm', ← hn']
    refine norm_cell_sub_corner_le _ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ (W.flat _ _ m'b n'b 0)
      (W.flat _ _ m'b n'b 1) ?_
    rw [← node_top]
    exact W.flat _ _ m'b (b _ (by omega) (by omega)) 0
  have h2 := W.flat.norm_sub_le m'b n'b (b m (by omega) (by omega))
    (b n (by omega) (by omega))
  have c : ∀ a c : ℤ, -1 ≤ a-c ∧ a-c ≤ 1 → |(a:ℝ)-c| ≤ 1 := by
    intro a c h
    have : |a-c| ≤ 1 := abs_le.mpr h
    exact_mod_cast this
  have h3 := h2.trans (mul_le_mul_of_nonneg_right
    (add_le_add (c _ _ h.1) (c _ _ h.2)) W.delta_nonneg)
  have := norm_sub_le_norm_sub_add_norm_sub (affineField g o q y') (q (node o m' n'))
    (q (node o m n))
  linarith

theorem Window.average_near {y : E2} (hy : Near g M0 y) :
    ‖average ρ g (affineField g o q) y - q (node o ⌊y 0/g⌋ ⌊y 1/g⌋)‖ ≤ 6*δ := by
  have hc : Continuous fun x : E2 => affineField g o q (y-g • x) :=
    (lipschitzWith_affineField W.pos o q).continuous.comp
      (continuous_const.sub (continuous_id.const_smul g))
  refine norm_average_sub_le W.mol hc.aestronglyMeasurable
    (fun x => norm_affineField_le_one _ _ _ _) (Filter.Eventually.of_forall fun x hx => ?_)
  exact W.value hy (adjacent_shift W.pos y hx)

theorem Window.norm_average {y : E2} (hy : Near g M0 y) :
    1/2 ≤ ‖average ρ g (affineField g o q) y‖ ∧ ‖average ρ g (affineField g o q) y‖ ≤ 1 ∧
      1 - ‖average ρ g (affineField g o q) y‖ ≤ 6*δ := by
  have h1 : ‖average ρ g (affineField g o q) y‖ ≤ 1 :=
    norm_average_le W.mol (Filter.Eventually.of_forall fun _ _ =>
      norm_affineField_le_one _ _ _ _)
  have h2 := W.average_near hy
  have h3 := norm_sub_norm_le (q (node o ⌊y 0/g⌋ ⌊y 1/g⌋) : Amb 3)
    (average ρ g (affineField g o q) y)
  rw [norm_sub_rev, norm_spin_val] at h3
  have := W.small
  exact ⟨by linarith, h1, by linarith⟩

theorem Window.average_sub_value {y : E2} (hy : Near g M0 y) :
    ‖average ρ g (affineField g o q) y - affineField g o q y‖ ≤ 12*δ := by
  have h1 := W.average_near hy
  have h2 := W.value hy (adjacent_self g y)
  rw [norm_sub_rev] at h2
  have := norm_sub_le_norm_sub_add_norm_sub (average ρ g (affineField g o q) y)
    (q (node o ⌊y 0/g⌋ ⌊y 1/g⌋)) (affineField g o q y)
  linarith

omit W in
/-- The derivative at a generic point of a cell adjacent to that of y. -/
theorem grad_adjacent (hg : 0 < g) {y y' : E2} (h : Adjacent g y' y) (hy' : Generic g y')
    (a : Fin 2) :
    ∃ i j : ℤ, (⌊y 0/g⌋-1 ≤ i ∧ i ≤ ⌊y 0/g⌋+2) ∧ (⌊y 1/g⌋-1 ≤ j ∧ j ≤ ⌊y 1/g⌋+2) ∧
      fderiv ℝ (affineField g o q) y' (EuclideanSpace.single a 1) =
        g⁻¹ • diff q a (node o i j) := by
  obtain ⟨i, j, hi, hj, e⟩ := fderiv_affineField_generic hg o q hy' a
  unfold Adjacent at h
  rw [abs_le, abs_le] at h
  exact ⟨i, j, by omega, by omega, e⟩

omit [NeZero R] in
private theorem Window.index_bound {y : E2} (hy : Near g M0 y) {i j : ℤ}
    (hi : ⌊y 0/g⌋-1 ≤ i ∧ i ≤ ⌊y 0/g⌋+2) (hj : ⌊y 1/g⌋-1 ≤ j ∧ j ≤ ⌊y 1/g⌋+2) :
    |i| ≤ M ∧ |j| ≤ M ∧ |⌊y 0/g⌋| ≤ M ∧ |⌊y 1/g⌋| ≤ M := by
  have := W.room
  unfold Near at hy
  rw [abs_le, abs_le] at hy
  simp only [abs_le]
  omega

theorem Window.norm_grad {y y' : E2} (hy : Near g M0 y) (h : Adjacent g y' y)
    (hy' : Generic g y') (a : Fin 2) :
    ‖fderiv ℝ (affineField g o q) y' (EuclideanSpace.single a 1)‖ ≤ δ/g := by
  obtain ⟨i, j, hi, hj, e⟩ := grad_adjacent (o := o) (q := q) W.pos h hy' a
  obtain ⟨bi, bj, -, -⟩ := W.index_bound hy hi hj
  rw [e, norm_smul, norm_inv, Real.norm_of_nonneg W.pos.le, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (W.flat i j bi bj a) W.pos.le

theorem Window.inner_grad {y y' : E2} (hy : Near g M0 y) (h : Adjacent g y' y)
    (hy' : Generic g y') (a : Fin 2) {v : Amb 3}
    (hv : ‖v - q (node o ⌊y 0/g⌋ ⌊y 1/g⌋)‖ ≤ 6*δ) :
    |⟪v, fderiv ℝ (affineField g o q) y' (EuclideanSpace.single a 1)⟫| ≤ 11*δ^2/g := by
  obtain ⟨i, j, hi, hj, e⟩ := grad_adjacent (o := o) (q := q) W.pos h hy' a
  obtain ⟨bi, bj, bm, bn⟩ := W.index_bound hy hi hj
  rw [e, inner_smul_right, abs_mul, abs_of_nonneg (inv_nonneg.mpr W.pos.le), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ W.pos.le
  set s := node o i j with hs
  set p := node o ⌊y 0/g⌋ ⌊y 1/g⌋ with hp
  have hd : ‖diff q a s‖ ≤ δ := W.flat i j bi bj a
  have mid : ⟪(q s : Amb 3) + (1/2 : ℝ) • diff q a s, diff q a s⟫ = 0 := by
    have e1 : (q s : Amb 3) + (1/2 : ℝ) • diff q a s =
        (1/2 : ℝ) • ((q (s+latticeStep a) : Amb 3) + q s) := by
      rw [diff]; module
    rw [e1, inner_smul_left, diff, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_spin_val, norm_spin_val,
      real_inner_comm (q s : Amb 3)]
    simp
  have c : ∀ a c : ℤ, c-1 ≤ a → a ≤ c+2 → |(c:ℝ)-a| ≤ 2 := by
    intro a c h1 h2
    have : |c-a| ≤ 2 := abs_le.mpr (by omega)
    exact_mod_cast this
  have h2 : ‖(q p : Amb 3) - q s‖ ≤ 4*δ := by
    refine (W.flat.norm_sub_le bm bn bi bj).trans ?_
    have := mul_le_mul_of_nonneg_right (add_le_add (c _ _ hi.1 hi.2) (c _ _ hj.1 hj.2))
      W.delta_nonneg
    linarith
  have h3 : ‖v - ((q s : Amb 3) + (1/2 : ℝ) • diff q a s)‖ ≤ 11*δ := by
    have e1 : v - ((q s : Amb 3) + (1/2 : ℝ) • diff q a s) =
        (v - q p) + ((q p : Amb 3) - q s) - (1/2 : ℝ) • diff q a s := by abel
    have h4 : ‖(1/2 : ℝ) • diff q a s‖ ≤ δ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith [norm_nonneg (diff q a s)]
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le (v - q p) ((q p : Amb 3) - q s)
    linarith
  have e2 : ⟪v, diff q a s⟫ =
      ⟪v - ((q s : Amb 3) + (1/2 : ℝ) • diff q a s), diff q a s⟫ := by
    rw [inner_sub_left, mid, sub_zero]
  rw [e2]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have := mul_le_mul h3 hd (norm_nonneg _) (by linarith [W.delta_nonneg])
  nlinarith

/-- The derivative of the average. -/
noncomputable def averageDeriv (ρ : E2 → ℝ) (g : ℝ) (o : Site R R) (q : Spins R 3) (y : E2) :
    E2 →L[ℝ] Amb 3 :=
  average ρ g (fderiv ℝ (affineField g o q)) y

omit W in
theorem hasFDerivAt_sample_average (hρ : SmoothMollifier ρ) (hg : 0 < g) (y : E2) :
    HasFDerivAt (average ρ g (affineField g o q)) (averageDeriv ρ g o q y) y :=
  hasFDerivAt_average hρ hg.ne' (lipschitzWith_affineField hg o q)
    (norm_affineField_le_one g o q) y

omit W in
theorem norm_fderiv_sample_le (hg : 0 < g) (y : E2) :
    ‖fderiv ℝ (affineField g o q) y‖ ≤ 12/g := by
  refine (norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_affineField hg o q)).trans_eq ?_
  exact Real.coe_toNNReal _ (by positivity)

omit W in
theorem averageDeriv_apply (hρ : SmoothMollifier ρ) (hg : 0 < g) (y v : E2) :
    averageDeriv ρ g o q y v =
      ∫ x, ρ x • fderiv ℝ (affineField g o q) (y-g • x) v := by
  have hi : Integrable fun x => ρ x • fderiv ℝ (affineField g o q) (y-g • x) :=
    integrable_mollifier_smul hρ ((measurable_fderiv ℝ _).stronglyMeasurable.comp_measurable
      (measurable_const.sub (measurable_const_smul g))).aestronglyMeasurable
      (fun x => norm_fderiv_sample_le hg _)
  exact ContinuousLinearMap.integral_apply hi v

omit W in
theorem ae_generic_shift (hg : 0 < g) (y : E2) : ∀ᵐ x : E2, Generic g (y-g • x) :=
  (quasiMeasurePreserving_shift hg.ne' y).ae (ae_generic g)

theorem Window.norm_averageDeriv_apply {y : E2} (hy : Near g M0 y) (a : Fin 2) :
    ‖averageDeriv ρ g o q y (EuclideanSpace.single a 1)‖ ≤ δ/g := by
  rw [averageDeriv_apply W.mol W.pos]
  refine norm_average_le W.mol ?_
  filter_upwards [ae_generic_shift W.pos y] with x hx h1
  exact W.norm_grad hy (adjacent_shift W.pos y h1) hx a

theorem Window.inner_averageDeriv {y : E2} (hy : Near g M0 y) (a : Fin 2) :
    |⟪average ρ g (affineField g o q) y,
      averageDeriv ρ g o q y (EuclideanSpace.single a 1)⟫| ≤ 11*δ^2/g := by
  set v := average ρ g (affineField g o q) y with hv
  have hi : Integrable fun x =>
      ρ x • fderiv ℝ (affineField g o q) (y-g • x) (EuclideanSpace.single a 1) :=
    integrable_mollifier_smul W.mol ((measurable_fderiv_apply_const ℝ _ _).comp
      (measurable_const.sub (measurable_const_smul g))).aestronglyMeasurable
      (C := 12/g*‖(EuclideanSpace.single a 1 : E2)‖) (fun x =>
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_fderiv_sample_le W.pos _) (norm_nonneg _)))
  rw [averageDeriv_apply W.mol W.pos, ← innerSL_apply_apply ℝ,
    ← (innerSL ℝ v).integral_comp_comm hi]
  simp only [map_smul, innerSL_apply_apply]
  rw [← Real.norm_eq_abs]
  refine norm_average_le W.mol ?_
  filter_upwards [ae_generic_shift W.pos y] with x hx h1
  rw [Real.norm_eq_abs]
  exact W.inner_grad hy (adjacent_shift W.pos y h1) hx a (W.average_near hy)

omit W in
theorem mollifiedField_eq (h : E2 → Amb 3) :
    mollifiedField ρ g h = fun y => hat (average ρ g h y) := rfl

theorem Window.average_ne {y : E2} (hy : Near g M0 y) :
    average ρ g (affineField g o q) y ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (W.norm_average hy).1)

theorem Window.hasFDerivAt_mollified {y : E2} (hy : Near g M0 y) :
    HasFDerivAt (mollifiedField ρ g (affineField g o q))
      ((hatDeriv (average ρ g (affineField g o q) y)).comp (averageDeriv ρ g o q y)) y := by
  rw [mollifiedField_eq]
  exact (hasFDerivAt_hat (W.average_ne hy)).comp y
    (hasFDerivAt_sample_average W.mol W.pos y)

theorem Window.norm_fderiv_mollified_apply {y : E2} (hy : Near g M0 y) (v : E2) :
    ‖fderiv ℝ (mollifiedField ρ g (affineField g o q)) y v‖ ≤
      2*‖averageDeriv ρ g o q y v‖ := by
  rw [(W.hasFDerivAt_mollified hy).fderiv, ContinuousLinearMap.comp_apply]
  exact norm_hatDeriv_apply_le (W.norm_average hy).1 _

/-- The normalisation changes the derivative little. -/
theorem Window.grad_normalise {y : E2} (hy : Near g M0 y) (a : Fin 2) :
    ‖fderiv ℝ (mollifiedField ρ g (affineField g o q)) y (EuclideanSpace.single a 1) -
      averageDeriv ρ g o q y (EuclideanSpace.single a 1)‖ ≤ 56*δ^2/g := by
  obtain ⟨h1, h2, h3⟩ := W.norm_average hy
  rw [(W.hasFDerivAt_mollified hy).fderiv, ContinuousLinearMap.comp_apply]
  refine (norm_hatDeriv_apply_sub_le h1 h2 _).trans ?_
  have a1 := W.norm_averageDeriv_apply hy a
  have a2 := W.inner_averageDeriv hy a
  have a3 := mul_le_mul (mul_le_mul_of_nonneg_left h3 zero_le_two) a1 (norm_nonneg _)
    (by linarith [W.delta_nonneg])
  have e : 2*(6*δ)*(δ/g) + 4*(11*δ^2/g) = 56*δ^2/g := by ring
  linarith

end SigmaModel.DelSampleMollification
