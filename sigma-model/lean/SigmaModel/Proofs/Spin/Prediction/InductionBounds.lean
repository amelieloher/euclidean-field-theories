module

public import SigmaModel.Proofs.Spin.Prediction.Basic

/-!
# Bounds for the normalized continuation
L3528–L3533. The two seminorms are estimated before multiplication by the cutoff.
-/

public section

open scoped ENNReal
namespace SigmaModel.SpinPredictionBounds

open Bg SpinContraction

theorem centre_velocity_zero {S : Finset Lattice} {n : ℕ} {o : S}
    {b : ℝ} {q : Config S n} {v : S → Amb n} (hv : SpinVelocity o b q v) :
    v o = 0 := by
  apply norm_eq_zero.mp
  simpa [euclNorm] using (hv o).2

theorem diff_at_good {S : Finset Lattice} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b : ℝ}
    {F : (S → Amb n) → E} (hF : SpinTestNear b F) {q : Config S n}
    (hq : spinGood b 3 q) : DifferentiableAt ℝ F (ambientConfig q) := by
  obtain ⟨U, hU, hdiff, hmem⟩ := hF
  exact (hdiff.contDiffAt (hU.mem_nhds (hmem q hq))).differentiableAt (by norm_num)

theorem normalize_bounds {S : Finset Lattice} {n l : ℕ}
    {b J g u u₁ e e₁ h η a : ℝ} (hn : 2 ≤ n) (ha : 0 < a)
    (hg : 0 < g) (hu : 0 ≤ u) (hu₁ : 0 ≤ u₁) (he : 0 ≤ e) (he₁ : 0 ≤ e₁)
    (hh : 0 ≤ h) (o : S) (U E G : (S → Amb n) → Tensor n l)
    (hU : SpinTestNear b U) (hE : SpinTestNear b E) (hG : ContDiff ℝ 1 G)
    (hU₆ : spinSemi o b J 6 U ≤ ENNReal.ofReal u)
    (hU₁₀ : spinSemi o b J 10 (spinParallel o U) ≤ ENNReal.ofReal u₁)
    (hE₆ : spinSemi o b J 6 E ≤ ENNReal.ofReal e)
    (hE₁₀ : spinSemi o b J 10 (spinParallel o E) ≤ ENNReal.ofReal e₁)
    (hGd : ∀ q : Config S n, ∀ v, SpinVelocity o b q v →
      ‖fderiv ℝ G (ambientConfig q) v‖ ≤ h * g) :
    let R := fun q => a⁻¹ • (U q + E q - η • G q)
    spinSemi o b J 6 R ≤ ENNReal.ofReal ((u + e + |η| * (h * g)) / a) ∧
    spinSemi o b J 10 (spinParallel o R) ≤ ENNReal.ofReal ((u₁ + e₁ + |η| * (h * g)) / a) := by
  dsimp only
  let R := fun q => a⁻¹ • (U q + E q - η • G q)
  have pointwise (q : Config S n) (hq : spinGood b 3 q) (v : S → Amb n)
      (hv : SpinVelocity o b q v) :
      let p := ambientConfig q
      fderiv ℝ R p v = a⁻¹ • (fderiv ℝ U p v + fderiv ℝ E p v - η • fderiv ℝ G p v) ∧
      DifferentiableAt ℝ R p := by
    dsimp only
    have hdu := diff_at_good hU hq
    have hde := diff_at_good hE hq
    have hdg := hG.differentiable (by norm_num) (ambientConfig q)
    have hdiff : DifferentiableAt ℝ (a⁻¹ • (U + E - η • G)) (ambientConfig q) :=
      ((hdu.add hde).sub (hdg.const_smul η)).const_smul _
    refine ⟨?_, hdiff⟩
    change fderiv ℝ (a⁻¹ • (U + E - η • G)) (ambientConfig q) v = _
    rw [fderiv_const_smul ((hdu.add hde).sub (hdg.const_smul η)),
      fderiv_sub (hdu.add hde) (hdg.const_smul η), fderiv_add hdu hde,
      fderiv_const_smul hdg]
    rfl
  have triangle {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (X Y Z : V) (m : ℕ) (w u e : ℝ) (hw : 1 ≤ w)
      (hX : ‖X‖ ≤ u * w ^ m) (hY : ‖Y‖ ≤ e * w ^ m)
      (hZ : ‖Z‖ ≤ h * g) :
      ‖a⁻¹ • (X + Y - η • Z)‖ ≤ ((u + e + |η| * (h * g)) / a) * w ^ m := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    have hhg : 0 ≤ h * g := mul_nonneg hh hg.le
    have hz : |η| * ‖Z‖ ≤ |η| * (h * g) * w ^ m :=
      (mul_le_mul_of_nonneg_left hZ (abs_nonneg η)).trans
        (le_mul_of_one_le_right (mul_nonneg (abs_nonneg η) hhg) (one_le_pow₀ hw))
    have htriangle := (norm_sub_le (X + Y) (η • Z)).trans
      (add_le_add (norm_add_le X Y) (le_of_eq (norm_smul η Z)))
    rw [Real.norm_eq_abs] at htriangle
    refine (mul_le_mul_of_nonneg_left (htriangle.trans
      (add_le_add (add_le_add hX hY) hz)) (inv_nonneg.mpr ha.le)).trans_eq ?_
    ring
  constructor
  · apply seminorm_le_of_real_bound o b J 6 R
    intro q hq v hv
    rw [(pointwise q hq v hv).1]
    have hw : 1 ≤ (spinSize o b J q).toReal := by
      simpa using ENNReal.toReal_mono (size_finite o b J q) (size_one_le o b J q)
    exact triangle _ _ _ 6 _ u e hw (semi_read_real hu hU₆ q hq v hv)
      (semi_read_real he hE₆ q hq v hv) (hGd q v hv)
  · apply seminorm_le_of_real_bound o b J 10 (spinParallel o R)
    intro q hq v hv
    have hv₀ := centre_velocity_zero hv
    have hdu := diff_at_good hU hq
    have hde := diff_at_good hE hq
    have hdg := hG.differentiable (by norm_num) (ambientConfig q)
    have hw : 1 ≤ (spinSize o b J q).toReal := by
      simpa using ENNReal.toReal_mono (size_finite o b J q) (size_one_le o b J q)
    rw [longitudinal_fixed_centre_deriv hn o q R (pointwise q hq v hv).2 v hv₀,
      (pointwise q hq v hv).1, real_inner_smul_left, inner_sub_left, inner_add_left,
      real_inner_smul_left, ← longitudinal_fixed_centre_deriv hn o q U hdu v hv₀,
      ← longitudinal_fixed_centre_deriv hn o q E hde v hv₀]
    apply triangle _ _ _ 10 _ u₁ e₁ hw
    · exact semi_read_real hu₁ hU₁₀ q hq v hv
    · exact semi_read_real he₁ hE₁₀ q hq v hv
    · exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_harmonic_le _ _)).trans (hGd q v hv))

end SigmaModel.SpinPredictionBounds
