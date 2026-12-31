module

public import SigmaModel.Proofs.Obs.FreeStep.Amplitude
public import SigmaModel.Proofs.Obs.FreeStep.Principal
public import SigmaModel.Proofs.Obs.FreeStep.Denominators
public import SigmaModel.Proofs.Obs.FreeStep.PeriodicBox
public import SigmaModel.Proofs.Obs.Alias.OneStepAlias

/-!
# Clearing the principal denominator in `FreeStep`

The formulas at L839–L847 and L6690–L6695 give a holomorphic denominator on each box.
Only nonprincipal aliases are divided before the final quotient.
-/

public section

open scoped Matrix

namespace SigmaModel.FreeStep

/-- The covariance term with the pole of the principal alias removed. -/
@[expose] noncomputable def remainder (g : StepGrid) (κ : Lattice → ℝ) (D : Finset Lattice)
    (p : Fin 2 → ℂ) : ℂ := open Classical in
  1 + ∑ a ∈ D.erase 0, amplitudeProduct g (Bg.aliasMomentum g.mat p a) / denominator g κ a p

/-- The denominator after the principal pole is cleared. -/
@[expose] noncomputable def cleared (g : StepGrid) (κ : Lattice → ℝ) (D : Finset Lattice)
    (p : Fin 2 → ℂ) : ℂ :=
  amplitudeProduct g (Bg.aliasMomentum g.mat p 0) + denominator g κ 0 p * remainder g κ D p

/-- The coarse precision on a box where the cleared denominator is nonzero. -/
@[expose] noncomputable def quotientSymbol (g : StepGrid) (κ : Lattice → ℝ) (D : Finset Lattice)
    (p : Fin 2 → ℂ) : ℂ :=
  denominator g κ 0 p / cleared g κ D p

theorem norm_le_five {p : Fin 2 → ℂ} (hp : p ∈ momentumBox 4 (1 / 16)) : ‖p‖ ≤ 5 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  have h := Complex.norm_le_abs_re_add_abs_im (p i)
  exact h.trans (by linarith [(hp.1 i).le, (hp.2 i).le])

theorem nonprincipal_alias_bound (F : FormClass) :
    ∃ N : ℕ, ∀ g : StepGrid, g.IsLawful → N ≤ g.side → ∀ κ, IsForm F κ →
      ∀ D, Bg.IsDigitSet g.matᵀ D → (0 : Lattice) ∈ D →
        ∀ a ∈ D, a ≠ 0 → ∀ p ∈ momentumBox 4 (1 / 16), 1 / 8 ≤ ‖denominator g κ a p‖ := by
  obtain ⟨N, hN⟩ := scaled_denominator_lower F
  refine ⟨N, ?_⟩
  intro g hg hℓ κ hκ D hD h0 a ha ha0 p hp
  let k := Bg.aliasMomentum g.mat p a
  obtain ⟨z, n, hz, he⟩ := shift_to_cube k
  let q := fun i => (z i).re
  let v := fun i => ((z i).im : ℂ) * Complex.I
  have hv0 (i : Fin 2) : (v i).re = 0 := by simp [v]
  have hqv : z = realMomentum q + v := by
    funext i
    exact Complex.re_add_im (z i) |>.symm
  have hred (i : Fin 2) : (k i).re = q i + (n i : ℝ) * (2 * Real.pi) := by
    have hi := congrArg Complex.re (congrFun he i)
    simpa [q, periodShift, mul_comm (n i : ℝ)] using hi
  have hq := nonprincipal_re_lower hg hD h0 ⟨a, ha⟩ ha0 (fun i => (hp.1 i).le) q n hred
  have hv : ‖v‖ ≤ 1 / (8 * (g.side : ℝ)) := by
    have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hi : (k i).im = (z i).im := by
      have hi := congrArg Complex.im (congrFun he i)
      simpa only [Pi.add_apply, Complex.add_im, periodShift_im, add_zero] using hi
    simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, ← hi]
    exact (alias_im_bound hg a (fun j => (hp.2 j).le) i).trans_eq (by field_simp; ring)
  have h := hN g.side hℓ hg.side_pos κ hκ q v hz hv0 hv (by linarith only [hq])
  change 1 / 8 ≤ ‖(g.side : ℂ) ^ 2 * waveSymbol κ k‖
  rw [he, waveSymbol_shift, hqv, norm_mul, norm_pow, Complex.norm_natCast]
  exact h

theorem alias_differentiable (g : StepGrid) (a : Lattice) :
    Differentiable ℂ (fun p => Bg.aliasMomentum g.mat p a) := by
  unfold Bg.aliasMomentum Matrix.mulVec dotProduct
  fun_prop

theorem denominator_differentiable {F : FormClass} {g : StepGrid} {κ : Lattice → ℝ}
    (hg : g.IsLawful) (hκ : IsForm F κ) (hside : 1 / F.rate ≤ (g.side : ℝ)) (a : Lattice) :
    DifferentiableOn ℂ (denominator g κ a) (momentumBox 4 (1 / 16)) := by
  refine ((waveSymbol_of_sums F.rate_pos hκ.decay).1.2.1.comp
    (alias_differentiable g a).differentiableOn ?_).const_mul _
  intro p hp i
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  refine (alias_im_bound hg a (fun j => (hp.2 j).le) i).trans_lt ?_
  rw [div_lt_iff₀ hs]
  have h := (div_le_iff₀ F.rate_pos).mp hside
  linarith only [h]

theorem remainder_bound {g : StepGrid} {A : ℕ → ℝ} {κ : Lattice → ℝ} (hg : g.IsRegular A)
    {D : Finset Lattice} (hD : Bg.IsDigitSet g.matᵀ D) {p : Fin 2 → ℂ}
    (hp : p ∈ momentumBox 4 (1 / 16))
    (hl : ∀ a ∈ D, a ≠ 0 → 1 / 8 ≤ ‖denominator g κ a p‖) :
    ‖remainder g κ D p‖ ≤ 1 + 8 * (Real.exp 1 ^ 2 * max (A 0) 0) := by
  classical
  unfold remainder
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  apply add_le_add le_rfl
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_div]
  calc
    _ ≤ ∑ a ∈ D.erase 0, 8 * ‖amplitudeProduct g (Bg.aliasMomentum g.mat p a)‖ := by
      apply Finset.sum_le_sum
      intro a ha
      have hx := hl a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)
      rw [div_le_iff₀ (by linarith only [hx])]
      have h := mul_le_mul_of_nonneg_right hx
        (show 0 ≤ 8 * ‖amplitudeProduct g (Bg.aliasMomentum g.mat p a)‖ by positivity)
      linarith only [h]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
        norm_nonneg _).trans ?_
      rw [← Finset.sum_coe_sort D (fun a => ‖amplitudeProduct g (Bg.aliasMomentum g.mat p a)‖)]
      exact sum_amplitudeProduct_norm hg hD fun i => (hp.2 i).le

theorem quotient_eq_inverse {g : StepGrid} {κ : Lattice → ℝ} {D : Finset Lattice}
    {p : Fin 2 → ℂ} (h0 : (0 : Lattice) ∈ D) (hd : denominator g κ 0 p ≠ 0) :
    quotientSymbol g κ D p =
      (1 + ∑ a : D, amplitudeProduct g (Bg.aliasMomentum g.mat p a) /
        denominator g κ a p)⁻¹ := by
  classical
  rw [Finset.sum_coe_sort D (fun a => amplitudeProduct g (Bg.aliasMomentum g.mat p a) /
    denominator g κ a p), ← Finset.sum_erase_add D _ h0]
  rw [quotientSymbol, cleared, remainder, ← add_assoc, ← inv_div, add_div]
  congr 1
  rw [mul_comm (denominator g κ 0 p), mul_div_cancel_right₀ _ hd, add_comm]

theorem quotient_real {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hC : g.IsCovariance κ C)
    {D : Finset Lattice} (hD : Bg.IsDigitSet g.matᵀ D) (h0 : (0 : Lattice) ∈ D)
    (p : Fin 2 → ℝ) (hp : latticeSymbol p ≠ 0) :
    quotientSymbol g κ D (realMomentum p) = (formSymbol (g.nextForm C) p : ℂ) := by
  have h := OneStepAlias.proof A F g hg κ C hκ hC D hD p hp
  let k (a : Lattice) := fun i => (Bg.aliasMomentum g.mat (realMomentum p) a i).re
  have hd (a : Lattice) : denominator g κ a (realMomentum p) =
      ((((g.side : ℝ) ^ 2 * formSymbol κ (k a)) : ℝ) : ℂ) := by
    unfold denominator
    rw [← alias_real_im_zero hg.lawful, waveSymbol_real (even_of_turn hκ.turn)
      (summable_abs_of_decay F.rate_pos.le hκ.decay)]
    push_cast
    rfl
  have hn (a : Lattice) : amplitudeProduct g (Bg.aliasMomentum g.mat (realMomentum p) a) =
      (‖amplitude g (realMomentum (k a))‖ ^ 2 : ℝ) := by
    rw [← alias_real_im_zero hg.lawful, amplitudeProduct_real]
  have h0p : 0 < formSymbol κ (k 0) := h.1 ⟨0, h0⟩
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.lawful.side_pos
  rw [quotient_eq_inverse h0 (by rw [hd]; exact_mod_cast
    (mul_pos (sq_pos_of_pos hs) h0p).ne'), ← inv_inv (formSymbol (g.nextForm C) p),
    h.2]
  simp only [hd, hn, amplitude, Complex.ofReal_inv, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_pow, k]

end SigmaModel.FreeStep
