module

public import SigmaModel.Proofs.Obs.Grid.Geometry
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import SigmaModel.Proofs.Bg.Kernels.Fourier.BlockFourier

/-!
Grid geometry, normalized weights, and aliases for `FreeStep` (L804–L845, L6672–L6695).
The block digit proof adapts `SigmaModel/Proofs/Obs/Alias/OneStepAlias.lean`
from the same sigma-model repository, with no separate licence.
-/

public section

open scoped Matrix

namespace SigmaModel.FreeStep

variable {g : StepGrid} {A : ℕ → ℝ}

theorem grid_det (hg : g.IsLawful) : g.mat.det = (g.side : ℤ) ^ 2 := by
  rw [Matrix.det_fin_two, ← hg.norm_sq]
  simp [StepGrid.mat]
  ring

theorem grid_det_ne (hg : g.IsLawful) : g.mat.det ≠ 0 := by
  rw [grid_det hg]
  have hs : (g.side : ℤ) ≠ 0 := by exact_mod_cast hg.side_pos.ne'
  exact pow_ne_zero _ hs

theorem block_digits (hg : g.IsLawful) : Bg.IsDigitSet g.mat g.block := by
  have hi (t : g.block × Lattice) : g.index (g.mat *ᵥ t.2 + t.1.val) = t.2 := by
    rw [add_comm, hg.index_add, (ObsGrid.mem_block_iff_index hg _).mp t.1.property, zero_add]
  constructor
  · intro a b hab
    have he : a.2 = b.2 := (hi a).symm.trans ((congrArg g.index hab).trans (hi b))
    refine Prod.ext (Subtype.ext ?_) he
    change g.mat *ᵥ a.2 + a.1.val = g.mat *ᵥ b.2 + b.1.val at hab
    rw [← he] at hab
    exact add_left_cancel hab
  · intro x
    let z := x - g.mat *ᵥ g.index x
    have hz : z + g.mat *ᵥ g.index x = x := sub_add_cancel _ _
    have hidx := hg.index_add z (g.index x)
    rw [hz] at hidx
    have hzero : g.index z = 0 := add_right_cancel (hidx.symm.trans (zero_add _).symm)
    exact ⟨(⟨z, (ObsGrid.mem_block_iff_index hg _).mpr hzero⟩, g.index x),
      (add_comm _ _).trans hz⟩

theorem weight_nonneg (hg : g.IsRegular A) (x : Lattice) : 0 ≤ g.weight x := by
  unfold StepGrid.weight StepGrid.rawWeight
  refine div_nonneg ?_ hg.mass_pos.le
  split
  · exact mul_nonneg (hg.bump.nonneg _) (hg.bump.nonneg _)
  · exact le_rfl

theorem weight_sum (hg : g.IsRegular A) : ∑ x ∈ g.block, g.weight x = 1 := by
  simp only [StepGrid.weight, ← Finset.sum_div, div_self hg.mass_pos.ne']

theorem coord_bound_of_weight_ne (hg : g.IsRegular A) {x : Lattice} (hx : g.weight x ≠ 0)
    (i : Fin 2) : |g.coord x i| ≤ 0.14 := by
  by_contra! h
  apply hx
  fin_cases i
  · change 0.14 < |g.coord x 0| at h
    simp [StepGrid.weight, StepGrid.rawWeight, hg.bump.support _ h]
  · change 0.14 < |g.coord x 1| at h
    simp [StepGrid.weight, StepGrid.rawWeight, hg.bump.support _ h]

theorem weight_sq_sum (hg : g.IsRegular A) :
    ∑ x ∈ g.block, g.weight x ^ 2 ≤ A 0 / (g.side : ℝ) ^ 2 := by
  calc
    _ ≤ ∑ x ∈ g.block, (A 0 / (g.side : ℝ) ^ 2) * g.weight x :=
      Finset.sum_le_sum fun x _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hg.weight_le x) (weight_nonneg hg x)
    _ = _ := by rw [← Finset.mul_sum, weight_sum hg, mul_one]

theorem digits_containing_zero (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det ≠ 0) :
    ∃ D : Finset Lattice, Bg.IsDigitSet W D ∧ (0 : Lattice) ∈ D := by
  classical
  obtain ⟨D, hD⟩ := (Bg.GridDigits.proof W hW).1
  obtain ⟨⟨d, y⟩, hdy⟩ := hD.2 0
  change W *ᵥ y + d.val = 0 at hdy
  let e := Equiv.addRight (W *ᵥ y)
  let D' := D.map e.toEmbedding
  have hd : (0 : Lattice) ∈ D' := Finset.mem_map.mpr ⟨d, d.property, by
    change d.val + W *ᵥ y = 0
    rw [add_comm, hdy]⟩
  refine ⟨D', ?_, hd⟩
  let ed : D ≃ D' := Finset.equivMap e.toEmbedding D
  let E : D × Lattice ≃ D' × Lattice := ed.prodCongr (Equiv.subRight y)
  have he (t : D × Lattice) : W *ᵥ (E t).2 + ((E t).1 : Lattice) = W *ᵥ t.2 + t.1 := by
    change W *ᵥ (t.2 - y) + (t.1.val + W *ᵥ y) = W *ᵥ t.2 + t.1.val
    rw [Matrix.mulVec_sub]
    abel
  have hh : (fun t : D × Lattice => W *ᵥ (E t).2 + ((E t).1 : Lattice)) =
      fun t : D × Lattice => W *ᵥ t.2 + t.1.val := funext he
  unfold Bg.IsDigitSet
  refine (Function.Bijective.of_comp_iff _ E.bijective).mp ?_
  change Function.Bijective (fun t : D × Lattice => W *ᵥ (E t).2 + ((E t).1 : Lattice))
  rw [hh]
  exact hD

theorem alias_eq (hg : g.IsLawful) (p : Fin 2 → ℂ) (a : Lattice) :
    let s : ℂ := (g.side : ℂ) ^ 2
    let v i := p i + (2 * Real.pi : ℝ) * (a i : ℂ)
    Bg.aliasMomentum g.mat p a =
      ![((g.re : ℂ) * v 0 - (g.im : ℂ) * v 1) / s,
        ((g.im : ℂ) * v 0 + (g.re : ℂ) * v 1) / s] := by
  dsimp only
  let M := g.matᵀ.map (fun z : ℤ => (z : ℂ))
  have hdet : M.det ≠ 0 := by
    dsimp [M]
    rw [← Int.cast_det, Matrix.det_transpose]
    exact_mod_cast grid_det_ne hg
  have hn : (g.re : ℂ) ^ 2 + (g.im : ℂ) ^ 2 = (g.side : ℂ) ^ 2 := by
    exact_mod_cast hg.norm_sq
  apply Matrix.mulVec_injective_of_det_ne_zero hdet
  change M *ᵥ (M⁻¹ *ᵥ _) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]
  have hs' : (g.side : ℂ) ≠ 0 := by exact_mod_cast hg.side_pos.ne'
  funext i
  fin_cases i
  · simp [M, StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hs']
    linear_combination -hn * (p 0 + 2 * (Real.pi : ℂ) * (a 0 : ℂ))
  · simp [M, StepGrid.mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hs']
    linear_combination -hn * (p 1 + 2 * (Real.pi : ℂ) * (a 1 : ℂ))

private theorem alias_side_cast (s : ℕ) :
    (s : ℂ) ^ 2 = (((s : ℝ) ^ 2 : ℝ) : ℂ) := by simp

theorem alias_im_bound (hg : g.IsLawful) {p : Fin 2 → ℂ} (a : Lattice)
    {b : ℝ} (hb : ∀ i, |(p i).im| ≤ b) (i : Fin 2) :
    |(Bg.aliasMomentum g.mat p a i).im| ≤ 2 * b / (g.side : ℝ) := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hb0 := (abs_nonneg (p 0).im).trans (hb 0)
  have hre := (ObsGrid.coeff_le hg).1
  have him := (ObsGrid.coeff_le hg).2
  have h₀ :
      (Bg.aliasMomentum g.mat p a 0).im =
        ((g.re : ℝ) * (p 0).im - (g.im : ℝ) * (p 1).im) / (g.side : ℝ) ^ 2 := by
    rw [alias_eq hg, alias_side_cast]
    simp only [Matrix.cons_val_zero, Complex.div_ofReal_im, Complex.mul_im, Complex.sub_im,
      Complex.intCast_re, Complex.intCast_im, Complex.add_im, Complex.ofReal_im, mul_zero,
      zero_mul, add_zero]
  have h₁ :
      (Bg.aliasMomentum g.mat p a 1).im =
        ((g.im : ℝ) * (p 0).im + (g.re : ℝ) * (p 1).im) / (g.side : ℝ) ^ 2 := by
    rw [alias_eq hg, alias_side_cast]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.div_ofReal_im,
      Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.add_im, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero]
  have he : (2 * b / (g.side : ℝ)) * (g.side : ℝ) ^ 2 = 2 * (g.side : ℝ) * b := by
    field_simp
  fin_cases i
  · change |(Bg.aliasMomentum g.mat p a 0).im| ≤ _
    rw [h₀, abs_div, abs_of_nonneg (sq_nonneg (g.side : ℝ)), div_le_iff₀ (sq_pos_of_pos hs), he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h0 := mul_le_mul hre (hb 0) (abs_nonneg _) hs.le
    have h1 := mul_le_mul him (hb 1) (abs_nonneg _) hs.le
    linarith
  · change |(Bg.aliasMomentum g.mat p a 1).im| ≤ _
    rw [h₁, abs_div, abs_of_nonneg (sq_nonneg (g.side : ℝ)), div_le_iff₀ (sq_pos_of_pos hs), he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h0 := mul_le_mul him (hb 0) (abs_nonneg _) hs.le
    have h1 := mul_le_mul hre (hb 1) (abs_nonneg _) hs.le
    linarith

theorem alias_real_im_zero (hg : g.IsLawful) (p : Fin 2 → ℝ) (a : Lattice) :
    realMomentum (fun i => (Bg.aliasMomentum g.mat (realMomentum p) a i).re) =
      Bg.aliasMomentum g.mat (realMomentum p) a := by
  funext i
  apply Complex.ext
  · simp
  · have h := alias_im_bound hg a (p := realMomentum p) (b := 0) (fun j => by simp) i
    have h' : (Bg.aliasMomentum g.mat (realMomentum p) a i).im = 0 := by simpa using h
    simpa using h'.symm

private theorem ineq_real_dot (g : StepGrid) (p : Fin 2 → ℝ) (x : Lattice) (hg : g.IsLawful) :
    let k := fun i => (Bg.aliasMomentum g.mat (realMomentum p) 0 i).re
    ∑ i, k i * ((x i : ℝ) - g.centre 0 i) = ∑ i, p i * g.coord x i := by
  dsimp only
  rw [Fin.sum_univ_two, Fin.sum_univ_two, alias_eq hg]
  obtain ⟨h₀, h₁⟩ := ObsGrid.coord_formulas g x
  rw [h₀, h₁]
  rw [alias_side_cast]
  simp only [realMomentum, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.div_ofReal_re,
    Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.add_re, sub_zero]
  ring

/-- On the real cube the centered principal phases keep the average bounded below. -/
theorem principal_amplitude_lower (hg : g.IsRegular A) (p : Fin 2 → ℝ)
    (hp : ∀ i, |p i| ≤ 4) :
    (1 / 4 : ℝ) ≤ ‖Bg.blockAmplitude g.block (fun x => g.weight x)
      (Bg.aliasMomentum g.mat (realMomentum p) 0)‖ := by
  let k := fun i => (Bg.aliasMomentum g.mat (realMomentum p) 0 i).re
  let c := ∑ i, k i * g.centre 0 i
  rw [← alias_real_im_zero hg.lawful p 0]
  change _ ≤ ‖Bg.blockAmplitude g.block (fun x => g.weight x) (realMomentum k)‖
  let e := Complex.exp (Complex.I * (-c : ℝ))
  have he : ‖e‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have h := Complex.re_le_norm
    (e * Bg.blockAmplitude g.block (fun x => g.weight x) (realMomentum k))
  rw [norm_mul, he, one_mul] at h
  refine le_trans ?_ h
  unfold Bg.blockAmplitude
  rw [Finset.mul_sum, Complex.re_sum]
  have hre (x : g.block) :
      (e * ((g.weight x : ℂ) * Bg.latticeWave (realMomentum k) x)).re =
        g.weight x * Real.cos (∑ i, p i * g.coord x i) := by
    rw [mul_left_comm e, wave_real_phase, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
      mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
    congr 2
    have hd := ineq_real_dot g p x hg.lawful
    simp only [Fin.sum_univ_two, mul_sub] at hd ⊢
    dsimp [c]
    simp only [Fin.sum_univ_two]
    linarith only [hd]
  simp_rw [hre]
  calc
    _ = ∑ x : g.block, g.weight x * (1 / 4) := by
      rw [← Finset.sum_mul, Finset.sum_coe_sort g.block, weight_sum hg, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : g.weight x = 0
      · simp [hx]
      · let t := ∑ i, p i * g.coord x i
        have hphase : |t| ≤ 28 / 25 := by
          dsimp [t]
          rw [Fin.sum_univ_two]
          refine (abs_add_le _ _).trans ?_
          simp only [abs_mul]
          have hbound (i : Fin 2) : |p i| * |g.coord x i| ≤ 4 * 0.14 :=
            mul_le_mul (hp i) (coord_bound_of_weight_ne hg hx i) (abs_nonneg _) (by norm_num)
          linarith only [hbound 0, hbound 1]
        apply mul_le_mul_of_nonneg_left _ (weight_nonneg hg x)
        have ht := pow_le_pow_left₀ (abs_nonneg _) hphase 2
        rw [sq_abs] at ht
        linarith only [ht, Real.one_sub_sq_div_two_le_cos (x := t)]

theorem alias_mulVec (hg : g.IsLawful) (p : Fin 2 → ℂ) (a : Lattice) :
    (g.matᵀ.map (fun u : ℤ => (u : ℂ))) *ᵥ Bg.aliasMomentum g.mat p a =
      fun i => p i + (2 * Real.pi : ℝ) * (a i : ℂ) := by
  let M := g.matᵀ.map (fun u : ℤ => (u : ℂ))
  have hdet : M.det ≠ 0 := by
    dsimp [M]
    rw [← Int.cast_det, Matrix.det_transpose]
    exact_mod_cast grid_det_ne hg
  change M *ᵥ (M⁻¹ *ᵥ _) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

theorem alias_real_relation (hg : g.IsLawful) (p : Fin 2 → ℂ) (a : Lattice) (i : Fin 2) :
    (∑ j, (g.mat j i : ℝ) * (Bg.aliasMomentum g.mat p a j).re) =
      (p i).re + (a i : ℝ) * (2 * Real.pi) := by
  have h := congrArg Complex.re (congrFun (alias_mulVec hg p a) i)
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
    Complex.re_sum, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, zero_mul, mul_zero, sub_zero,
    mul_comm (2 * Real.pi)] using h

theorem real_relation_after_shift (hg : g.IsLawful) (p : Fin 2 → ℂ) (a n : Lattice)
    (q : Fin 2 → ℝ)
    (hq : ∀ i, (Bg.aliasMomentum g.mat p a i).re = q i + (n i : ℝ) * (2 * Real.pi))
    (i : Fin 2) :
    (∑ j, (g.mat j i : ℝ) * q j) =
      (p i).re + ((a - g.matᵀ *ᵥ n) i : ℝ) * (2 * Real.pi) := by
  have h := alias_real_relation hg p a i
  simp_rw [hq] at h
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at *
  push_cast
  simp only [Fin.sum_univ_two] at h ⊢
  linarith only [h]

theorem mat_transpose_abs_bound (hg : g.IsLawful) (q : Fin 2 → ℝ) (i : Fin 2) :
    |∑ j, (g.mat j i : ℝ) * q j| ≤ 2 * (g.side : ℝ) * ‖q‖ := by
  have he (j : Fin 2) : |(g.mat j i : ℝ)| ≤ g.side := by
    obtain ⟨hr, hm⟩ := ObsGrid.coeff_le hg
    fin_cases j <;> fin_cases i <;> simp [StepGrid.mat, hr, hm]
  rw [Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  have hq (j : Fin 2) : |q j| ≤ ‖q‖ := by simpa using norm_le_pi_norm q j
  have h j := mul_le_mul (he j) (hq j) (abs_nonneg _) (Nat.cast_nonneg g.side)
  linarith [h 0, h 1]

theorem nonprincipal_re_lower (hg : g.IsLawful) {D : Finset Lattice}
    (hD : Bg.IsDigitSet g.matᵀ D) (h0 : (0 : Lattice) ∈ D) (a : D)
    (ha : a.val ≠ 0) {p : Fin 2 → ℂ} (hp : ∀ i, |(p i).re| ≤ 4)
    (q : Fin 2 → ℝ) (n : Lattice)
    (hq : ∀ i, (Bg.aliasMomentum g.mat p a i).re = q i + (n i : ℝ) * (2 * Real.pi)) :
    1 ≤ (g.side : ℝ) * ‖q‖ := by
  have hne : a.val - g.matᵀ *ᵥ n ≠ 0 := by
    intro hz
    have he : g.matᵀ *ᵥ n + (⟨0, h0⟩ : D).val = g.matᵀ *ᵥ (0 : Lattice) + a.val := by
      simpa using (sub_eq_zero.mp hz).symm
    have hd_inj : Function.Injective (fun t : D × Lattice => g.matᵀ *ᵥ t.2 + t.1.val) :=
      hD.1
    have hh := hd_inj (a₁ := (⟨0, h0⟩, n)) (a₂ := (a, 0)) he
    exact ha (congrArg (fun t : D × Lattice => t.1.val) hh).symm
  obtain ⟨i, hi⟩ : ∃ i, (a.val - g.matᵀ *ᵥ n) i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  let d := (a.val - g.matᵀ *ᵥ n) i
  have hd : (1 : ℝ) ≤ |(d : ℝ)| := by
    have hdn : d ≠ 0 := hi
    have hdpos : (0 : ℤ) < |d| := abs_pos.mpr hdn
    have : (1 : ℤ) ≤ |d| := by omega
    exact_mod_cast this
  have he := real_relation_after_shift hg p a.val n q hq i
  have hm := mat_transpose_abs_bound hg q i
  have ht := abs_sub (∑ j, (g.mat j i : ℝ) * q j) (p i).re
  rw [he, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at ht
  rw [← he] at ht
  linarith [mul_le_mul_of_nonneg_right hd Real.two_pi_pos.le, hp i, Real.pi_gt_three]

end SigmaModel.FreeStep
