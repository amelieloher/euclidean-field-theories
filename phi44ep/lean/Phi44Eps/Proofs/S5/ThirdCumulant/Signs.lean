module

public import Phi44Eps.Defs.S5.Moments
import Phi44Eps.Proofs.S5.Field.Derivatives
import Phi44Eps.Proofs.S5.Signs.Normalisation
import Phi44Eps.Proofs.S5.Signs.SignSum
import Phi44Eps.Proofs.S5.ThirdCumulant.Contrast
import Phi44Eps.Proofs.S5.ThirdCumulant.Formula
import Phi44Eps.Proofs.S5.ThirdCumulant.FourCopies
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The inequality of Griffiths, Hurst and Sherman for the Ising model

Paper `paper/phi44eps.tex`, line 960, for signs in a field `h ≥ 0`. The mean of a product of three contrasts over four independent copies is a negative multiple of the third cumulant
(`sum_contrast` in `Contrast.lean`). In the coordinates `α, β, γ, δ` of `FourCopies.lean` the weight of the four copies is the exponential of a combination of monomials with nonnegative
coefficients, and the product of the contrasts is a combination of monomials `βγδ`. So the third cumulant is not positive. It is the derivative of the covariance in the field.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ThirdCumulant

/-! ### Signs in a nonnegative field -/

variable {X : Type} [Fintype X]

/-- Four configurations of signs, site by site and copy by copy. -/
private def copies : (X → FourSigns) ≃ (Fin 4 → X → ℤˣ) where
  toFun s i x := ![(s x).1, (s x).2.1, (s x).2.2.1, (s x).2.2.2] i
  invFun z x := (z 0 x, z 1 x, z 2 x, z 3 x)
  left_inv _ := rfl
  right_inv z := by
    funext i x
    fin_cases i <;> rfl

omit [Fintype X] in
private theorem copies_zero (s : X → FourSigns) (x : X) : copies s 0 x = (s x).1 := rfl

omit [Fintype X] in
private theorem copies_one (s : X → FourSigns) (x : X) : copies s 1 x = (s x).2.1 := rfl

omit [Fintype X] in
private theorem copies_two (s : X → FourSigns) (x : X) : copies s 2 x = (s x).2.2.1 := rfl

omit [Fintype X] in
private theorem copies_three (s : X → FourSigns) (x : X) : copies s 3 x = (s x).2.2.2 := rfl

private noncomputable def bondCoefficient (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) : (X × X × Fin 4) ⊕ X → ℝ :=
  Sum.elim (fun p => √b * √b / 8 * J p.1 p.2.1) fun x => √b * h x

private def bondMonomial : (X × X × Fin 4) ⊕ X → (X → FourSigns) → ℝ :=
  Sum.elim (fun p s => rot (s p.1) p.2.2 * rot (s p.2.1) p.2.2) fun x s => rot (s x) 0

/-- The exponent of the four copies in the rotated coordinates. -/
private theorem sum_ferroExponent (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (s : X → FourSigns) :
    ∑ i, ferroExponent J h (Signs.signField b (copies s i)) = ∑ j, bondCoefficient b J h j * bondMonomial j s := by
  have h1 : ∑ x, ∑ y, ∑ c, √b * √b / 8 * J x y * (rot (s x) c * rot (s y) c) =
      ∑ i, (∑ x, ∑ y, J x y * Signs.signField b (copies s i) x * Signs.signField b (copies s i) y) / 2 := by
    simp only [Fin.sum_univ_four, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [rot, copies_zero, copies_one, copies_two, copies_three, Signs.signField_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h2 : ∑ x, √b * h x * rot (s x) 0 = ∑ i, ∑ x, h x * Signs.signField b (copies s i) x := by
    simp only [Fin.sum_univ_four, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [rot, copies_zero, copies_one, copies_two, copies_three, Signs.signField_apply, Matrix.cons_val_zero]
    ring
  simp only [ferroExponent, sum_add_distrib, Fintype.sum_sum_type, Fintype.sum_prod_type, bondCoefficient, bondMonomial, Sum.elim_inl, Sum.elim_inr,
    h1, h2]

private theorem exists_mono_bond [DecidableEq X] (j : (X × X × Fin 4) ⊕ X) : ∃ n : X → Fin 4 → ℕ, ∀ s, mono n s = bondMonomial j s := by
  rcases j with p | x
  · exact exists_mono_mul (exists_mono_rot p.1 p.2.2) (exists_mono_rot p.2.1 p.2.2)
  · exact exists_mono_rot x 0

private noncomputable def spins (b : ℝ) (x y : X) (f : X → ℝ) : Fin 3 → (X → ℤˣ) → ℝ :=
  ![fun s => Signs.signField b s x, fun s => Signs.signField b s y, fun s => linearSum univ f (Signs.signField b s)]

private theorem observable_spins (b : ℝ) (x y : X) (f : X → ℝ) (s : X → FourSigns) :
    observable (spins b x y f) (copies s) = ∑ z, √b ^ 3 * f z * (rot (s x) 1 * rot (s y) 2 * rot (s z) 3) := by
  have h3 : ∑ c : Fin 4, contrast 3 c * linearSum univ f (Signs.signField b (copies s c)) = ∑ z, √b * f z * rot (s z) 3 := by
    simp only [Fin.sum_univ_four, linearSum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    simp [rot, copies_zero, copies_one, copies_two, copies_three, contrast, Signs.signField_apply]
    ring
  have h1 : ∑ a : Fin 4, contrast 1 a * Signs.signField b (copies s a) x = √b * rot (s x) 1 := by
    simp [Fin.sum_univ_four, rot, copies_zero, copies_one, copies_two, copies_three, contrast, Signs.signField_apply]
    ring
  have h2 : ∑ a : Fin 4, contrast 2 a * Signs.signField b (copies s a) y = √b * rot (s y) 2 := by
    simp [Fin.sum_univ_four, rot, copies_zero, copies_one, copies_two, copies_three, contrast, Signs.signField_apply]
    ring
  simp only [observable, spins, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1, h2, h3, mul_sum]
  exact sum_congr rfl fun z _ => by ring

/-- For a matrix with nonnegative entries, on the diagonal too, and `h, f ≥ 0`: `cum_h(φ(x), φ(y), ⟨f,φ⟩) ≤ 0`. -/
private theorem jointCumulant_nonpos_of_nonneg (b : ℝ) {J : Matrix X X ℝ} (hJ : ∀ x y, 0 ≤ J x y) {h f : X → ℝ} (hh : ∀ x, 0 ≤ h x)
    (hf : ∀ x, 0 ≤ f x) (x y : X) : jointCumulant (ferroLaw ⊤ b J h) ![fun φ => φ x, fun φ => φ y, linearSum univ f] ≤ 0 := by
  classical
  have hpos : 0 ≤ ∑ z : Fin 4 → X → ℤˣ, observable (spins b x y f) z * ∏ i, Signs.signWeight b J h (z i) := by
    rw [← copies.sum_comp]
    simp only [Signs.signWeight, ← Real.exp_sum, sum_ferroExponent, observable_spins, sum_mul]
    rw [sum_comm]
    refine sum_nonneg fun z _ => ?_
    simp only [mul_assoc (√b ^ 3 * f z), ← mul_sum]
    refine mul_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg b) 3) (hf z)) ?_
    obtain ⟨n, hn⟩ := exists_mono_mul (exists_mono_mul (exists_mono_rot x 1) (exists_mono_rot y 2)) (exists_mono_rot z 3)
    simp only [← hn]
    refine sum_mono_mul_exp_nonneg univ _ _ (fun j _ => ?_) (fun j _ => exists_mono_bond j) n
    rcases j with p | u
    · exact mul_nonneg (by positivity) (hJ _ _)
    · exact mul_nonneg (Real.sqrt_nonneg b) (hh u)
  rw [sum_contrast] at hpos
  simp only [spins, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpos
  have hZ := Signs.sum_signWeight_pos b J h
  have hE (F : (X → ℝ) → ℝ) : ∫ φ, F φ ∂ferroLaw ⊤ b J h =
      (∑ s : X → ℤˣ, Signs.signWeight b J h s * F (Signs.signField b s)) / ∑ s : X → ℤˣ, Signs.signWeight b J h s := Signs.ferroExpect_top b J h F
  rw [jointCumulant_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hE]
  set Z := ∑ s : X → ℤˣ, Signs.signWeight b J h s
  rw [neg_mul, neg_mul, neg_nonneg] at hpos
  have h1 := nonpos_of_mul_nonpos_right hpos (mul_pos four_pos hZ)
  refine le_of_eq_of_le ?_ (div_nonpos_of_nonpos_of_nonneg h1 (pow_pos hZ 3).le)
  field_simp

/-- The third cumulants of the Ising model in a field `h ≥ 0` are not positive. The diagonal of `J` does not change the law. -/
private theorem jointCumulant_nonpos {b : ℝ} (hb : 0 < b) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) {h f : X → ℝ} (hh : ∀ x, 0 ≤ h x)
    (hf : ∀ x, 0 ≤ f x) (x y : X) : jointCumulant (ferroLaw ⊤ b J h) ![fun φ => φ x, fun φ => φ y, linearSum univ f] ≤ 0 := by
  classical
  rw [← (isingNormalisation X b hb J h).1 (fun x y => if x = y then 0 else J x y) fun x y hxy => ite_eq_right hxy]
  refine jointCumulant_nonpos_of_nonneg b (fun x y => ?_) hh hf x y
  split_ifs with hxy
  exacts [le_rfl, hJ.2 x y hxy]

/-- **The inequality of Griffiths, Hurst and Sherman for the Ising model.** -/
theorem fieldCov_antitone_top {b : ℝ} (hb : 0 < b) {J : Matrix X X ℝ} (hJ : IsFerromagnetic J) {h h' : X → ℝ} (hh : ∀ x, 0 ≤ h x)
    (hle : ∀ x, h x ≤ h' x) (x y : X) : fieldCov (ferroLaw ⊤ b J h') x y ≤ fieldCov (ferroLaw ⊤ b J h) x y := by
  let c : ℝ → ℝ := fun t => fieldCov (ferroLaw ⊤ b J (h + t • (h' - h))) x y
  have hd (t : ℝ) : HasDerivAt c
      (jointCumulant (ferroLaw ⊤ b J (h + t • (h' - h))) ![fun φ => φ x, fun φ => φ y, linearSum univ (h' - h)]) t := by
    have h2 := HasDerivAt.comp_sub_const (x := t) (a := t) (f := fun r : ℝ => fieldCov (ferroLaw ⊤ b J (h + t • (h' - h) + r • (h' - h))) x y)
      (by rw [sub_self]; exact (fieldDerivatives X ⊤ b J (h + t • (h' - h)) (h' - h) ⟨ENNReal.zero_lt_top, fun _ => hb⟩ hJ.1).2.2 x y)
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp only [c, add_assoc, ← add_smul, add_sub_cancel]
  have hf (z : X) : 0 ≤ (h' - h) z := sub_nonneg.mpr (hle z)
  have hanti : AntitoneOn c (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [(hd t).deriv]
    exact jointCumulant_nonpos hb hJ (fun z => add_nonneg (hh z) (mul_nonneg (interior_subset ht).1 (hf z))) hf x y
  have key := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [c, one_smul, zero_smul, add_zero, add_sub_cancel] using key

end Phi44Eps.Proofs.ThirdCumulant
