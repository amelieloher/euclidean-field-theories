module

public import SigmaModel.Proofs.Obs.Fold.LaplaceForm

/-!
# The planar Laplacian on finitely supported fields

The counting quadratic form equals the fine-gradient energy entering the
block Poincaré estimate at L2334.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

private theorem laplace_coeff_steps (z : Lattice) :
    laplaceForm z = (if z = 0 then 4 else 0) -
      ∑ i, ((if z = unitStep i then 1 else 0) + (if z = -unitStep i then 1 else 0)) := by
  have h₀ : unitStep 0 = ![1, 0] := by decide
  have h₁ : unitStep 1 = ![0, 1] := by decide
  have hn₀ : -unitStep 0 = ![-1, 0] := by decide
  have hn₁ : -unitStep 1 = ![0, -1] := by decide
  rw [ObsFold.laplace_coeff, Fin.sum_univ_two, hn₀, hn₁, h₀, h₁]
  ring

private theorem laplace_apply_finite (s : Finset Lattice) (u : Lattice → ℂ)
    (hu : ∀ x ∉ s, u x = 0) (x : Lattice) :
    (∑ y ∈ s, (laplaceForm (y - x) : ℂ) * u y) =
      4 * u x - ∑ i, (u (x + unitStep i) + u (x - unitStep i)) := by
  classical
  have hselect (z : Lattice) : ∑ y ∈ s, (if y - x = z then (1 : ℂ) else 0) * u y =
      u (x + z) := by
    have he (y : Lattice) : (if y - x = z then (1 : ℂ) else 0) * u y =
        if y = x + z then u (x + z) else 0 := by
      by_cases hy : y = x + z
      · simp [hy]
      · have hz : y - x ≠ z := fun h => hy ((sub_eq_iff_eq_add.mp h).trans (add_comm _ _))
        simp [hy, hz]
    simp_rw [he]
    rw [Finset.sum_ite_eq']
    by_cases hz : x + z ∈ s <;> simp [hz, hu _]
  have hdiag : ∑ y ∈ s, (if y - x = 0 then (4 : ℂ) else 0) * u y = 4 * u x := by
    have he (y : Lattice) : (if y - x = 0 then (4 : ℂ) else 0) * u y =
        4 * ((if y - x = 0 then (1 : ℂ) else 0) * u y) := by
      split_ifs <;> simp
    simp_rw [he]
    rw [← Finset.mul_sum, hselect, add_zero]
  simp only [laplace_coeff_steps, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_add,
    apply_ite Complex.ofReal, Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_zero,
    sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, add_mul]
  rw [hdiag, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_add_distrib, hselect, hselect, sub_eq_add_neg]

private theorem norm_sub_sq_complex (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (star u * v).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem gradient_energy_shift (s : Finset Lattice) (u : Lattice → ℂ)
    (hu : ∀ x ∉ s, u x = 0) (z : Lattice) :
    (∑' x, ‖u (x + z) - u x‖ ^ 2) =
      2 * (∑ x ∈ s, ‖u x‖ ^ 2) -
        ∑ x ∈ s, (star (u x) * (u (x + z) + u (x - z))).re := by
  classical
  let a (x : Lattice) := ‖u x‖ ^ 2
  let b (x : Lattice) := (star (u x) * u (x + z)).re
  let c (x : Lattice) := (star (u x) * u (x - z)).re
  have ha₀ (x : Lattice) (hx : x ∉ s) : a x = 0 := by simp [a, hu x hx]
  have hb₀ (x : Lattice) (hx : x ∉ s) : b x = 0 := by simp [b, hu x hx]
  have hc₀ (x : Lattice) (hx : x ∉ s) : c x = 0 := by simp [c, hu x hx]
  have ha : Summable a := summable_of_ne_finset_zero ha₀
  have hb : Summable b := summable_of_ne_finset_zero hb₀
  have hshift : (∑' x, a (x + z)) = ∑' x, a x := (Equiv.addRight z).tsum_eq a
  have hshift' : Summable (fun x => a (x + z)) := (Equiv.addRight z).summable_iff.mpr ha
  have hba : (∑' x, b x) = ∑' x, c x := by
    rw [← (Equiv.addRight z).tsum_eq c]
    apply tsum_congr
    intro x
    change (star (u x) * u (x + z)).re = (star (u (x + z)) * u (x + z - z)).re
    simp only [add_sub_cancel_right, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have he (x : Lattice) : ‖u (x + z) - u x‖ ^ 2 =
      a (x + z) + a x - 2 * b x := by
    rw [show u (x + z) - u x = -(u x - u (x + z)) by abel, norm_neg, norm_sub_sq_complex]
    dsimp [a, b]
    ring
  rw [tsum_congr he, (hshift'.add ha).tsum_sub (hb.mul_left 2), hshift'.tsum_add ha,
    tsum_mul_left]
  rw [hshift, tsum_eq_sum ha₀]
  have heq : (∑' x, b x) + (∑' x, b x) =
      ∑ x ∈ s, (star (u x) * (u (x + z) + u (x - z))).re := by
    nth_rw 2 [hba]
    rw [tsum_eq_sum hb₀, tsum_eq_sum hc₀, ← Finset.sum_add_distrib]
    simp only [b, c, mul_add, Complex.add_re]
  linarith

theorem laplaceEnergy (s : Finset Lattice) (v : s → ℂ) :
    let u (x : Lattice) := if h : x ∈ s then v ⟨x, h⟩ else 0
    (∑ x : s, ∑ y : s, star (v x) * (laplaceForm (y.val - x.val) : ℂ) * v y).re =
      ∑' x, ∑ i, ‖u (x + unitStep i) - u x‖ ^ 2 := by
  classical
  intro u
  have hu (x : Lattice) (hx : x ∉ s) : u x = 0 := by simp [u, hx]
  have hv (x : s) : u x = v x := by simp [u, x.property]
  have hp (x : s) : (∑ y : s, (laplaceForm (y.val - x.val) : ℂ) * v y) =
      4 * u x - ∑ i, (u (x + unitStep i) + u (x - unitStep i)) := by
    simp_rw [← hv]
    rw [Finset.sum_coe_sort s (fun y => (laplaceForm (y - x.val) : ℂ) * u y)]
    exact laplace_apply_finite s u hu x
  have hs (i : Fin 2) : Summable (fun x => ‖u (x + unitStep i) - u x‖ ^ 2) := by
    let T := s ∪ s.map (Equiv.subRight (unitStep i)).toEmbedding
    apply summable_of_ne_finset_zero (s := T)
    intro x hx
    have hx₀ : x ∉ s := fun h => hx (Finset.mem_union_left _ h)
    have hxi : x + unitStep i ∉ s := by
      intro h
      apply hx
      exact Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨x + unitStep i, h, add_sub_cancel_right _ _⟩)
    simp [hu x hx₀, hu _ hxi]
  rw [Summable.tsum_finsetSum (fun i _ => hs i)]
  simp_rw [gradient_energy_shift s u hu]
  have hx (x : s) :
      (∑ y : s, star (v x) * (laplaceForm (y.val - x.val) : ℂ) * v y) =
        star (v x) * (4 * u x - ∑ i, (u (x + unitStep i) + u (x - unitStep i))) := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hp]
  simp_rw [hx, Complex.re_sum, mul_sub, Finset.mul_sum, Complex.sub_re,
    Finset.sum_sub_distrib]
  congr 1
  · simp only [Fin.sum_univ_two, ← hv]
    rw [Finset.sum_coe_sort s (fun x => (star (u x) * (4 * u x)).re),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Complex.normSq_eq_norm_sq]
    rw [show star (u x) * (4 * u x) = (4 : ℂ) * (star (u x) * u x) by ring,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    norm_num [Complex.mul_re]
    ring
  · rw [Finset.sum_comm]
    simp_rw [Complex.re_sum, ← hv]
    exact Finset.sum_coe_sort s (fun x => ∑ i,
      (star (u x) * (u (x + unitStep i) + u (x - unitStep i))).re)

theorem laplace_scaled_summable (b : ℝ) (w : Lattice → ℝ) :
    Summable (fun z => w z * |b * laplaceForm z|) := by
  let s : Finset Lattice := {0, ![1, 0], ![-1, 0], ![0, 1], ![0, -1]}
  refine summable_of_ne_finset_zero (s := s) fun z hz => ?_
  have hz' : z ≠ 0 ∧ z ≠ ![1, 0] ∧ z ≠ ![-1, 0] ∧ z ≠ ![0, 1] ∧ z ≠ ![0, -1] := by
    simpa [s] using hz
  rw [ObsFold.laplace_coeff]
  simp only [hz'.1, hz'.2.1, hz'.2.2.1, hz'.2.2.2.1, hz'.2.2.2.2, ite_false, sub_zero,
    mul_zero, abs_zero]

theorem laplace_scaled_even (b : ℝ) (z : Lattice) :
    b * laplaceForm (-z) = b * laplaceForm z := by
  congr 1
  have hs : stepNorm (-z) = stepNorm z := by simp [stepNorm]
  by_cases hz : z = 0
  · subst z
    simp [laplaceForm]
  · have hn : -z ≠ 0 := fun h => hz (neg_eq_zero.mp h)
    by_cases ht : stepNorm z = 1 <;> simp [laplaceForm, hn, hz, hs, ht]

theorem laplace_scaled_symbol (b : ℝ) (p : Fin 2 → ℝ) :
    formSymbol (fun x => b * laplaceForm x) p = b * latticeSymbol p := by
  rw [← LaplaceForm.proof.2 p]
  simp only [formSymbol, mul_assoc, tsum_mul_left]

theorem laplace_scaledEnergy (b : ℝ) (s : Finset Lattice) (v : s → ℂ) :
    let u (x : Lattice) := if h : x ∈ s then v ⟨x, h⟩ else 0
    (∑ x : s, ∑ y : s, star (v x) * ((b * laplaceForm (y.val - x.val) : ℝ) : ℂ) * v y).re =
      b * (∑' x, ∑ i, ‖u (x + unitStep i) - u x‖ ^ 2) := by
  intro u
  have h (x y : s) : star (v x) * ((b * laplaceForm (y.val - x.val) : ℝ) : ℂ) * v y =
      (b : ℂ) * (star (v x) * (laplaceForm (y.val - x.val) : ℂ) * v y) := by
    push_cast
    ring
  simp_rw [h, ← Finset.mul_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact congrArg (b * ·) (laplaceEnergy s v)

end SigmaModel.DriftSchur
