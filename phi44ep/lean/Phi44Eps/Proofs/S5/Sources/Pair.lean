module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.OneSite.Decoupled
import Phi44Eps.Proofs.S5.Comparison.Interaction
import Phi44Eps.Proofs.S5.FieldCovariance.Basic
import Phi44Eps.Proofs.S5.Sources.Finite
import Mathlib.Probability.Independence.Integration

/-!
# Two-point functions of free laws: independent parts and names of the sites

Paper `paper/phi44eps.tex`, lines 758, 983 and 999. The free law in `Λ' ⊇ Λ` is compared, by Lemma 5.2, with the law in which the couplings between `Λ` and `Λ' ∖ Λ` are zero. In that
law the spins in `Λ` have the free law in `Λ`, and they are independent of the others, whose mean is zero.

* `pairMoment_boxLaw_of_mem`, `pairMoment_boxLaw_of_notMem`: the two-point function of `boxLaw`.
* `pairMoment_boxLaw_translate`: a translation of the set and of the sites changes nothing.
* `pairMoment_boxLaw_le_cut`: the inequality (e.ferro.cut), line 1001, in a finite set.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.Sources

/-! ### Reduction to finite ferromagnets -/

private theorem pairMoment_boxLaw (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (x y : Site) :
    pairMoment (boxLaw g b J Λ 0) x y = ∫ φ, extendZero Λ φ x * extendZero Λ φ y ∂finiteLaw g b J Λ 0 :=
  integral_map (measurable_extendZero Λ).aemeasurable (by fun_prop : Measurable fun φ : Field => φ x * φ y).aestronglyMeasurable

theorem pairMoment_boxLaw_of_mem (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) {Λ : Finset Site} {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    pairMoment (boxLaw g b J Λ 0) x y = pairMoment (ferroLaw g b (kernelMatrix J Λ) 0) ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [pairMoment_boxLaw]
  simp only [extendZero, hx, hy, dite_true]
  rfl

theorem pairMoment_boxLaw_of_notMem (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) {Λ : Finset Site} {x y : Site} (h : x ∉ Λ ∨ y ∉ Λ) :
    pairMoment (boxLaw g b J Λ 0) x y = 0 := by
  rw [pairMoment_boxLaw]
  have h0 (φ : Λ → ℝ) : extendZero Λ φ x * extendZero Λ φ y = 0 := by
    rcases h with h | h <;> simp [extendZero, h]
  simp only [h0, integral_zero]

/-- The two-point function does not depend on the names of the sites. -/
private theorem pairMoment_submatrix {X Y : Type*} [Fintype X] [Fintype Y] (e : Y ≃ X) {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (y z : Y) :
    pairMoment (ferroLaw g b (J.submatrix e e) 0) y z = pairMoment (ferroLaw g b J 0) (e y) (e z) := by
  have hE (φ : X → ℝ) : ferroExponent (J.submatrix e e) 0 (fun y => φ (e y)) = ferroExponent J 0 φ := by
    simp only [ferroExponent, Pi.zero_apply, zero_mul, sum_const_zero]
    rw [← e.sum_comp fun x => ∑ y, J x y * φ x * φ y]
    congr 2
    exact sum_congr rfl fun x _ => e.sum_comp fun y => J (e x) y * φ (e x) * φ y
  have hI (G : (Y → ℝ) → ℝ) : ∫ φ, G (fun y => φ (e y)) ∂ferroRef g b X = ∫ φ, G φ ∂ferroRef g b Y := by
    have hp := measurePreserving_piCongrLeft (fun _ : X => singleSpin g b) e
    unfold ferroRef
    rw [← hp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    refine integral_congr_ae (ae_of_all _ fun φ => congrArg G (funext fun y => ?_))
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e φ y
  rw [pairMoment, pairMoment, integral_ferroLaw hg, integral_ferroLaw hg, ← hI, ← hI]
  simp only [hE]

theorem pairMoment_boxLaw_translate {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (a : Site) {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    pairMoment (boxLaw g b J Λ 0) x y = pairMoment (boxLaw g b J (Λ.map (addRightEmbedding a)) 0) (x + a) (y + a) := by
  have hmem {z : Site} (hz : z ∈ Λ) : z + a ∈ Λ.map (addRightEmbedding a) := mem_map_of_mem (addRightEmbedding a) hz
  let e : Λ ≃ (Λ.map (addRightEmbedding a) : Finset Site) := Equiv.ofBijective (fun z => ⟨z + a, hmem z.2⟩)
    ⟨fun z w hzw => Subtype.ext (add_right_cancel (congrArg Subtype.val hzw)), fun w => by
      obtain ⟨z, hz, hw⟩ := mem_map.1 w.2
      exact ⟨⟨z, hz⟩, Subtype.ext hw⟩⟩
  have hJ : kernelMatrix J Λ = (kernelMatrix J (Λ.map (addRightEmbedding a))).submatrix e e := by
    ext z w
    exact congrArg J (add_sub_add_right_eq_sub _ _ _).symm
  rw [pairMoment_boxLaw_of_mem g b J hx hy, pairMoment_boxLaw_of_mem g b J (hmem hx) (hmem hy), hJ, pairMoment_submatrix e hg]
  rfl

/-! ### The comparison with independent parts -/

/-- At zero field the spins have mean zero. -/
private theorem integral_spin_eq_zero {X : Type*} [Fintype X] {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ) (x : X) :
    ∫ φ, φ x ∂ferroLaw g b J 0 = 0 := by
  have h1 : ∫ φ, φ x ∂ferroLaw g b J 0 = ∫ φ, -φ x ∂ferroLaw g b J 0 := by
    have h2 := ferroLaw_map_neg hg b J (0 : X → ℝ)
    rw [neg_zero] at h2
    conv_lhs => rw [← h2]
    exact integral_map measurable_neg.aemeasurable (measurable_pi_apply x).aestronglyMeasurable
  rw [integral_neg] at h1
  linarith

section Cut

variable (J : Site → ℝ) (Λ Λ' : Finset Site)

/-- The matrix on `Λ'` without the couplings between `Λ` and `Λ' ∖ Λ`. -/
private noncomputable def cutMatrixAt : Matrix Λ' Λ' ℝ :=
  open Classical in fun x y => if (x.1 ∈ Λ ↔ y.1 ∈ Λ) then kernelMatrix J Λ' x y else 0

variable {J Λ Λ'} {g : ℝ≥0∞}

private theorem pairMoment_cut_of_mem (hg : 0 < g) (b : ℝ) (hΛ : Λ ⊆ Λ') {x y : Site} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    pairMoment (ferroLaw g b (cutMatrixAt J Λ Λ') 0) ⟨x, hΛ hx⟩ ⟨y, hΛ hy⟩ = pairMoment (boxLaw g b J Λ 0) x y := by
  classical
  let p : Λ' → Prop := fun y => y.1 ∈ Λ
  let e : {y : Λ' // p y} ≃ Λ := ⟨fun y => ⟨y.1.1, y.2⟩, fun x => ⟨⟨x.1, hΛ x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hdec := (ferroLawDecoupled Λ' p g b (cutMatrixAt J Λ Λ') 0 hg fun x y hx hy => by
    have hx' : x.1 ∈ Λ := hx
    have hy' : y.1 ∉ Λ := hy
    simp [cutMatrixAt, hx', hy']).1
  have hsub : (cutMatrixAt J Λ Λ').submatrix Subtype.val Subtype.val = (kernelMatrix J Λ).submatrix e e := by
    ext x y
    exact ite_eq_left (iff_of_true x.2 y.2)
  have hm : Measurable fun (φ : Λ' → ℝ) (y : {y : Λ' // p y}) => φ y := Measurable.of_eval fun y => measurable_pi_apply y.1
  have h2 := pairMoment_submatrix e hg b (kernelMatrix J Λ) (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
  rw [pairMoment_boxLaw_of_mem g b J hx hy, ← h2, ← hsub]
  change _ = pairMoment (ferroLaw g b _ fun x => (0 : Λ' → ℝ) x.1) _ _
  rw [← hdec, pairMoment, pairMoment, integral_map hm.aemeasurable
    (by fun_prop : Measurable fun φ : {y : Λ' // p y} → ℝ => φ (e.symm ⟨x, hx⟩) * φ (e.symm ⟨y, hy⟩)).aestronglyMeasurable]
  rfl

private theorem pairMoment_cut_of_notMem (hg : 0 < g) (b : ℝ) {x y : Λ'} (hx : x.1 ∈ Λ) (hy : y.1 ∉ Λ) :
    pairMoment (ferroLaw g b (cutMatrixAt J Λ Λ') 0) x y = 0 := by
  classical
  let p : Λ' → Prop := fun y => y.1 ∈ Λ
  have hind := (ferroLawDecoupled Λ' p g b (cutMatrixAt J Λ Λ') 0 hg fun x y hx hy => by
    have hx' : x.1 ∈ Λ := hx
    have hy' : y.1 ∉ Λ := hy
    simp [cutMatrixAt, hx', hy']).2
  have m1 : Measurable fun φ : {x // p x} → ℝ => φ ⟨x, hx⟩ := measurable_pi_apply _
  have m2 : Measurable fun φ : {x // ¬p x} → ℝ => φ ⟨y, hy⟩ := measurable_pi_apply _
  have h1 := hind.comp m1 m2
  have h2 := h1.integral_fun_mul_eq_mul_integral (measurable_pi_apply x).aestronglyMeasurable (measurable_pi_apply y).aestronglyMeasurable
  exact h2.trans (mul_eq_zero_of_left (integral_spin_eq_zero hg b _ x) _)

/-- **The inequality (e.ferro.cut)** in a finite set `Λ' ⊇ Λ`. -/
theorem pairMoment_boxLaw_le_cut {b : ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hΛ : Λ ⊆ Λ') {x : Site} (hx : x ∈ Λ) (y : Site) :
    pairMoment (boxLaw g b J Λ' 0) x y ≤ pairMoment (boxLaw g b J Λ 0) x y +
      ∑ u ∈ Λ, ∑ v ∈ Λ', open Classical in if v ∈ Λ then 0 else
        pairMoment (boxLaw g b J Λ 0) x u * J (u - v) * pairMoment (boxLaw g b J Λ' 0) v y := by
  classical
  by_cases hy : y ∈ Λ'
  swap
  · rw [pairMoment_boxLaw_of_notMem g b J (Or.inr hy), pairMoment_boxLaw_of_notMem g b J (Or.inr fun h => hy (hΛ h)), zero_add]
    refine (sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_).ge
    rw [pairMoment_boxLaw_of_notMem g b J (Or.inr hy), mul_zero, ite_self]
  have hF : IsFerromagnetic (kernelMatrix J Λ') := by
    refine ⟨Matrix.IsSymm.ext fun u v => ?_, fun u v huv => hJ.2.1 _ (sub_ne_zero.2 fun h => huv (Subtype.ext h))⟩
    rw [kernelMatrix, kernelMatrix, ← hJ.1, neg_sub]
  have hK : IsFerromagnetic (cutMatrixAt J Λ Λ') := by
    refine ⟨Matrix.IsSymm.ext fun u v => ?_, fun u v huv => ?_⟩
    · simp only [cutMatrixAt, hF.1.apply u v, iff_comm (a := v.1 ∈ Λ)]
    · simp only [cutMatrixAt]
      split_ifs
      · exact hF.2 u v huv
      · exact le_rfl
  have hKle : ∀ u v, cutMatrixAt J Λ Λ' u v ≤ kernelMatrix J Λ' u v := fun u v => by
    simp only [cutMatrixAt]
    split_ifs with hp
    · exact le_rfl
    · exact hF.2 u v fun huv => hp (by rw [huv])
  have key := ((interactionComparison Λ' g b _ _ hgb hF hK hKle).2.2 ⟨x, hΛ hx⟩ ⟨y, hy⟩).2
  have h1 : pairMoment (ferroLaw g b (cutMatrixAt J Λ Λ') 0) ⟨x, hΛ hx⟩ ⟨y, hy⟩ = pairMoment (boxLaw g b J Λ 0) x y := by
    by_cases hy' : y ∈ Λ
    · exact pairMoment_cut_of_mem hgb.1 b hΛ hx hy'
    · rw [pairMoment_cut_of_notMem hgb.1 b hx hy', pairMoment_boxLaw_of_notMem g b J (Or.inr hy')]
  have h2 : ∑ u, ∑ v, pairMoment (ferroLaw g b (cutMatrixAt J Λ Λ') 0) ⟨x, hΛ hx⟩ u * (kernelMatrix J Λ' u v - cutMatrixAt J Λ Λ' u v) *
        pairMoment (ferroLaw g b (kernelMatrix J Λ') 0) v ⟨y, hy⟩ =
      ∑ u ∈ Λ, ∑ v ∈ Λ', if v ∈ Λ then 0 else pairMoment (boxLaw g b J Λ 0) x u * J (u - v) * pairMoment (boxLaw g b J Λ' 0) v y := by
    have h3 : ∀ u ∈ Λ', u ∉ Λ → ∑ v ∈ Λ', (if v ∈ Λ then 0 else pairMoment (boxLaw g b J Λ 0) x u * J (u - v) * pairMoment (boxLaw g b J Λ' 0) v y) = 0 :=
      fun u _ hu => sum_eq_zero fun v _ => by rw [pairMoment_boxLaw_of_notMem g b J (Or.inr hu), zero_mul, zero_mul, ite_self]
    rw [sum_subset hΛ h3, ← sum_coe_sort Λ']
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_coe_sort Λ']
    refine sum_congr rfl fun v _ => ?_
    rw [← pairMoment_boxLaw_of_mem g b J v.2 hy]
    by_cases hu : u.1 ∈ Λ
    · rw [pairMoment_cut_of_mem hgb.1 b hΛ hx hu]
      by_cases hv : v.1 ∈ Λ <;> simp [cutMatrixAt, hu, hv, kernelMatrix]
    · rw [pairMoment_cut_of_notMem hgb.1 b hx hu, pairMoment_boxLaw_of_notMem g b J (Or.inr hu)]
      simp
  rw [h1, h2, ← pairMoment_boxLaw_of_mem g b J (hΛ hx) hy] at key
  linarith

end Cut

end Phi44Eps.Proofs.Sources
