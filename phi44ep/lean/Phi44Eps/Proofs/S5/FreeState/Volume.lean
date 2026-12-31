module

public import Phi44Eps.Defs.S5.Volume
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.Foundations.OneSite.Decoupled
import Phi44Eps.Proofs.S5.Griffiths.Moments

/-!
# The moments of the free laws increase with the volume

Paper `paper/phi44eps.tex`, line 983. For `Λ ⊆ Λ'` the free law in `Λ` is a marginal of the law on `Λ'` in which the couplings between `Λ` and `Λ' ∖ Λ` are zero. These
couplings are nonnegative, so by the inequalities of Griffiths the moments increase when they are restored. This holds in every field `h ≥ 0`.

* `integral_boxLaw`: the integral under `boxLaw` as an integral under `finiteLaw`.
* `monotone_spinMoment_boxLaw`: the moments of `boxLaw g b J Λ h` increase with `Λ`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FreeState

/-- The moments do not depend on the names of the sites. -/
private theorem spinMoment_submatrix {X Y : Type*} [Fintype X] [Fintype Y] (e : Y ≃ X) {g : ℝ≥0∞} (hg : 0 < g) (b : ℝ) (J : Matrix X X ℝ)
    (h : X → ℝ) {m : ℕ} (z : Fin m → Y) :
    spinMoment (ferroLaw g b (J.submatrix e e) fun y => h (e y)) univ z = spinMoment (ferroLaw g b J h) univ fun i => e (z i) := by
  have hE (φ : X → ℝ) : ferroExponent (J.submatrix e e) (fun y => h (e y)) (fun y => φ (e y)) = ferroExponent J h φ := by
    unfold ferroExponent
    rw [← e.sum_comp fun x => ∑ y, J x y * φ x * φ y, ← e.sum_comp fun x => h x * φ x]
    congr 2
    exact sum_congr rfl fun x _ => e.sum_comp fun y => J (e x) y * φ (e x) * φ y
  have hI (G : (Y → ℝ) → ℝ) : ∫ φ, G (fun y => φ (e y)) ∂ferroRef g b X = ∫ φ, G φ ∂ferroRef g b Y := by
    have hp := measurePreserving_piCongrLeft (fun _ : X => singleSpin g b) e
    unfold ferroRef
    rw [← hp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    refine integral_congr_ae (ae_of_all _ fun φ => congrArg G (funext fun y => ?_))
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e φ y
  rw [spinMoment, spinMoment, integral_ferroLaw hg, integral_ferroLaw hg, ← hI, ← hI]
  simp only [hE]

/-- The moments of the free law in `Λ` are at most those of the free law in `Λ' ⊇ Λ` at the same sites. -/
private theorem spinMoment_finiteLaw_mono {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {h : Field}
    (hh : ∀ x, 0 ≤ h x) {Λ Λ' : Finset Site} (hΛ : Λ ⊆ Λ') {m : ℕ} (z : Fin m → Λ) :
    spinMoment (finiteLaw g b J Λ h) univ z ≤ spinMoment (finiteLaw g b J Λ' h) univ fun i => ⟨z i, hΛ (z i).2⟩ := by
  classical
  let p : Λ' → Prop := fun y => y.1 ∈ Λ
  let K : Matrix Λ' Λ' ℝ := fun x y => if (p x ↔ p y) then kernelMatrix J Λ' x y else 0
  let e : {y : Λ' // p y} ≃ Λ := ⟨fun y => ⟨y.1.1, y.2⟩, fun x => ⟨⟨x.1, hΛ x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hF := isFerromagnetic_kernelMatrix hJ Λ'
  have hK : IsFerromagnetic K := by
    refine ⟨Matrix.IsSymm.ext fun x y => ?_, fun x y hxy => ?_⟩
    · simp only [K, hF.1.apply x y, iff_comm (a := p y)]
    · simp only [K]
      split_ifs
      · exact hF.2 x y hxy
      · exact le_rfl
  have hKle : ∀ x y, K x y ≤ kernelMatrix J Λ' x y := fun x y => by
    simp only [K]
    split_ifs with hp
    · exact le_rfl
    · exact hF.2 x y fun hxy => hp (by rw [hxy])
  have hdec := (ferroLawDecoupled Λ' p g b K (fun x => h x) hgb.1 fun x y hx hy => by simp [K, hx, hy]).1
  have hsub : K.submatrix Subtype.val Subtype.val = (kernelMatrix J Λ).submatrix e e := by
    ext x y
    exact ite_eq_left (iff_of_true x.2 y.2)
  have h1 : spinMoment (finiteLaw g b J Λ h) univ z = spinMoment (ferroLaw g b K fun x => h x) univ fun i => ⟨z i, hΛ (z i).2⟩ := by
    have h2 := spinMoment_submatrix e hgb.1 b (kernelMatrix J Λ) (fun x => h x) fun i => e.symm (z i)
    simp only [Equiv.apply_symm_apply] at h2
    rw [finiteLaw, ← h2, ← hsub]
    change spinMoment (ferroLaw g b (K.submatrix Subtype.val Subtype.val) fun x => h x.1) _ _ = _
    have hm1 : Measurable fun (φ : Λ' → ℝ) (y : {y : Λ' // p y}) => φ y := Measurable.of_eval fun y => measurable_pi_apply y.1
    have hm2 : Measurable fun φ : {y : Λ' // p y} → ℝ => ∏ i, φ (e.symm (z i)) := Finset.measurable_fun_prod _ fun i _ => measurable_pi_apply _
    rw [← hdec, spinMoment, integral_map hm1.aemeasurable hm2.aestronglyMeasurable]
    rfl
  rw [h1]
  exact spinMoment_mono hgb hK hF (fun x => hh x) le_rfl hKle (fun _ => le_rfl) _

/-- An integral under the free law in `Λ`, as a law of fields on `ℤ³`. -/
theorem integral_boxLaw (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (h : Field) {F : Field → ℝ} (hF : Measurable F) :
    ∫ φ, F φ ∂boxLaw g b J Λ h = ∫ φ, F (extendZero Λ φ) ∂finiteLaw g b J Λ h :=
  integral_map (measurable_extendZero Λ).aemeasurable hF.aestronglyMeasurable

/-- The moments of the free law in `Λ` at sites of `Λ`. -/
private theorem spinMoment_boxLaw_of_mem (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) {Λ : Finset Site} (h : Field) {m : ℕ} {x : Fin m → Site}
    (hx : ∀ i, x i ∈ Λ) : spinMoment (boxLaw g b J Λ h) univ x = spinMoment (finiteLaw g b J Λ h) univ fun i => ⟨x i, hx i⟩ := by
  rw [spinMoment, integral_boxLaw _ _ _ _ _ (by fun_prop)]
  simp only [extendZero, hx, dite_true, spinMoment]

/-- The moments with a site outside `Λ` are zero. -/
private theorem spinMoment_boxLaw_of_notMem (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) {Λ : Finset Site} (h : Field) {m : ℕ} {x : Fin m → Site}
    {i : Fin m} (hi : x i ∉ Λ) : spinMoment (boxLaw g b J Λ h) univ x = 0 := by
  rw [spinMoment, integral_boxLaw _ _ _ _ _ (by fun_prop)]
  have h0 (φ : Λ → ℝ) : ∏ i, extendZero Λ φ (x i) = 0 := prod_eq_zero (mem_univ i) (by simp only [extendZero, hi, dite_false])
  simp only [h0, integral_zero]

/-- The moments of the free laws increase with the volume, in every field `h ≥ 0`. -/
theorem monotone_spinMoment_boxLaw {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {h : Field}
    (hh : ∀ x, 0 ≤ h x) {m : ℕ} (x : Fin m → Site) : Monotone fun Λ : Finset Site => spinMoment (boxLaw g b J Λ h) univ x := by
  intro Λ Λ' hΛ
  change spinMoment (boxLaw g b J Λ h) univ x ≤ spinMoment (boxLaw g b J Λ' h) univ x
  by_cases hx : ∀ i, x i ∈ Λ
  · rw [spinMoment_boxLaw_of_mem g b J h hx, spinMoment_boxLaw_of_mem g b J h fun i => hΛ (hx i)]
    exact spinMoment_finiteLaw_mono hgb hJ hh hΛ _
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    rw [spinMoment_boxLaw_of_notMem g b J h hi]
    by_cases hx' : ∀ i, x i ∈ Λ'
    · rw [spinMoment_boxLaw_of_mem g b J h hx']
      exact (griffithsInequalities_ferroLaw hgb.1 b (isFerromagnetic_kernelMatrix hJ Λ') (fun x => hh x) m m _ fun i => ⟨x i, hx' i⟩).1
    · obtain ⟨j, hj⟩ := not_forall.1 hx'
      exact (spinMoment_boxLaw_of_notMem g b J h hj).ge

end Phi44Eps.Proofs.FreeState
