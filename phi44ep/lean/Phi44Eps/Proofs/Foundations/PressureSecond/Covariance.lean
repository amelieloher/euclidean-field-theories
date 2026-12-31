module

public import Phi44Eps.Defs.S5.Volume
public import Phi44Eps.Proofs.Foundations.PressureSecond.Average
import Phi44Eps.Proofs.Foundations.FerroLaw.Probability
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeLaws.Embed
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.Griffiths.Moments
import Phi44Eps.Proofs.S5.Lebowitz.Covariance

/-!
# The covariance of two products of two spins

Paper `paper/phi44eps.tex`, e.ferro.cov (line 784) for two pairs. `pairCov μ x y u v = cov(φ(x)φ(y), φ(u)φ(v))` is written through moments, so that it passes to limits.

* `pairCov_boxLaw_nonneg`, `pairCov_boxLaw_le`: `0 ≤ cov(φ(x)φ(y), φ(u)φ(v)) ≤ 2 (G(x,u) G(y,v) + G(x,v) G(y,u))` for a free law in a finite set.
* `pairCov_boxLaw_shift`: a translation of the set and of the sites changes nothing.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.PressureSecond

open FreeLaws

section Law

variable {X : Type*}

/-- `cov(φ(x)φ(y), φ(u)φ(v))`, written through the moments. -/
@[expose] noncomputable def pairCov (μ : Measure (X → ℝ)) (x y u v : X) : ℝ :=
  spinMoment μ univ ![x, y, u, v] - spinMoment μ univ ![x, y] * spinMoment μ univ ![u, v]

theorem covariance_mul_mul {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (x y u v : X) :
    cov[fun φ => φ x * φ y, fun φ => φ u * φ v; μ] = pairCov μ x y u v := by
  have h := FreeInequalities.covariance_prod hμ univ univ ![x, y] ![u, v]
  rw [← FreeInequalities.integral_prod_mul_prod] at h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h, pairCov]
  congr 1
  simp [spinMoment, Fin.prod_univ_four, mul_assoc]

private theorem pairCov_le {μ : Measure (X → ℝ)} (hμ : HasExpMoments μ) (hG : CovarianceBound μ) (x y u v : X) :
    pairCov μ x y u v ≤ 2 * (pairMoment μ x u * pairMoment μ y v + pairMoment μ x v * pairMoment μ y u) := by
  have h := hG 2 2 ![x, y] ![u, v]
  have e0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have e1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, e0, e1, prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [covariance_mul_mul hμ] at h
  refine h.trans (le_of_eq ?_)
  simp only [pairMoment]
  ring

end Law

/-! ### Free laws in finite sets -/

section Box

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

theorem pairCov_boxLaw_coe (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (x y u v : Λ) :
    pairCov (boxLaw g b J Λ 0) x y u v = pairCov (ferroLaw g b (kernelMatrix J Λ) 0) x y u v := by
  have h4 := spinMoment_boxLaw_coe g b J univ ![x, y, u, v]
  have h2 (z w : Λ) := spinMoment_boxLaw_coe g b J univ ![z, w]
  have e4 : (fun i => ((![x, y, u, v] i : Λ) : Site)) = ![(x : Site), y, u, v] := by
    funext i
    fin_cases i <;> rfl
  have e2 (z w : Λ) : (fun i => ((![z, w] i : Λ) : Site)) = ![(z : Site), w] := by
    funext i
    fin_cases i <;> rfl
  rw [e4] at h4
  simp only [e2] at h2
  rw [pairCov, pairCov, h4, h2, h2]

theorem pairCov_boxLaw_of_notMem (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) {Λ : Finset Site} {x y u v : Site} (h : ¬(x ∈ Λ ∧ y ∈ Λ ∧ u ∈ Λ ∧ v ∈ Λ)) :
    pairCov (boxLaw g b J Λ 0) x y u v = 0 := by
  have h4 {i : Fin 4} (hi : ![x, y, u, v] i ∉ Λ) := spinMoment_boxLaw_of_notMem g b J (mem_univ i) hi
  have h2 {z w : Site} {i : Fin 2} (hi : ![z, w] i ∉ Λ) := spinMoment_boxLaw_of_notMem g b J (mem_univ i) hi
  rw [pairCov]
  by_cases hx : x ∈ Λ
  · by_cases hy : y ∈ Λ
    · by_cases hu : u ∈ Λ
      · have hv : v ∉ Λ := fun hv => h ⟨hx, hy, hu, hv⟩
        rw [h4 (i := 3) hv, h2 (z := u) (w := v) (i := 1) hv, mul_zero, sub_zero]
      · rw [h4 (i := 2) hu, h2 (z := u) (w := v) (i := 0) hu, mul_zero, sub_zero]
    · rw [h4 (i := 1) hy, h2 (z := x) (w := y) (i := 1) hy, zero_mul, sub_zero]
  · rw [h4 (i := 0) hx, h2 (z := x) (w := y) (i := 0) hx, zero_mul, sub_zero]

theorem pairCov_boxLaw_nonneg (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (Λ : Finset Site) (x y u v : Site) :
    0 ≤ pairCov (boxLaw g b J Λ 0) x y u v := by
  by_cases h : x ∈ Λ ∧ y ∈ Λ ∧ u ∈ Λ ∧ v ∈ Λ
  · obtain ⟨hx, hy, hu, hv⟩ := h
    obtain ⟨hE, hG⟩ := (correlationInequalitiesGriffiths Λ g).1 b _ hgb (isFerromagnetic_kernelMatrix hJ Λ)
    have h1 := (hG 2 2 ![⟨x, hx⟩, ⟨y, hy⟩] ![⟨u, hu⟩, ⟨v, hv⟩]).2
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [covariance_mul_mul hE, ← pairCov_boxLaw_coe] at h1
    exact h1
  · rw [pairCov_boxLaw_of_notMem g b J h]

/-- e.ferro.cov for two pairs of spins, with the two-point functions of a stronger free state. -/
theorem pairCov_boxLaw_le {b' : ℝ} {J' : Site → ℝ} (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hJ' : IsInteractionKernel J') (hb : b ≤ b')
    (hle : ∀ x, J x ≤ J' x) (Λ : Finset Site) (x y u v : Site) :
    pairCov (boxLaw g b J Λ 0) x y u v ≤ 2 * (pairMoment (freeState g b' J' 0) x u * pairMoment (freeState g b' J' 0) y v +
      pairMoment (freeState g b' J' 0) x v * pairMoment (freeState g b' J' 0) y u) := by
  have h2 (z w : Site) : pairMoment (boxLaw g b J Λ 0) z w ≤ pairMoment (freeState g b' J' 0) z w := by
    simp only [FreeInequalities.pairMoment_eq]
    exact ((freeLawsIncrease g b b' J J' hgb hJ hJ' hb hle).1 2 _).2.1 Λ
  have h0 (z w : Site) : 0 ≤ pairMoment (boxLaw g b J Λ 0) z w := by
    simp only [FreeInequalities.pairMoment_eq]
    exact spinMoment_boxLaw_nonneg hgb hJ Λ _
  have h0' (z w : Site) := (h0 z w).trans (h2 z w)
  by_cases h : x ∈ Λ ∧ y ∈ Λ ∧ u ∈ Λ ∧ v ∈ Λ
  · obtain ⟨hx, hy, hu, hv⟩ := h
    obtain ⟨hE, hC⟩ := correlationInequalitiesCovariance Λ g b _ hgb (isFerromagnetic_kernelMatrix hJ Λ)
    have h1 := pairCov_le hE hC ⟨x, hx⟩ ⟨y, hy⟩ ⟨u, hu⟩ ⟨v, hv⟩
    have e (z w : Λ) : pairMoment (ferroLaw g b (kernelMatrix J Λ) 0) z w = pairMoment (boxLaw g b J Λ 0) z w := by
      rw [pairMoment, pairMoment, FreeState.integral_boxLaw _ _ _ _ _ (by fun_prop)]
      simp only [extendZero, coe_mem, dite_true]
      rfl
    rw [← pairCov_boxLaw_coe] at h1
    simp only [e] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) zero_le_two)
    · exact mul_le_mul (h2 _ _) (h2 _ _) (h0 _ _) (h0' _ _)
    · exact mul_le_mul (h2 _ _) (h2 _ _) (h0 _ _) (h0' _ _)
  · rw [pairCov_boxLaw_of_notMem g b J h]
    exact mul_nonneg zero_le_two (add_nonneg (mul_nonneg (h0' _ _) (h0' _ _)) (mul_nonneg (h0' _ _) (h0' _ _)))

/-- A translation of the set and of the sites does not change the moments. -/
private theorem spinMoment_boxLaw_shift (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (a : Site) {m : ℕ} (x : Fin m → Site) :
    spinMoment (boxLaw g b J (shifted Λ a) 0) univ x = spinMoment (boxLaw g b J Λ 0) univ fun i => a + x i := by
  by_cases hx : ∀ i, x i ∈ shifted Λ a
  · have hx' (i : Fin m) : a + x i ∈ Λ := mem_shifted.1 (hx i)
    let e : shifted Λ a ≃ Λ :=
      ⟨fun y => ⟨a + y, mem_shifted.1 y.2⟩, fun y => ⟨-a + y, mem_shifted.2 (by rw [add_neg_cancel_left]; exact y.2)⟩,
        fun y => Subtype.ext (neg_add_cancel_left _ _), fun y => Subtype.ext (add_neg_cancel_left _ _)⟩
    have h1 : (kernelMatrix J Λ).submatrix e e = kernelMatrix J (shifted Λ a) := by
      ext y z
      exact congrArg J (add_sub_add_left_eq_sub _ _ _)
    have h2 := FreeInequalities.ferroLaw_map_equiv e g b (kernelMatrix J Λ) 0
    rw [h1] at h2
    have h3 := spinMoment_boxLaw_coe g b J univ fun i => (⟨x i, hx i⟩ : shifted Λ a)
    have h4 := spinMoment_boxLaw_coe g b J univ fun i => (⟨a + x i, hx' i⟩ : Λ)
    refine h3.trans (Eq.trans ?_ h4.symm)
    have h5 := spinMoment_map (ferroLaw g b (kernelMatrix J Λ) 0) e univ fun i => (⟨x i, hx i⟩ : shifted Λ a)
    rw [h2] at h5
    exact h5
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    rw [spinMoment_boxLaw_of_notMem g b J (mem_univ i) hi, spinMoment_boxLaw_of_notMem g b J (mem_univ i) fun h => hi (mem_shifted.2 h)]

theorem pairCov_boxLaw_shift (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (Λ : Finset Site) (a y u v : Site) :
    pairCov (boxLaw g b J (shifted Λ a) 0) 0 y u v = pairCov (boxLaw g b J Λ 0) a (a + y) (a + u) (a + v) := by
  have e4 : (fun i => a + ![0, y, u, v] i) = ![a, a + y, a + u, a + v] := by
    funext i
    fin_cases i
    · exact add_zero a
    all_goals rfl
  have e2 (z w : Site) : (fun i => a + ![z, w] i) = ![a + z, a + w] := by
    funext i
    fin_cases i <;> rfl
  rw [pairCov, pairCov, spinMoment_boxLaw_shift, spinMoment_boxLaw_shift, spinMoment_boxLaw_shift, e4, e2, e2, add_zero]

end Box

end Phi44Eps.Proofs.PressureSecond
