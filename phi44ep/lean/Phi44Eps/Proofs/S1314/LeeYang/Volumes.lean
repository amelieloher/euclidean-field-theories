module

public import Phi44Eps.Defs.P1a.Thermodynamics
public import Phi44Eps.Proofs.Foundations.PressureSecond.Average
public import Phi44Eps.Proofs.S1314.UniformField.Partition
import Phi44Eps.Proofs.Foundations.Pressure.Cubes
import Phi44Eps.Proofs.S1314.LeeYang.Calculus
import Phi44Eps.Proofs.S1314.LeeYang.Finite
import Phi44Eps.Proofs.S1314.UniformField.Law
import Phi44Eps.Proofs.S5.FreeInequalities.Invariant
import Phi44Eps.Proofs.S5.FreeState.Volume
import Phi44Eps.Proofs.S5.Signs.Normalisation

/-!
# The means per site in finite volumes

Paper `paper/phi44eps.tex`, lines 4637–4647.

* `volume_increment`: the increments of `c log Z(h)` lie between those with the slopes `c ∑_x E_h[φ(x)]` at the two ends;
* `ferroLaw_congr_diagonal`: for `g = ∞` the diagonal of the matrix does not change the law;
* `tendsto_box_mean`: "In a cube the mean of a fixed spin increases with the cube." The means over the cubes converge to the mean of `φ(0)` in the free state;
* `sum_torus_mean`: on a torus all sites have the same mean.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.UniformLeeYang

open UniformField

section Finite

variable {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} {J J' : Matrix X X ℝ}

/-- The increments of `c log Z(h)` for `0 ≤ h ≤ h'`. -/
theorem volume_increment (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) {c : ℝ} (hc : 0 ≤ c) {h h' : ℝ} (h0 : 0 ≤ h) (hh : h ≤ h') :
    (h' - h) * (c * ∑ x, fieldMean (ferroLaw g b J fun _ => h) x) ≤
        c * Real.log (partitionIntegral g b J fun _ => h') - c * Real.log (partitionIntegral g b J fun _ => h) ∧
      c * Real.log (partitionIntegral g b J fun _ => h') - c * Real.log (partitionIntegral g b J fun _ => h) ≤
        (h' - h) * (c * ∑ x, fieldMean (ferroLaw g b J fun _ => h') x) := by
  refine increment_le (f := fun h => c * Real.log (partitionIntegral g b J fun _ => h)) (m := fun h => c * ∑ x, fieldMean (ferroLaw g b J fun _ => h) x)
    (fun h => (hasDerivAt_log_partitionIntegral hgb.1 b J h).const_mul c) (fun s hs t ht hst => ?_) h0 hh
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => fieldMean_mono hgb hJ x hs ht hst) hc

/-- Matrices that agree off the diagonal, and on it for `g < ∞`, have the same law. -/
theorem ferroLaw_congr_diagonal (hgb : IsFerroParam g b) (h1 : g ≠ ⊤ → J' = J) (h2 : ∀ x y, x ≠ y → J' x y = J x y) (h : X → ℝ) :
    ferroLaw g b J' h = ferroLaw g b J h := by
  by_cases hg : g = ⊤
  · subst hg
    exact (isingNormalisation X b (hgb.2 rfl) J h).1 J' h2
  · rw [h1 hg]

end Finite

section Box

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

private theorem fieldMean_boxLaw (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (h : ℝ) {Λ : Finset Site} (h0 : (0 : Site) ∈ Λ) :
    fieldMean (boxLaw g b J Λ fun _ => h) 0 = fieldMean (ferroLaw g b (kernelMatrix J Λ) fun _ => h) ⟨0, h0⟩ := by
  rw [fieldMean, FreeState.integral_boxLaw _ _ _ _ _ (by fun_prop)]
  simp only [extendZero, h0, dite_true, fieldMean, finiteLaw]

/-- The set `Λ - x` as a set of names for the sites of `Λ`. -/
private def shiftEquiv (Λ : Finset Site) (x : Site) : PressureSecond.shifted Λ x ≃ Λ where
  toFun y := ⟨x + y.1, PressureSecond.mem_shifted.1 y.2⟩
  invFun z := ⟨-x + z.1, PressureSecond.mem_shifted.2 (by rw [add_neg_cancel_left]; exact z.2)⟩
  left_inv y := Subtype.ext (neg_add_cancel_left x y.1)
  right_inv z := Subtype.ext (add_neg_cancel_left x z.1)

/-- The mean of the spin at `x` in `Λ` is that of the spin at `0` in `Λ - x`. -/
private theorem fieldMean_shift (g : ℝ≥0∞) (b : ℝ) (J : Site → ℝ) (h : ℝ) (Λ : Finset Site) (x : Λ) :
    fieldMean (ferroLaw g b (kernelMatrix J Λ) fun _ => h) x = fieldMean (boxLaw g b J (PressureSecond.shifted Λ x) fun _ => h) 0 := by
  have h0 : (0 : Site) ∈ PressureSecond.shifted Λ x := PressureSecond.mem_shifted.2 (by rw [add_zero]; exact x.2)
  let e := shiftEquiv Λ x
  have h1 := FreeInequalities.ferroLaw_map_equiv e g b (kernelMatrix J Λ) fun _ => h
  have h2 : (kernelMatrix J Λ).submatrix e e = kernelMatrix J (PressureSecond.shifted Λ x) := by
    ext y z
    exact congrArg J (add_sub_add_left_eq_sub y.1 z.1 x.1)
  have h3 : e ⟨0, h0⟩ = x := Subtype.ext (add_zero x.1)
  have hm : Measurable fun (φ : Λ → ℝ) (y : PressureSecond.shifted Λ x) => φ (e y) := by fun_prop
  rw [fieldMean_boxLaw g b J h h0, ← h2, ← h1, fieldMean, fieldMean, integral_map hm.aemeasurable (measurable_pi_apply _).aestronglyMeasurable]
  simp only [h3]

private theorem spinMoment_one {Y : Type*} (μ : Measure (Y → ℝ)) (x : Y) : spinMoment μ univ (fun _ : Fin 1 => x) = fieldMean μ x := by
  simp [spinMoment, fieldMean]

/-- The means over the cubes converge to the mean of `φ(0)` in the free state. -/
theorem tendsto_box_mean (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun n : ℕ => (#(box n) : ℝ)⁻¹ * ∑ x, fieldMean (ferroLaw g b (kernelMatrix J (box n)) fun _ => h) x) atTop
      (𝓝 (fieldMean (freeState g b J fun _ => h) 0)) := by
  set T : Finset Site → ℝ := fun Λ => fieldMean (boxLaw g b J Λ fun _ => h) 0 with hT
  have hlim : Tendsto T atTop (𝓝 (fieldMean (freeState g b J fun _ => h) 0)) := by
    simp only [hT, ← spinMoment_one]
    exact tendsto_spinMoment_field hgb hJ hh _ _
  have hmono : Monotone T := by
    simp only [hT, ← spinMoment_one]
    exact FreeState.monotone_spinMoment_boxLaw hgb hJ (fun _ => hh) _
  have h0 : T ∅ = 0 := by
    simp only [hT, fieldMean]
    rw [FreeState.integral_boxLaw _ _ _ _ _ (by fun_prop)]
    simp [extendZero]
  have hB (Λ : Finset Site) : |T Λ| ≤ fieldMean (freeState g b J fun _ => h) 0 := by
    rw [abs_of_nonneg (h0.ge.trans (hmono (empty_subset Λ)))]
    exact hmono.ge_of_tendsto hlim Λ
  refine (PressureSecond.tendsto_box_average hB hlim).congr fun n => ?_
  rw [← sum_coe_sort (box n)]
  exact congrArg _ (sum_congr rfl fun x _ => (fieldMean_shift g b J h (box n) x).symm)

end Box

/-- On a torus all sites have the same mean. -/
theorem sum_torus_mean (N : ℕ) [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (D : TorusSite N → ℝ) (h : ℝ) :
    ((N : ℝ) ^ 3)⁻¹ * ∑ x, fieldMean (torusLaw N ε g lam D fun _ => h) x = fieldMean (torusLaw N ε g lam D fun _ => h) 0 := by
  have h1 (a : TorusSite N) : fieldMean (torusLaw N ε g lam D fun _ => h) a = fieldMean (torusLaw N ε g lam D fun _ => h) 0 := by
    have hm : Measurable fun (φ : TorusField N) (x : TorusSite N) => φ (x + a) := by fun_prop
    conv_rhs => rw [← freeStateInvariant.2 N ε g lam D h a, fieldMean, integral_map hm.aemeasurable (measurable_pi_apply _).aestronglyMeasurable]
    simp only [zero_add, fieldMean]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hc : (Fintype.card (TorusSite N) : ℝ) = (N : ℝ) ^ 3 := by simp [ZMod.card]
  simp only [h1]
  rw [sum_const, card_univ, nsmul_eq_mul, hc, inv_mul_cancel_left₀ (pow_ne_zero 3 hN)]

end Phi44Eps.Proofs.UniformLeeYang
