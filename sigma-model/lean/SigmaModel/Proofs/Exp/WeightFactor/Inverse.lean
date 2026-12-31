module

public import SigmaModel.Proofs.Obs.Window.Finite
import SigmaModel.Proofs.Bg.Gauss.Algebra.LogDet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Finite inverse perturbations (L7073–L7078)
The entry estimates adapt SigmaModel/Proofs/Bg/Lattice/Matrix/SpectralBounds.lean
in this repository.
-/

public section

namespace SigmaModel.WeightFactor

open Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A coercive matrix has inverse entries bounded by the reciprocal coercivity constant. -/
theorem inverse_entry_bound {A : Matrix ι ι ℝ} (hdet : IsUnit A.det) {c : ℝ}
    (hc : 0 < c) (hquad : ∀ x : ι → ℝ, c * (∑ i, x i ^ 2) ≤ ∑ i, x i * (A *ᵥ x) i)
    (i j : ι) : |A⁻¹ i j| ≤ c⁻¹ := by
  let x : ι → ℝ := fun k => A⁻¹ k j
  have Ax : A *ᵥ x = Pi.single j 1 := by
    change A *ᵥ (A⁻¹).col j = _
    rw [← mulVec_single_one, mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  have hx : c * (∑ k, x k ^ 2) ≤ x j := by
    simpa [Ax, Pi.single_apply, mul_ite] using hquad x
  have hcoord (k : ι) : c * x k ^ 2 ≤ x j :=
    (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ k)) hc.le).trans hx
  have hj : c * x j ≤ 1 := by
    by_contra! h
    have hp : 0 < x j := pos_of_mul_pos_right (zero_lt_one.trans h) hc.le
    have hh := mul_lt_mul_of_pos_right h hp
    nlinarith only [hh, hcoord j]
  have hi : (c * |x i|) ^ 2 ≤ 1 ^ 2 := calc
    _ = c * (c * x i ^ 2) := by rw [mul_pow, sq_abs]; ring
    _ ≤ c * x j := mul_le_mul_of_nonneg_left (hcoord i) hc.le
    _ ≤ 1 ^ 2 := by simpa using hj
  have h := (sq_le_sq₀ (mul_nonneg hc.le (abs_nonneg _)) zero_le_one).mp hi
  change |x i| ≤ c⁻¹
  rw [← one_div]
  exact (le_div_iff₀ hc).2 (by rwa [mul_comm])

omit [DecidableEq ι] in
private theorem mul_entry_bound (X Y : Matrix ι ι ℝ) {R S : ℝ} (hR : 0 ≤ R)
    (hX : ∀ i j, |X i j| ≤ R) (hY : ∀ i j, |Y i j| ≤ S) (i j : ι) :
    |(X * Y) i j| ≤ (Fintype.card ι : ℝ) * (R * S) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, R * S := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hX i k) (hY k j) (abs_nonneg _) hR
    _ = _ := by simp [nsmul_eq_mul]

/-- A quantitative resolvent identity, expressed entrywise without choosing a matrix norm. -/
theorem inverse_entry_difference {A D : Matrix ι ι ℝ}
    (hA : IsUnit A.det) (hD : IsUnit D.det) {c t : ℝ}
    (hc : 0 < c) (hAD : ∀ i j, |A i j - D i j| ≤ t)
    (hAi : ∀ i j, |A⁻¹ i j| ≤ c⁻¹) (hDi : ∀ i j, |D⁻¹ i j| ≤ c⁻¹) (i j : ι) :
    |A⁻¹ i j - D⁻¹ i j| ≤ ((Fintype.card ι : ℝ) ^ 2 * (c⁻¹) ^ 2) * t := by
  have hdiff : A⁻¹ - D⁻¹ = A⁻¹ * (D - A) * D⁻¹ := by
    rw [mul_sub, sub_mul, Matrix.mul_assoc A⁻¹ D D⁻¹, mul_nonsing_inv D hD,
      mul_one, nonsing_inv_mul A hA, one_mul]
  have hDA (i j : ι) : |(D - A) i j| ≤ t := by
    simpa only [Matrix.sub_apply, abs_sub_comm] using hAD i j
  have ht : 0 ≤ t := (abs_nonneg _).trans (hAD i j)
  have hleft := mul_entry_bound A⁻¹ (D - A) (inv_nonneg.mpr hc.le) hAi hDA
  have h := mul_entry_bound (A⁻¹ * (D - A)) D⁻¹ (by positivity) hleft hDi i j
  change |(A⁻¹ - D⁻¹) i j| ≤ _
  rw [hdiff]
  exact h.trans_eq (by ring)

section Window

open ObsWindow

variable {V : Type} [DecidableEq V]
    {A D d : V → V → ℝ} {cs Cs a r t : ℝ}

/-- The window resolvent difference carries two powers of the shifted coercivity constant. -/
theorem windowInv_difference (hA : IsWindowPrecision A d cs Cs a r)
    (hD : IsWindowPrecision D d cs Cs a r) (hc : 0 < cs) (ht : 0 ≤ t)
    (hAD : ∀ i j, |A i j - D i j| ≤ t) (E : Finset V) (x y : V) (v : ℝ)
    (hv : 0 ≤ v) :
    |windowInv A d E r v y x - windowInv D d E r v y x| ≤
      (E.card : ℝ) ^ 2 * ((cs + v)⁻¹) ^ 2 * t := by
  classical
  let S := window d E r x
  by_cases hm : y ∈ S ∧ x ∈ S
  · rw [windowInv_apply hm.1 hm.2, windowInv_apply hm.1 hm.2]
    have hc' : 0 < cs + v := by linarith
    have hdetA := (precision_posDef hA hc S v hv).det_pos.ne'.isUnit
    have hdetD := (precision_posDef hD hc S v hv).det_pos.ne'.isUnit
    have hentry (i j : S) : |precision A S v i j - precision D S v i j| ≤ t := by
      rw [precision_apply, precision_apply, add_sub_add_right_eq_sub]
      exact hAD i j
    have hAi := inverse_entry_bound hdetA hc' (precision_coercive hA S v)
    have hDi := inverse_entry_bound hdetD hc' (precision_coercive hD S v)
    refine (inverse_entry_difference hdetA hdetD hc' hentry hAi hDi
      ⟨y, hm.1⟩ ⟨x, hm.2⟩).trans ?_
    have hcard : Fintype.card S ≤ E.card := by
      rw [Fintype.card_coe]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    gcongr
  · rw [windowInv_zero hm, windowInv_zero hm]
    simp only [sub_self, abs_zero]
    positivity

open MeasureTheory in
private theorem windowLog_integrable (hA : IsWindowPrecision A d cs Cs a r)
    (hc : 0 < cs) (E : Finset V) (x : V) (hx : x ∈ window d E r x) :
    IntegrableOn (fun v => windowInv A d E r v x x - (1 + v)⁻¹) (Set.Ioi 0) := by
  let S := window d E r x
  let i : S := ⟨x, hx⟩
  have h := ((Bg.LogResolvent.proof (precision A S 0)
    (precision_posDef hA hc S 0 le_rfl)).1 i).neg
  change IntegrableOn (fun v : ℝ => -((1 + v)⁻¹ - _)) (Set.Ioi 0) at h
  simpa only [precision, zero_smul, add_zero, windowInv_apply hx hx, neg_sub] using h

open MeasureTheory in
/-- The integrated diagonal resolvent is uniformly Lipschitz at fixed window geometry. -/
theorem windowLog_difference (hA : IsWindowPrecision A d cs Cs a r)
    (hD : IsWindowPrecision D d cs Cs a r) (hc : 0 < cs) (ht : 0 ≤ t)
    (hAD : ∀ i j, |A i j - D i j| ≤ t) (E : Finset V) (x : V) :
    |windowLog A d E r x - windowLog D d E r x| ≤
      (E.card : ℝ) ^ 2 * ((min cs 1)⁻¹) ^ 2 * t * (Real.pi / 2) := by
  classical
  let C := (E.card : ℝ) ^ 2 * ((min cs 1)⁻¹) ^ 2 * t
  have hC : 0 ≤ C := by dsimp [C]; positivity
  by_cases hx : x ∈ window d E r x
  · let f (v : ℝ) := windowInv A d E r v x x - (1 + v)⁻¹
    let g (v : ℝ) := windowInv D d E r v x x - (1 + v)⁻¹
    have hf : IntegrableOn f (Set.Ioi 0) := windowLog_integrable hA hc E x hx
    have hg : IntegrableOn g (Set.Ioi 0) := windowLog_integrable hD hc E x hx
    have hb : IntegrableOn (fun v : ℝ => C * (1 + v ^ 2)⁻¹) (Set.Ioi 0) :=
      integrable_inv_one_add_sq.integrableOn.const_mul _
    have hle (v : ℝ) (hv : 0 < v) : |f v - g v| ≤ C * (1 + v ^ 2)⁻¹ := by
      dsimp [f, g]
      rw [sub_sub_sub_cancel_right]
      refine (windowInv_difference hA hD hc ht hAD E x x v hv.le).trans ?_
      have hc' : 0 < min cs 1 := lt_min hc zero_lt_one
      have hh : min cs 1 * (1 + v) ≤ cs + v := by
        calc
          _ = min cs 1 + min cs 1 * v := by ring
          _ ≤ cs + 1 * v := add_le_add (min_le_left _ _)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hv.le)
          _ = _ := by ring
      have hi := (inv_le_inv₀ (by positivity : 0 < cs + v)
        (by positivity : 0 < min cs 1 * (1 + v))).2 hh
      calc
        _ ≤ (E.card : ℝ)^2 * (((min cs 1) * (1 + v))⁻¹)^2 * t := by gcongr
        _ = C * ((1 + v)^2)⁻¹ := by
          simp only [C, _root_.mul_inv_rev, mul_pow, inv_pow]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hC
          exact (inv_le_inv₀ (by positivity) (by positivity)).2 (by nlinarith)
    change |(∫ v in Set.Ioi (0 : ℝ), f v) - ∫ v in Set.Ioi (0 : ℝ), g v| ≤ _
    rw [← integral_sub hf hg]
    calc
      _ ≤ ∫ v in Set.Ioi (0 : ℝ), |f v - g v| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := volume.restrict (Set.Ioi 0)) (fun v => f v - g v)
      _ ≤ ∫ v in Set.Ioi (0 : ℝ), C * (1 + v ^ 2)⁻¹ := by
        apply integral_mono_ae (hf.sub hg).abs hb
        filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ)))]
          with v hv
        exact hle v hv
      _ = _ := by
        simp only [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, C]
  · have hz (v : ℝ) : windowInv A d E r v x x = windowInv D d E r v x x := by
      rw [windowInv_zero (fun h => hx h.1), windowInv_zero (fun h => hx h.1)]
    simp only [windowLog, hz, sub_self, abs_zero]
    exact mul_nonneg hC (by positivity)

end Window
end SigmaModel.WeightFactor
