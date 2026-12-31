module

public import SigmaModel.Proofs.Drift.OneStep.StripAlgebra
import SigmaModel.Proofs.Drift.Schur.Input

/-!
# Scalar jet paths in the Schur neighborhood

L2387–L2390 and L2406–L2412. A perturbation with zero affine coefficient
preserves the affine coefficient along the entire scalar path.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep

theorem scalar_weighted_add {h : ℝ} {k k' : Lattice → ℝ}
    (hk : Summable (fun x => |k x| * Real.exp (h * latticeSize x)))
    (hk' : Summable (fun x => |k' x| * Real.exp (h * latticeSize x))) :
    Summable (fun x => |(k + k') x| * Real.exp (h * latticeSize x)) := by
  refine (hk.add hk').of_nonneg_of_le (fun _ => by positivity) fun x => ?_
  simp only [Pi.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_nonneg _)

theorem stripNorm_add_le {h : ℝ} {k k' : Lattice → ℝ} (hh : 0 < h)
    (hk : Summable (fun x => |k x| * Real.exp (h * latticeSize x)))
    (hk' : Summable (fun x => |k' x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, k (-x) = k x) (he' : ∀ x, k' (-x) = k' x) :
    driftStripNorm (k + k') h ≤ driftStripNorm k h + driftStripNorm k' h := by
  have hneg : Summable (fun x => |(-k') x| * Real.exp (h * latticeSize x)) := by simpa using hk'
  have hnegN : driftStripNorm (-k') h ≤ driftStripNorm k' h := by
    simpa using stripNorm_smul_le (h := h) k' (-1)
  have hsub := stripNorm_sub_le hh hk hneg he (fun x => congrArg Neg.neg (he' x))
  exact (by simpa only [sub_neg_eq_add] using hsub :
    driftStripNorm (k + k') h ≤ driftStripNorm k h + driftStripNorm (-k') h).trans
      (add_le_add le_rfl hnegN)

theorem scalar_affine_moment {h : ℝ} {k : Lattice → ℝ} (hh : 0 < h)
    (hk : Summable (fun x => |k x| * Real.exp (h * latticeSize x))) (he : ∀ x, k (-x) = k x) :
    Summable (fun x => (x 0 : ℝ) ^ 2 * k x) := by
  obtain ⟨M, _, hM⟩ := DriftSchur.stripMomentBound hh 2
  have hN := DriftSchur.stripNorm_finite hh hk he
  obtain ⟨hs, _⟩ := hM ENNReal.toReal_nonneg hk he (ENNReal.ofReal_toReal hN).ge
  refine hs.of_norm_bounded fun x => ?_
  have hcoord : |(x 0 : ℝ)| ≤ latticeSize x :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x j : ℝ)) (Finset.mem_univ 0)
  have hx : 0 ≤ latticeSize x := (abs_nonneg _).trans hcoord
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm (|(x 0 : ℝ)| ^ 2)]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hcoord 2).trans ?_)
    (abs_nonneg _)
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

theorem affine_add {k k' : Lattice → ℝ}
    (hk : Summable (fun x => (x 0 : ℝ) ^ 2 * k x))
    (hk' : Summable (fun x => (x 0 : ℝ) ^ 2 * k' x)) :
    driftAffine (k + k') = driftAffine k + driftAffine k' := by
  simp only [driftAffine, Pi.add_apply, mul_add, hk.tsum_add hk']
  ring

/-- A row of a scalar jet can be perturbed by any weighted kernel of
zero affine coefficient, within the remaining strip radius. -/
theorem scalar_perturb {h ε : ℝ} {F : FormClass} {k D : Lattice → ℝ}
    (hh : 0 < h)
    (hk : IsDriftScalar F h 0 k)
    (hD : Summable (fun x => |D x| * Real.exp (h * latticeSize x)))
    (hz : (∑' x, D x) = 0)
    (hSym : ∀ x, D (quarterTurn x) = D x ∧ D (swapAxes x) = D x)
    (hAffine : driftAffine D = 0) (hN : driftStripNorm D h ≤ ENNReal.ofReal ε) :
    IsDriftScalar F h ε (k + D) ∧ driftAffine (k + D) = driftAffine k := by
  obtain ⟨hs, hsum, hsym, k₀, hForm, hs₀, hclose⟩ := hk
  have he : ∀ x, k (-x) = k x := even_of_turn fun x => (hsym x).1
  have heD : ∀ x, D (-x) = D x := even_of_turn fun x => (hSym x).1
  have he₀ : ∀ x, k₀ (-x) = k₀ x := even_of_turn hForm.turn
  have hediff : ∀ x, (k - k₀) (-x) = (k - k₀) x := fun x => congrArg₂ (· - ·) (he x) (he₀ x)
  have hclose' : driftStripNorm (k - k₀) h = 0 := le_antisymm (by simpa using hclose) zero_le
  have hweighted : Summable (fun x => |(k + D) x| * Real.exp (h * latticeSize x)) :=
    scalar_weighted_add hs hD
  have hPlain (q : Lattice → ℝ)
      (hq : Summable (fun x => |q x| * Real.exp (h * latticeSize x))) :
      Summable q := by
    refine hq.of_norm_bounded fun x => ?_
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  refine ⟨⟨hweighted, ?_, ?_, k₀, hForm, hs₀, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, (hPlain k hs).tsum_add (hPlain D hD), hsum, hz, add_zero]
  · intro x
    exact ⟨congrArg₂ (· + ·) (hsym x).1 (hSym x).1,
      congrArg₂ (· + ·) (hsym x).2 (hSym x).2⟩
  · rw [show k + D - k₀ = k - k₀ + D by abel]
    exact (stripNorm_add_le hh (DriftSchur.weighted_sub hs hs₀) hD hediff heD).trans
      (by simpa only [hclose', zero_add] using hN)
  · rw [affine_add (scalar_affine_moment hh hs he) (scalar_affine_moment hh hD heD),
      hAffine, add_zero]

end SigmaModel.DriftMapOneStepBounds
