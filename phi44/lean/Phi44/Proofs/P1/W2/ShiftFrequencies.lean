module

public import Phi44.Defs.P1.LatticeOps
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Geometry of the shifted reciprocal lattice (paper lines 3389 and 3401). -/

public noncomputable section

open WithLp

namespace Phi44.Proofs.W2

local notation "E" => EuclideanSpace ℝ (Fin 4)

private theorem abs_int_ge_one {k : ℤ} (hk : k ≠ 0) : (1 : ℝ) ≤ |(k : ℝ)| := by
  rcases lt_or_gt_of_ne hk with hn | hp
  · have hm : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    rw [abs_of_nonpos (hm.trans (by norm_num))]
    linarith
  · have hm : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    exact hm.trans (le_abs_self _)

/-- Adding an integer reciprocal-lattice shift cannot shorten a momentum in
the first Brillouin zone. -/
theorem norm_le_shiftedMomentum {p : E} (hp : ofLp p ∈ brillouinZone) {D : ℝ}
    (hD : 0 ≤ D) (k : Fin 4 → ℤ) :
    ‖D • p‖ ≤ ‖D • (p + (2 * Real.pi) • (toLp 2 (fun i => (k i : ℝ)) : E))‖ := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hD]
  apply mul_le_mul_of_nonneg_left _ hD
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  by_cases hk : k i = 0
  · simp [hk]
  · have hi : |p i| ≤ Real.pi := abs_le.mpr ⟨hp.1 i, hp.2 i⟩
    have hπ : 0 < Real.pi := Real.pi_pos
    have hshift : 2 * Real.pi ≤ |2 * Real.pi * (k i : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      exact le_mul_of_one_le_right (by positivity) (abs_int_ge_one hk)
    have htri := abs_add_le (p i + 2 * Real.pi * (k i : ℝ)) (-p i)
    rw [add_neg_cancel_comm, abs_neg] at htri
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hi, htri, hshift]) 2

/-- Distinct integer shifts have distance at least the angular spacing. -/
theorem separated_shiftedMomentum (q : E) {R : ℝ} (hR : 0 ≤ R) :
    ∀ k j : Fin 4 → ℤ, k ≠ j →
      2 * Real.pi * R ≤ dist
        (q + (2 * Real.pi * R) • (toLp 2 (fun i => (k i : ℝ)) : E))
        (q + (2 * Real.pi * R) • (toLp 2 (fun i => (j i : ℝ)) : E)) := by
  intro k j hkj
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hkj
  rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply le_mul_of_one_le_right (by positivity)
  have hn := PiLp.norm_apply_le (p := 2)
    ((toLp 2 (fun i => (k i : ℝ)) : E) - (toLp 2 (fun i => (j i : ℝ)) : E)) i
  have h : (1 : ℝ) ≤ |(k i : ℝ) - (j i : ℝ)| := by
    simpa only [Int.cast_sub] using abs_int_ge_one (sub_ne_zero.mpr hi)
  exact h.trans (by simpa only [PiLp.sub_apply, PiLp.toLp_apply, Real.norm_eq_abs] using hn)

end Phi44.Proofs.W2
