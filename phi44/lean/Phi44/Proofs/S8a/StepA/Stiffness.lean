module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar estimates at the stiffness fit

The mean value theorem in Step 3 (paper lines 2059–2068) uses the fitted
slope for the shift and the reference second moment for its leading term.
-/

namespace Phi44.Proofs

/-- A fitted slope bounded below by (1/2) gives the bound on the shift.
A positive reference slope bounded below by (1/2) may replace the fitted
slope in the leading term at the stated cost. -/
public theorem stepA_stiffnessEstimate {ψ D : ℝ → ℝ} {ν ν' d p e j E J L : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (hν' : ν' ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hD : ∀ v ∈ Set.Icc (1 / 2 : ℝ) 2,
      HasDerivWithinAt ψ (D v) (Set.Icc (1 / 2) 2) v ∧ 1 / 2 ≤ D v ∧ |D v - d| ≤ L)
    (hd : 1 / 2 ≤ d) (hroot : ψ ν' = 0) (hψ : ψ ν = -p + e + j)
    (he : |e| ≤ E) (hj : |j| ≤ J) :
    |ν' - ν| ≤ 2 * (|p| + E + J) ∧
    |ν' - (ν + p / d)| ≤ 2 * (E + J) + 4 * |p| * L := by
  have hline : ∃ v ∈ Set.Icc (1 / 2 : ℝ) 2, ψ ν' - ψ ν = D v * (ν' - ν) := by
    rcases lt_trichotomy ν ν' with hlt | heq | hlt
    · have hsub : Set.Icc ν ν' ⊆ Set.Icc (1 / 2 : ℝ) 2 := Set.Icc_subset_Icc hν.1 hν'.2
      have hcont : ContinuousOn ψ (Set.Icc ν ν') := fun v hv =>
        ((hD v (hsub hv)).1.continuousWithinAt).mono hsub
      have hsub' : Set.Ioo ν ν' ⊆ Set.Icc (1 / 2 : ℝ) 2 := Set.Ioo_subset_Icc_self.trans hsub
      have hdev : ∀ v ∈ Set.Ioo ν ν', HasDerivAt ψ (D v) v := fun v hv =>
        ((hD v (hsub' hv)).1.mono hsub').hasDerivAt (isOpen_Ioo.mem_nhds hv)
      obtain ⟨v, hv, h⟩ := exists_hasDerivAt_eq_slope ψ D hlt hcont hdev
      exact ⟨v, hsub' hv, by rw [h]; field_simp⟩
    · exact ⟨ν, hν, by rw [heq, sub_self, sub_self, mul_zero]⟩
    · have hsub : Set.Icc ν' ν ⊆ Set.Icc (1 / 2 : ℝ) 2 := Set.Icc_subset_Icc hν'.1 hν.2
      have hcont : ContinuousOn ψ (Set.Icc ν' ν) := fun v hv =>
        ((hD v (hsub hv)).1.continuousWithinAt).mono hsub
      have hsub' : Set.Ioo ν' ν ⊆ Set.Icc (1 / 2 : ℝ) 2 := Set.Ioo_subset_Icc_self.trans hsub
      have hdev : ∀ v ∈ Set.Ioo ν' ν, HasDerivAt ψ (D v) v := fun v hv =>
        ((hD v (hsub' hv)).1.mono hsub').hasDerivAt (isOpen_Ioo.mem_nhds hv)
      obtain ⟨v, hv, h⟩ := exists_hasDerivAt_eq_slope ψ D hlt hcont hdev
      refine ⟨v, hsub' hv, ?_⟩
      have hh : ψ ν - ψ ν' = D v * (ν - ν') := by rw [h]; field_simp
      linarith only [hh]
  obtain ⟨v, hv, hline⟩ := hline
  obtain ⟨_, hDv, happrox⟩ := hD v hv
  have hvpos : 0 < D v := by linarith only [hDv]
  have hdpos : 0 < d := by linarith only [hd]
  have hshift : ν' - ν = (p - (e + j)) / D v := by
    apply (eq_div_iff hvpos.ne').mpr
    rw [hroot, hψ] at hline
    linarith only [hline]
  have hij : |e + j| ≤ E + J := (abs_add_le ..).trans (add_le_add he hj)
  have hinv : (D v)⁻¹ ≤ 2 := (inv_le_comm₀ hvpos (by norm_num)).mpr (by norm_num; exact hDv)
  have hprod : (d * D v)⁻¹ ≤ 4 := by
    have hs : (1 / 4 : ℝ) ≤ d * D v := by nlinarith only [mul_le_mul hd hDv (by norm_num) hdpos.le]
    exact (inv_le_comm₀ (mul_pos hdpos hvpos) (by norm_num)).mpr (by norm_num; exact hs)
  constructor
  · rw [hshift, div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hvpos.le)]
    calc
      _ ≤ (|p| + (E + J)) * 2 := mul_le_mul
        ((abs_sub _ _).trans (add_le_add_right hij _)) hinv (inv_nonneg.mpr hvpos.le)
        (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans hij))
      _ = _ := by ring
  · have hidentity :
        ν' - (ν + p / d) = -(e + j) / D v + p * (d - D v) / (d * D v) := by
      rw [show ν' - (ν + p / d) = ν' - ν - p / d by ring, hshift]
      field_simp
      ring
    rw [hidentity]
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [div_eq_mul_inv, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr hvpos.le)]
      calc
        _ ≤ (E + J) * 2 := mul_le_mul hij hinv (inv_nonneg.mpr hvpos.le) ((abs_nonneg _).trans hij)
        _ = _ := by ring
    · rw [div_eq_mul_inv, abs_mul, abs_mul, abs_sub_comm d,
        abs_of_nonneg (inv_nonneg.mpr (mul_pos hdpos hvpos).le)]
      calc
        _ ≤ (|p| * L) * 4 := mul_le_mul
          (mul_le_mul_of_nonneg_left happrox (abs_nonneg _)) hprod
          (inv_nonneg.mpr (mul_pos hdpos hvpos).le)
          (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans happrox))
        _ = _ := by ring

end Phi44.Proofs
