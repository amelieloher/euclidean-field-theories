module

public import Phi44Eps.Proofs.S9.LinearLoss.HeatRows
public import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S9.BackwardPath.Blend
import Phi44Eps.Proofs.S5.Sources.Test

/-!
# Extension of differentiated lattice heat rows

Paper `paper/phi44eps.tex`, lines 3175 and 3270. To estimate the derivative
of a pushed direction, apply the lattice differences to both entries of
`Q_r`. The interpolation in the second entry uses only the differences
through order two in that entry.
-/

public section

namespace Phi44Eps.Proofs.LinearLoss

open BackPath KernelNorm

private def shiftDirs (dirs : List (Fin 3)) : Site := dirs.foldr (fun i z => Pi.single i 1 + z) 0

private theorem shiftDirs_norm (dirs : List (Fin 3)) : siteNorm (shiftDirs dirs) ≤ dirs.length := by
  induction dirs with
  | nil =>
    simp [shiftDirs, siteNorm, siteToSpace]
    rfl
  | cons i ds ih =>
    have hs : siteNorm (Pi.single i (1 : ℤ)) = 1 := by
      rw [siteNorm_eq, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    have he : shiftDirs (i :: ds) = Pi.single i (1 : ℤ) + shiftDirs ds := rfl
    rw [he, List.length_cons, Nat.cast_succ]
    calc _ ≤ siteNorm (Pi.single i (1 : ℤ)) + siteNorm (shiftDirs ds) := Sources.siteNorm_add_le _ _
      _ ≤ 1 + (ds.length : ℝ) := add_le_add (le_of_eq hs) ih
      _ = _ := add_comm _ _

private theorem mixed_diff (A B : List (Fin 3)) (Q : Site → ℝ) (x y : Site) :
    iteratedLatticeDiff B (fun v => iteratedLatticeDiff A (fun w => Q (w - v)) x) y =
      (-1 : ℝ) ^ B.length * iteratedLatticeDiff (B ++ A) Q (x - y - shiftDirs B) := by
  induction B generalizing y with
  | nil =>
    simpa [shiftDirs, iteratedLatticeDiff] using iteratedLatticeDiff_shift A 1 Q y x
  | cons i ds ih =>
    change iteratedLatticeDiff ds _ (y + Pi.single i 1) - iteratedLatticeDiff ds _ y = _
    rw [ih, ih]
    simp only [List.length_cons, List.cons_append, pow_succ, iteratedLatticeDiff, List.foldr_cons, latticeDiff, shiftDirs]
    have e1 : x - (y + Pi.single i 1) - shiftDirs ds = x - y - (Pi.single i 1 + shiftDirs ds) := by abel
    have e2 : x - y - (Pi.single i 1 + shiftDirs ds) + Pi.single i 1 = x - y - shiftDirs ds := by abel
    simp only [shiftDirs] at e1 e2
    rw [e1, e2]
    ring

/-- The extension of a row after differences in its first entry, with a
uniform bound for the derivatives in its second entry. -/
theorem exists_heatRow_extension : ∃ C : ℝ, 0 < C ∧
    ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ r : ℝ, 1 ≤ r → ∀ A : List (Fin 3), A.length ≤ 2 → ∀ x : Site,
    ∃ u : Space → ℝ, ContDiff ℝ 2 u ∧
      unitSource ε r u = (fun y => iteratedLatticeDiff A (fun w => flowKernel ε r (w - y)) x) ∧
      ∀ z, HasJet (C * r⁻¹ ^ A.length * r ^ (-((3 + alphaExp ε) / 2)) * Real.exp (-‖scaledSite r x - z‖)) u z := by
  obtain ⟨C, hC, hrow⟩ := exists_flowRow_bound
  obtain ⟨D, hD, hblend⟩ := exists_jet_blend_le
  refine ⟨D * C * Real.exp 6, by positivity, fun ε hε r hr A hA x => ?_⟩
  have hr0 := one_pos.trans_le hr
  set s := (3 + alphaExp ε) / 2
  let w : Field := fun y => iteratedLatticeDiff A (fun z => flowKernel ε r (z - y)) x
  let u : Space → ℝ := r ^ s • fun z => blend 0 w (r • z)
  have hb : ContDiff ℝ 2 (blend 0 w) := (blend_contDiff 0 w).of_le (by norm_num)
  have hu : ContDiff ℝ 2 (fun z : Space => blend 0 w (r • z)) := hb.comp (contDiff_id.const_smul r)
  refine ⟨u, contDiff_const.smul hu, ?_, ?_⟩
  · funext y
    simp only [unitSource, u, Pi.smul_apply, smul_eq_mul, scaledSite, smul_inv_smul₀ hr0.ne', blend_site]
    rw [← mul_assoc, ← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero, one_mul]
  · intro z m hm
    have hm' : (m : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hm
    have hloc : ∀ (i : Fin m → Fin 3) y, ‖siteToSpace y - r • z‖ ≤ 4 →
        |iteratedLatticeDiff (List.ofFn i) w y| ≤ C * r⁻¹ ^ (m + A.length) * (r ^ (-s)) ^ 2 *
          (Real.exp 6 * Real.exp (-‖scaledSite r x - z‖)) := by
      intro i y hy
      dsimp only [w]
      rw [mixed_diff, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      let B := List.ofFn i
      have hlen : (B ++ A).length ≤ 4 := by simp [B]; omega
      have h := hrow ε hε r hr (B ++ A) hlen (x - shiftDirs B) y
      have he : iteratedLatticeDiff (B ++ A) (fun v => flowKernel ε r (v - y)) (x - shiftDirs B) =
          iteratedLatticeDiff (B ++ A) (flowKernel ε r) (x - y - shiftDirs B) := by
        simpa [sub_right_comm] using iteratedLatticeDiff_shift (B ++ A) 1 (flowKernel ε r) y (x - shiftDirs B)
      rw [he] at h
      have hdist : ‖scaledSite r x - z‖ ≤ 6 + ‖scaledSite r (x - shiftDirs B) - scaledSite r y‖ := by
        have h1 : ‖scaledSite r y - z‖ ≤ 4 := by
          rw [scaledSite, ← inv_smul_smul₀ hr0.ne' z, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le)]
          exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.2 hr0.le)).trans (mul_le_of_le_one_left (by norm_num) (inv_le_one_of_one_le₀ hr))
        have h2 : ‖scaledSite r x - scaledSite r (x - shiftDirs B)‖ ≤ 2 := by
          rw [scaledSite, scaledSite, ← smul_sub, siteToSpace_sub, sub_sub_cancel,
            norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr0.le)]
          refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hr)).trans ?_
          change siteNorm (shiftDirs B) ≤ 2
          exact (shiftDirs_norm B).trans (by simp [B]; exact_mod_cast hm)
        have h3 := norm_sub_le_norm_sub_add_norm_sub (scaledSite r x) (scaledSite r (x - shiftDirs B)) z
        have h4 := norm_sub_le_norm_sub_add_norm_sub (scaledSite r (x - shiftDirs B)) (scaledSite r y) z
        linarith
      refine h.trans ?_
      simp only [List.length_append, B, List.length_ofFn]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have hjet := hblend w hm (r • z) _ hloc
    change ‖iteratedFDeriv ℝ m u z‖ ≤ _
    dsimp only [u]
    rw [iteratedFDeriv_const_smul_apply (hu.of_le hm').contDiffAt,
      iteratedFDeriv_comp_const_smul r (hb.of_le hm'), norm_smul, norm_smul, norm_pow,
      Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _), Real.norm_of_nonneg hr0.le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjet (pow_nonneg hr0.le _)) (Real.rpow_nonneg hr0.le _)).trans_eq ?_
    have e1 : r ^ s * r ^ (-s) = 1 := by rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
    have e2 : r ^ m * r⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow]
    rw [pow_add, pow_two]
    calc _ = D * C * Real.exp 6 * (r ^ m * r⁻¹ ^ m) * (r ^ s * r ^ (-s)) * r⁻¹ ^ A.length * r ^ (-s) * Real.exp (-‖scaledSite r x - z‖) := by ring
      _ = _ := by rw [e1, e2, mul_one, mul_one]

end Phi44Eps.Proofs.LinearLoss
