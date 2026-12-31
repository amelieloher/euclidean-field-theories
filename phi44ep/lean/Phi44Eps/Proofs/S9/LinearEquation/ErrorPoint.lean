module

public import Phi44Eps.Proofs.S9.LinearEquation.Laws
public import Phi44Eps.Proofs.S9.LinearEquation.PointData
import Phi44Eps.Proofs.S9.LinearEquation.Cumulant
import Phi44Eps.Proofs.S9.LinearEquation.PointDrift
import Phi44Eps.Proofs.S9.LinearEquation.Forcing
import Phi44Eps.Proofs.S9.BackwardPath.Rates
import Phi44Eps.Proofs.S9.BackwardPath.Extension
import Phi44Eps.Proofs.S9.Derivatives.Probe
import Phi44Eps.Proofs.S10.Calculus.Tests

/-!
# The error term `S_R` on unit tests

Paper `paper/phi44eps.tex`, lines 3167 and 3276–3282: the kernels `Q^{(i)}` and `Q` differ by a relative error of the order `(N_i r)^{-2}`. So on unit tests the derivatives of `tr((Q^{(i)}-Q) ∂²W^{(i)}) + ⟨∂W^{(i)}, (Q^{(i)}-Q) ∂W^{(i)}⟩` are at most
`C (N_i r)^{-2} (1+[f]_{b_1})² e^{-c diam b}` (`exists_error_point`).
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LinearEq

open KernelNorm Transfer BackPath

variable {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {r K c : ℝ}

/-- `Q^{(i)} - Q` is a multiple of the difference of the heat kernels. -/
private theorem kernelError_eq (i : Fin 2) (hN : 0 < N i) (hr : 0 < r) : kernelError ε N i r = fun y => alphaExp ε * cutMass ε (N i * r) * heatError (N i * r) y := by
  funext y
  have h1 : spaceHeatKernel r (scaledSite (N i) y) = N i ^ 3 * siteHeat (N i * r) y := BackPath.spaceHeatKernel_scale hN hr (by rw [scaledSite, norm_smul, norm_inv, Real.norm_of_nonneg hN.le, inv_mul_eq_div])
  have h2 : N i ^ (-(3 + alphaExp ε)) * (cutMass ε r * N i ^ 3) = cutMass ε (N i * r) := by
    rw [cutMass, cutMass, Real.mul_rpow hN.le hr.le, neg_add, Real.rpow_add hN, Real.rpow_neg hN.le 3, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  rw [kernelError, flowKernel, cutDensity, h1, heatError, ← h2]
  ring

private theorem exists_factor_le : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ M : ℝ, 1 ≤ M → |alphaExp ε * cutMass ε M| * (M⁻¹ ^ 5 * M ^ (3 + alphaExp ε)) ≤ κ * M⁻¹ ^ 2 := by
  obtain ⟨κ, hκ, h⟩ := exists_mass_const
  refine ⟨κ, hκ, fun ε hε M hM => ?_⟩
  have hM0 : 0 < M := by linarith
  have h1 : cutMass ε M = M ^ (-alphaExp ε) * cutMass ε 1 := by rw [cutMass, cutMass, Real.one_rpow, mul_one_div]
  have h2 : M ^ (-alphaExp ε) * (M⁻¹ ^ 5 * M ^ (3 + alphaExp ε)) = M⁻¹ ^ 2 := by
    rw [Real.rpow_add hM0, Real.rpow_neg hM0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have := Real.rpow_pos_of_pos hM0 (alphaExp ε)
    field_simp
  have h3 : |alphaExp ε * cutMass ε M| = |alphaExp ε * cutMass ε 1| * M ^ (-alphaExp ε) := by
    rw [h1, mul_left_comm, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hM0 _), mul_comm]
  rw [h3]
  calc _ = |alphaExp ε * cutMass ε 1| * (M ^ (-alphaExp ε) * (M⁻¹ ^ 5 * M ^ (3 + alphaExp ε))) := by ring
    _ ≤ _ := by
      rw [h2]
      exact mul_le_mul_of_nonneg_right (h ε hε) (by positivity)

theorem HasCumulants.pointData (hC : HasCumulants ε N g lam r K c) (H : IsGoodLength ε N g lam r) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (i : Fin 2) (O : Space ≃ₗᵢ[ℝ] Space) {f : Space → ℝ} (hf : IsC2Source f) :
    PointData ε (N i * r) K (min c (1 / 4)) (lawJet ε N g lam i r) (unitSource ε (N i * r) (f ∘ O)) fun x => c2Amplitude f (O x) := by
  have hM := one_pos.trans_le (H.one_le i)
  have hs : IsSource (unitSource ε (N i * r) (f ∘ O)) := isSource_unitSource (H.one_le i) (source_rotate O hf)
  refine ⟨H.one_le i, hC.nonneg, lt_min hC.pos (by norm_num), min_le_right _ _, fun x => c2Amplitude_nonneg _ _, fun x y => ?_, hs, fun n hn => H.linear i hn _ hs, fun m hm n => ?_, fun n hn x q hq j => ?_⟩
  · have := one_add_amplitude_shift hf (O x) (O y)
    rwa [← map_sub, O.norm_map] at this
  · obtain ⟨C, Cl, cl, h⟩ := hC.bounds i
    obtain ⟨C', h1⟩ := h.jetBound hε (b := N i * r) (Set.singleton_subset_iff.2 ⟨H.one_le i, le_rfl⟩) hm n
    exact ⟨C', h1 _ rfl⟩
  · have ha := c2Amplitude_nonneg f (O (x j))
    match n, hn, x, q, hq, j, ha with
    | 0, _, _, _, _, j, _ => exact j.elim0
    | 1, _, x, q, hq, j, ha =>
      obtain rfl : j = 0 := Subsingleton.elim _ _
      have h1 := hC.mean i _ hs (x 0) q (hq 0)
      have h2 := amplitude_rotate_le (ε := ε) O hM hf (O (x 0))
      rw [O.symm_apply_apply] at h2
      have h3 : configDiam x ≤ 0 := configDiam_le le_rfl fun a b => by rw [Subsingleton.elim a b, sub_self, norm_zero]
      have h4 : (1 : ℝ) ≤ Real.exp (-(min c (1 / 4) * configDiam x)) := Real.one_le_exp (by
        rw [le_antisymm h3 (configDiam_nonneg x), mul_zero, neg_zero])
      exact h1.trans ((mul_le_mul_of_nonneg_left (h2.trans (by linarith)) hC.nonneg).trans (le_mul_of_one_le_right (mul_nonneg hC.nonneg (by linarith)) h4))
    | n + 2, hn, x, q, hq, j, ha =>
      refine (hC.decay i _ hs (n + 2) (by omega) hn x q hq).trans (mul_le_mul (le_mul_of_one_le_right hC.nonneg (by linarith)) (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (mul_nonneg hC.nonneg (by linarith)))
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (configDiam_nonneg x)

private theorem errorJet_eq (H : IsGoodLength ε N g lam r) (i : Fin 2) (l : ℕ) (h : Field) (q : Fin l → Field) :
    errorJet ε N g lam i r l h q = alphaExp ε * cutMass ε (N i * r) * (jetTrace (heatError (N i * r)) (lawJet ε N g lam i r) l h q + jetDrift (heatError (N i * r)) (lawJet ε N g lam i r) (lawJet ε N g lam i r) l h q) := by
  rw [errorJet, kernelError_eq i (H.pos_law i) H.pos, mul_add]
  congr 1
  · rw [jetTrace, jetTrace, ← tsum_mul_left]
    exact tsum_congr fun p => mul_assoc _ _ _
  · rw [jetDrift, jetDrift, mul_sum]
    refine sum_congr rfl fun I _ => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun p => by ring

/-- The derivatives of the error are linear. -/
theorem linear_errorJet (H : IsGoodLength ε N g lam r) (hC : HasCumulants ε N g lam r K c) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (i : Fin 2) {l : ℕ} (hl : 1 ≤ l) (h : Field) (hh : IsSource h) : IsLinearAt (errorJet ε N g lam i r) l h := by
  have hlin (n : ℕ) (hn : 1 ≤ n) := H.linear i hn h hh
  have hb (m : ℕ) (hm : 1 ≤ m) (n : ℕ) : ∃ C, JetBound (lawJet ε N g lam i r) m n 1 C := by
    obtain ⟨C, Cl, cl, h⟩ := hC.bounds i
    obtain ⟨C', h1⟩ := h.jetBound hε (b := N i * r) (Set.singleton_subset_iff.2 ⟨H.one_le i, le_rfl⟩) hm n
    exact ⟨C', h1 _ rfl⟩
  intro q hq j u v a b hu hv
  have h1 := linear_error (H.one_le i) hh hlin hb hl
  simp only [errorJet_eq H, h1.1 q hq j u v a b hu hv, h1.2 q hq j u v a b hu hv]
  ring

/-- **The error on unit tests.** -/
theorem exists_error_point {c : ℝ} (hc : 0 < c) (K : ℝ) (hK : 0 ≤ K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} {N : Fin 2 → ℝ} {g : Fin 2 → ℝ≥0∞} {lam : Fin 2 → ℝ} {r : ℝ}, ε ∈ Set.Icc (0 : ℝ) (1 / 5) → IsGoodLength ε N g lam r → HasCumulants ε N g lam r K c →
    ∀ (i : Fin 2) (O : Space ≃ₗᵢ[ℝ] Space) {f : Space → ℝ}, IsC2Source f → ∀ {l : ℕ} (hl : 1 ≤ l), l ≤ 8 → ∀ (b : Fin l → Space) (t : Fin l → Space → ℝ), (∀ j, IsUnitTest (b j) (t j)) →
      |errorJet ε N g lam i r l (unitSource ε (N i * r) (f ∘ O)) fun j => unitSource ε (N i * r) (t j ∘ O)| ≤ C * (N i * r)⁻¹ ^ 2 * (1 + c2Amplitude f (b ⟨0, hl⟩)) ^ 2 * Real.exp (-(min c (1 / 4) / 2 * configDiam b)) := by
  have hc' : 0 < min c (1 / 4) := lt_min hc (by norm_num)
  obtain ⟨C₁, hC₁, h1⟩ := exists_trace_error hc'
  obtain ⟨C₂, hC₂, h2⟩ := exists_drift_error hc'
  obtain ⟨κ, hκ, hκe⟩ := exists_factor_le
  refine ⟨κ * (C₁ * K + C₂ * K ^ 2), by positivity, fun {ε N g lam r} hε H hC i O {f} hf {l} hl hl8 b t ht => ?_⟩
  have hM := one_pos.trans_le (H.one_le i)
  have P := hC.pointData H hε i O hf
  have hp (j : Fin l) := unitProbe_rotate (ε := ε) O hM (ht j)
  have hfin (j : Fin l) := Derivatives.probe_finite (hp j)
  have k1 := h1 P hl hl8 (fun j => O.symm (b j)) _ hp hfin
  have k2 := h2 P hl hl8 (fun j => O.symm (b j)) _ hp hfin
  rw [configDiam_rotate, O.apply_symm_apply] at k1 k2
  rw [errorJet_eq H, abs_mul]
  have ha := c2Amplitude_nonneg f (b ⟨0, hl⟩)
  set A := 1 + c2Amplitude f (b ⟨0, hl⟩) with hA
  set E := Real.exp (-(min c (1 / 4) / 2 * configDiam b))
  have hE : 0 < E := Real.exp_pos _
  have hA1 : 1 ≤ A := by linarith
  have hA2 : A ≤ A ^ 2 := by nlinarith
  set M := N i * r
  have hMp : 0 < M⁻¹ ^ 5 * M ^ (3 + alphaExp ε) := mul_pos (pow_pos (inv_pos.2 hM) 5) (Real.rpow_pos_of_pos hM _)
  have k3 := hκe ε hε M (H.one_le i)
  calc _ ≤ |alphaExp ε * cutMass ε M| * (C₁ * K * M⁻¹ ^ 5 * M ^ (3 + alphaExp ε) * A * E + C₂ * K ^ 2 * M⁻¹ ^ 5 * M ^ (3 + alphaExp ε) * A ^ 2 * E) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add k1 k2)) (abs_nonneg _)
    _ = |alphaExp ε * cutMass ε M| * (M⁻¹ ^ 5 * M ^ (3 + alphaExp ε)) * ((C₁ * K * A + C₂ * K ^ 2 * A ^ 2) * E) := by ring
    _ ≤ κ * M⁻¹ ^ 2 * ((C₁ * K * A ^ 2 + C₂ * K ^ 2 * A ^ 2) * E) := by
        refine mul_le_mul k3 (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hA2 (by positivity)) le_rfl) hE.le) (by positivity) (by positivity)
    _ = _ := by ring

end Phi44Eps.Proofs.LinearEq
