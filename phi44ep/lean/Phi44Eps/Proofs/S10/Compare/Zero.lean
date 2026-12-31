module

public import Phi44Eps.Proofs.S10.Compare.Near
public import Phi44Eps.Proofs.S10.Compare.Plain
import Phi44Eps.Proofs.S10.Calculus.Localize
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S10.Calculus.Tests
import Phi44Eps.Proofs.S10.Compare.Errors
import Phi44Eps.Proofs.S10.Compare.Moves
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S10.LateLaw.JetForms
import Phi44Eps.Proofs.S10.ZeroSourceForm.Norm
import Phi44Eps.Proofs.S7.Bounds.PairMoments
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S9.LogZ.Jet
import Phi44Eps.Proofs.S9.TaylorSeries.Pairing
import Phi44Eps.Proofs.S9.Transfer.Values

/-!
# One law at zero source

Paper `paper/phi44eps.tex`, lines 3420 and 3700–3704. `jetZero j l` is the derivative of order `l` of `W_R` at zero source. It vanishes for odd `l`, and for `l = 2n` it is near the form of `lead j n = (-1)^{n-1} χ̄^{2n} μ_n` (e.fix.zero).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Compare

open KernelNorm LatticeOps LateFixed NormFlow

variable {C : ℝ≥0∞} {l : ℕ}

/-- The derivative of order `l` at zero source. -/
@[expose] noncomputable def jetZero (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (l : ℕ) : (Fin l → Space → ℝ) → ℝ := jetForm ε R (logZJet ε g lam R) l 0

/-- `(-1)^{n-1} χ̄^{2n} μ_n`. -/
@[expose] noncomputable def lead (ε : ℝ) (g : ℝ≥0∞) (lam R : ℝ) (n : ℕ) : SignedMeasure (Fin (2 * n) → Space) :=
  ((-1) ^ (n - 1) * scaledChi ε g lam R ^ (2 * n)) • latticeMeasure R (shapeWeight ε g lam R)

namespace LateIndex

theorem isSourceJet (j : LateIndex C) : IsSourceJet (logZJet j.ε j.g j.lam j.R) :=
  (logZIsLocalJet j.ε ⟨j.param.1, j.param.2.1.trans (by norm_num)⟩ j.g j.lam j.R j.param.2.2 j.pos j.finite).2.1

theorem jetZero_shifts (j : LateIndex C) (hl : 1 ≤ l) : Shifts (jetZero j.ε j.g j.lam j.R l) := shifts_jet j.isSourceJet hl j.one_le

theorem jetZero_multilinear (j : LateIndex C) (hl : 1 ≤ l) : IsMultilinearForm (plain (jetZero j.ε j.g j.lam j.R l)) := multilinear_jet j.isSourceJet hl j.one_le

theorem jetZero_homogeneous (j : LateIndex C) (hl : 1 ≤ l) : IsHomogeneousForm (plain (jetZero j.ε j.g j.lam j.R l)) := fun _ _ q hq c =>
  jetForm_homogeneous j.isSourceJet hl j.one_le 0 isC2Source_zero q hq c

/-- The derivatives of odd order vanish at zero source. -/
theorem jetZero_odd (j : LateIndex C) (hl : Odd l) {q : Fin l → Space → ℝ} (hq : ∀ i, HasCompactSupport (q i)) : jetZero j.ε j.g j.lam j.R l q = 0 := by
  classical
  have hf (i : Fin l) := Transfer.finite_unitSource (ε := j.ε) j.pos (hq i)
  have h0 : unitSource j.ε j.R 0 = 0 := by
    funext x
    simp [unitSource]
  have h1 := (logZIsLocalJet j.ε ⟨j.param.1, j.param.2.1.trans (by norm_num)⟩ j.g j.lam j.R j.param.2.2 j.pos j.finite).1 0 ⟨0, fun x => by simp⟩
  change logZDeriv (cutLaw j.ε j.g j.lam j.R (unitSource j.ε j.R 0)) (fun i => unitSource j.ε j.R (q i)) = 0
  rw [h0]
  refine TaylorSeries.logZDeriv_eq_zero_of_odd (s := univ.biUnion fun i => (hf i).toFinset) j.param.2.2.1 h1 (fun i x hx => ?_) (by rwa [Fintype.card_fin])
  by_contra h
  exact hx (mem_biUnion.2 ⟨i, mem_univ i, by simpa using h⟩)

/-! ### Even orders -/

theorem scale_pos (j : LateIndex C) : 0 < scaledChi j.ε j.g j.lam j.R := mul_pos (Real.rpow_pos_of_pos j.pos _) j.converge.chi_pos

/-- `μ_n` as a signed measure. -/
private theorem shape_signed (j : LateIndex C) {n : ℕ} (hn : 1 ≤ n) :
    IsFiniteMeasure (runningShape j.ε j.g j.lam j.R n) ∧ latticeMeasure j.R (shapeWeight j.ε j.g j.lam j.R : (Fin (2 * n) → Site) → ℝ) = signedDiff (runningShape j.ε j.g j.lam j.R n) 0 := by
  have hw := (j.shape_weight hn rfl).2
  have h0 (x : Fin (2 * n) → Site) : 0 ≤ shapeWeight j.ε j.g j.lam j.R x := Present.shapeWeight_nonneg j.param j.pos hn (by simp) x
  constructor
  · constructor
    have h1 : runningShape j.ε j.g j.lam j.R n Set.univ = ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal (shapeWeight j.ε j.g j.lam j.R x.1) := by
      rw [← lintegral_one, lintegral_runningShape]
      simp only [mul_one]
    rw [h1]
    exact (hw.of_abs.tsum_ofReal_ne_top).lt_top
  · have e1 : (Measure.sum fun x : PinnedFamily Site (2 * n) => ENNReal.ofReal (shapeWeight j.ε j.g j.lam j.R x.1) • Measure.dirac fun i => scaledSite j.R (x.1 i)) = runningShape j.ε j.g j.lam j.R n := by
      simp only [runningShape, shapeWeight_fin]
    have e2 : (Measure.sum fun x : PinnedFamily Site (2 * n) => ENNReal.ofReal (-shapeWeight j.ε j.g j.lam j.R x.1) • Measure.dirac fun i => scaledSite j.R (x.1 i)) = 0 := by
      have h2 (x : PinnedFamily Site (2 * n)) : ENNReal.ofReal (-shapeWeight j.ε j.g j.lam j.R x.1) = 0 := ENNReal.ofReal_of_nonpos (neg_nonpos.2 (h0 _))
      simp only [h2, zero_smul, Measure.sum_zero]
    rw [latticeMeasure, e1, e2]

private theorem shape_one_eq (j : LateIndex C) {n : ℕ} (hn : 1 ≤ n) : configNormOne (runningShape j.ε j.g j.lam j.R n) = cOne (latticeMeasure j.R (shapeWeight j.ε j.g j.lam j.R : (Fin (2 * n) → Site) → ℝ)) := by
  obtain ⟨h1, h2⟩ := j.shape_signed hn
  have h3 : signedDiff (runningShape j.ε j.g j.lam j.R n) 0 = (runningShape j.ε j.g j.lam j.R n).toSignedMeasure := by
    rw [signedDiff, dite_eq_left ⟨h1, inferInstance⟩]
    simp
  rw [h2, cOne, h3, Measure.variation_toSignedMeasure]

/-- `χ̄² μ_1 = χ̄ P`. -/
theorem lead_one (j : LateIndex C) : lead j.ε j.g j.lam j.R 1 = j.data.x • j.data.P.map displacementConfig := by
  have hx := j.scale_pos.ne'
  have h1 : latticeMeasure j.R (shapeWeight j.ε j.g j.lam j.R : (Fin 2 → Site) → ℝ) = (scaledChi j.ε j.g j.lam j.R)⁻¹ • j.data.P.map displacementConfig := by
    refine (((reads_displacement j.profile_summable).smul (scaledChi j.ε j.g j.lam j.R)⁻¹).congr fun x => ?_).2
    have h2 : signedCumulant (cutLaw j.ε j.g j.lam j.R 0) x.1 = twoPoint (cutLaw j.ε j.g j.lam j.R 0) (x.1 1 - x.1 0) := by
      have h3 : x.1 0 = 0 := x.2 0 rfl
      rw [FlowRunning.cumulant_pair j.param j.pos, h3, sub_zero]
      rfl
    have h4 := j.converge.chi_pos.ne'
    have h5 := (Real.rpow_pos_of_pos j.pos (alphaExp j.ε)).ne'
    have h6 := shapeWeight_fin (ε := j.ε) (g := j.g) (lam := j.lam) (R := j.R) 1 x.1
    have h7 : (((1 : ℕ) : ℝ) * alphaExp j.ε - 3 * (((1 : ℕ) : ℝ) - 1)) = alphaExp j.ε := by push_cast; ring
    rw [h7, h2] at h6
    refine h6.trans ?_
    rw [profileWeight, scaledChi, Real.rpow_neg j.pos.le]
    field_simp
    ring
  change ((-1) ^ (1 - 1) * scaledChi j.ε j.g j.lam j.R ^ (2 * 1)) • latticeMeasure j.R (shapeWeight j.ε j.g j.lam j.R : (Fin 2 → Site) → ℝ) = scaledChi j.ε j.g j.lam j.R • _
  rw [h1, smul_smul]
  congr 1
  field_simp
  ring

/-- **The derivatives at zero source** (e.fix.zero). -/
theorem exists_zero_near (hC : C ≠ ⊤) {n : ℕ} (h1 : 1 ≤ n) (h4 : n ≤ 4) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ j : LateIndex C, formNorm (plain fun q => jetZero j.ε j.g j.lam j.R (2 * n) q - configForm (lead j.ε j.g j.lam j.R n) q) ≤ A * j.err := by
  obtain ⟨D, hD⟩ := zeroSourceForm n h1
  obtain ⟨X, hX, hx⟩ := scaled_bdd (C := C) hC
  have hone : ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ j : LateIndex C, cOne (lead j.ε j.g j.lam j.R n) ≤ B := by
    rcases h1.eq_or_lt with rfl | h2
    · refine ⟨X * C, by finiteness, fun j => ?_⟩
      rw [j.lead_one]
      exact (cOne_smul_le _ _).trans (mul_le_mul' (hx j) ((cOne_displacement_le _).trans j.profile_one))
    · refine ⟨X ^ (2 * n) * (C * C ^ (n - 1)), by finiteness, fun j => (cOne_smul_le _ _).trans (mul_le_mul' ?_ ((j.shape_one hC h2 h4).trans (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le j.e_le))))⟩
      rw [enorm_mul, enorm_pow, enorm_pow, enorm_neg, enorm_one, one_pow, one_mul]
      exact pow_le_pow_left₀ zero_le (hx j) _
  obtain ⟨B, hB, hb⟩ := hone
  refine ⟨ENNReal.ofReal D * B, by finiteness, fun j => ?_⟩
  obtain ⟨hf, hs⟩ := j.shape_signed h1
  have hx0 := j.scale_pos
  have h2 := (hD j.ε j.g j.lam j.R j.param.1 j.param.2.1 j.param.2.2 j.one_le j.finite).2
  have h3 : formNorm (plain fun q => jetZero j.ε j.g j.lam j.R (2 * n) q - configForm (lead j.ε j.g j.lam j.R n) q) =
      formNorm (fun _ q => runningWDeriv j.ε j.g j.lam j.R 0 q -
        (-1) ^ (n - 1) * scaledChi j.ε j.g j.lam j.R ^ (2 * n) * ∫ z, (∫ a : Space, ∏ i, q i (a + z i)) ∂runningShape j.ε j.g j.lam j.R n : SourceForm (2 * n)) := by
    refine formNorm_congr fun _ a q hq => ?_
    have ht := isTuple_unitTest hq ⟨0, by omega⟩
    have h5 : configForm (lead j.ε j.g j.lam j.R n) q = (-1) ^ (n - 1) * scaledChi j.ε j.g j.lam j.R ^ (2 * n) * ∫ z, tupleInt q z ∂runningShape j.ε j.g j.lam j.R n := by
      rw [configForm_eq, lead, integral_smul_signed, hs, integral_signedDiff _ 0 (ht.integrable_tupleInt _) (integrable_zero_measure), integral_zero_measure, sub_zero]
    simp only [plain, h5]
    rfl
  have h6 : ENNReal.ofReal (scaledChi j.ε j.g j.lam j.R ^ (2 * n)) * configNormOne (runningShape j.ε j.g j.lam j.R n) ≤ cOne (lead j.ε j.g j.lam j.R n) := by
    have h7 : latticeMeasure j.R (shapeWeight j.ε j.g j.lam j.R : (Fin (2 * n) → Site) → ℝ) = ((-1) ^ (n - 1) * scaledChi j.ε j.g j.lam j.R ^ (2 * n))⁻¹ • lead j.ε j.g j.lam j.R n := by
      rw [lead, smul_smul, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hx0.ne')), one_smul]
    rw [j.shape_one_eq h1]
    refine (mul_le_mul' le_rfl ((congrArg cOne h7).le.trans (cOne_smul_le _ _))).trans_eq ?_
    rw [← mul_assoc, mul_inv, enorm_mul, enorm_inv (pow_ne_zero _ (by norm_num)), enorm_pow, enorm_neg, enorm_one, one_pow, inv_one, one_mul, ← Real.enorm_of_nonneg (pow_nonneg hx0.le (2 * n)), ← enorm_mul,
      mul_inv_cancel₀ (pow_ne_zero _ hx0.ne'), enorm_one, one_mul]
  rw [h3]
  refine h2.trans ?_
  calc _ ≤ ENNReal.ofReal D * j.err * ENNReal.ofReal (scaledChi j.ε j.g j.lam j.R ^ (2 * n)) * configNormOne (runningShape j.ε j.g j.lam j.R n) := by
        refine mul_le_mul' ?_ le_rfl
        rw [ENNReal.ofReal_mul' (pow_nonneg hx0.le _), ENNReal.ofReal_mul' (Real.rpow_nonneg j.pos.le _)]
        exact le_rfl
    _ ≤ ENNReal.ofReal D * j.err * B := by rw [mul_assoc]; exact mul_le_mul' le_rfl (h6.trans (hb j))
    _ = _ := by ring

end LateIndex

end Phi44Eps.Proofs.Compare
