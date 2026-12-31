module

public import Phi44Eps.Defs.S7.WeakRegion
public import Phi44Eps.Proofs.S1314.ResponseCoefficient.Pairs
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Symbol
import Phi44Eps.Proofs.S7.Coupling.Convolution
import Phi44Eps.Proofs.S7.Coupling.Marginals
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.Response.Derivatives
import Phi44Eps.Proofs.S8.Response.Primes
import Phi44Eps.Proofs.S8.Response.Weak

/-!
# The quartic cumulant with a wave

Paper `paper/phi44eps.tex`, lines 5092–5096: in the weak region the sum of `V₂` with the wave `cos(p·(x₃ - x₄))` is `u (Ĝ/χ)² + O(R|p| g u)`. The remainder `E₄ = μ₂ - 6g Π` is tested with
`cos(R p·(z₃ - z₄))/(R|p|)`, which has the Lipschitz constant one, and the wave of the tree `Π` is `(Ĝ/χ)²`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.ResponseWave

open InsertionResponse

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem abs_cos_sub_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := Real.lipschitzWith_cos.dist_le_mul x y
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h

/-- The normalised wave is a Lipschitz test. -/
private theorem isLipschitzTest_wave {p : Space} (hR : 0 < R) (hp : p ≠ 0) (c : ℝ) (hc : |c| = 1) :
    IsLipschitzTest fun z : Fin 4 → Space => c * (Real.cos (R * inner ℝ p (z 2 - z 3)) / (R * ‖p‖)) := by
  have hD : 0 < R * ‖p‖ := mul_pos hR (norm_pos_iff.2 hp)
  refine ⟨fun z v => by simp only [add_sub_add_right_eq_sub], fun z z' => ?_⟩
  rw [← mul_sub, abs_mul, hc, one_mul, ← sub_div, abs_div, abs_of_pos hD, div_le_iff₀ hD]
  refine (abs_cos_sub_le _ _).trans ?_
  rw [← mul_sub, ← inner_sub_right, abs_mul, abs_of_pos hR]
  have h1 : ‖z 2 - z 3 - (z' 2 - z' 3)‖ ≤ ∑ i, ‖z i - z' i‖ := by
    rw [show z 2 - z 3 - (z' 2 - z' 3) = (z 2 - z' 2) - (z 3 - z' 3) by abel, Fin.sum_univ_four]
    linarith [norm_sub_le (z 2 - z' 2) (z 3 - z' 3), norm_nonneg (z 0 - z' 0), norm_nonneg (z 1 - z' 1)]
  calc R * |inner ℝ p (z 2 - z 3 - (z' 2 - z' 3))| ≤ R * (‖p‖ * ∑ i, ‖z i - z' i‖) :=
        mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) hR.le
    _ = _ := by ring

private theorem angle_eq (hR : 0 < R) (p : Space) (x y : Site) : R * inner ℝ p (scaledSite R x - scaledSite R y) = momentumDot p (x - y) := by
  have h : scaledSite R x - scaledSite R y = R⁻¹ • siteToSpace (x - y) := by
    ext i
    simp [scaledSite, siteToSpace, mul_sub]
  rw [h, inner_smul_right, mul_inv_cancel_left₀ hR.ne', momentumDot_eq_inner]

/-- `|∑ cos(p·(x₃-x₄)) V₂ - u (Ĝ/χ)²| ≤ C_w R|p| g u/6`. -/
theorem tree_bound {Cw : ℝ} (hCw : 0 ≤ Cw) (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (hw : WeakBounds Cw ε g lam R) (p : Space) :
    |rSum (cutLaw ε g lam R 0) 2 (wave (2 : Fin 4) (3 : Fin 4) p) -
        rSum (cutLaw ε g lam R 0) 2 (wOne 2) * (rSum (cutLaw ε g lam R 0) 1 (wave (0 : Fin 2) (1 : Fin 2) p) / cutChi ε g lam R) ^ 2| ≤
      Cw / 6 * (R * ‖p‖) * (runningCoupling ε g lam R * rSum (cutLaw ε g lam R 0) 2 (wOne 2)) := by
  have h := shapeSeries ε g lam R hp hR hχ
  obtain ⟨hμ, hc⟩ := converge_cut hp hR hχ
  have hX := h.chi_pos
  have hg := h.coupling_pos
  have hge := coupling_eq' (ε := ε) (g := g) (lam := lam) hR
  have ht : 0 < R ^ alphaExp ε := Real.rpow_pos_of_pos hR _
  set c := (R ^ alphaExp ε) ^ 2 / R ^ 3 / cutChi ε g lam R ^ 4 with hcdef
  have hc0 : 0 < c := by positivity
  set V := rSum (cutLaw ε g lam R 0) 2 (wOne 2) with hV
  set G := rSum (cutLaw ε g lam R 0) 1 (wave (0 : Fin 2) (1 : Fin 2) p) with hG
  have h6 : 6 * runningCoupling ε g lam R = c * V := by
    rw [hge, hcdef]
    field_simp
  rcases eq_or_ne p 0 with rfl | hp0
  · have e {m : ℕ} (j k : Fin m) : wave j k 0 = fun _ => 1 := funext fun x => by simp [wave, momentumDot]
    have h1 : G = cutChi ε g lam R := by rw [hG, e, cutChi_eq hp hR]; rfl
    have h2 : rSum (cutLaw ε g lam R 0) 2 (wave (2 : Fin 4) (3 : Fin 4) 0) = V := by rw [hV, e]; rfl
    rw [h1, h2, div_self hX.ne']
    simp
  -- the wave of `μ₂`
  have hsum : Summable fun x : PinnedFamily Site (2 * 2) => wave (2 : Fin 4) (3 : Fin 4) p x.1 * signedCumulant (cutLaw ε g lam R 0) x.1 := hc.two.abs.of_norm_bounded fun x => by
    rw [wOne, one_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_wave_le _ _ _ _)
  have h1 := hsum.hasSum.mul_left c
  -- the wave of the tree
  obtain ⟨g1, g2, g3⟩ := hasSum_twoPoint hc hμ
  have q1 : HasSum (fun z => profileWeight ε g lam R z * Real.cos (momentumDot p z)) (G / cutChi ε g lam R) := by
    refine ((g3 p).div_const (cutChi ε g lam R)).congr_fun fun z => ?_
    rw [profileWeight]
    ring
  have h2 := Coupling.quartic_contact (k := fun x => Real.cos (momentumDot p x)) (A := 1) h (Coupling.profileWeight_neg hp hR) fun x => Real.abs_cos_le_one _
  rw [(hasSum_two_sites h.profile.2.summable (Coupling.profileWeight_neg hp hR) q1).tsum_eq] at h2
  have h3 := h1.sub (h2.mul_left (6 * runningCoupling ε g lam R))
  -- the test of the remainder
  have hD : 0 < R * ‖p‖ := mul_pos hR (norm_pos_iff.2 hp0)
  have h4 (s : ℝ) : shapeIntegral R (quarticRemainder ε g lam R : (Fin 4 → Site) → ℝ) (fun z => s * (Real.cos (R * inner ℝ p (z 2 - z 3)) / (R * ‖p‖))) =
      s * ((c * rSum (cutLaw ε g lam R 0) 2 (wave (2 : Fin 4) (3 : Fin 4) p) - 6 * runningCoupling ε g lam R * (G / cutChi ε g lam R) ^ 2) / (R * ‖p‖)) := by
    rw [shapeIntegral]
    refine (((h3.div_const (R * ‖p‖)).mul_left s).congr_fun fun x => ?_).tsum_eq
    have e1 : shapeWeight ε g lam R x.1 = c * signedCumulant (cutLaw ε g lam R 0) x.1 := by
      have e2 := shapeWeight_fin (ε := ε) (g := g) (lam := lam) (R := R) 2 x.1
      rw [rpow_two, rpow_eps hR] at e2
      exact e2
    rw [angle_eq hR, quarticRemainder, e1]
    change _ = s * ((c * (Real.cos (momentumDot p (x.1 2 - x.1 3)) * signedCumulant (cutLaw ε g lam R 0) x.1) -
      6 * runningCoupling ε g lam R * (Real.cos (momentumDot p (x.1 2 - x.1 3)) * quarticTree ε g lam R x.1)) / (R * ‖p‖))
    ring
  have h5 (s : ℝ) (hs : |s| = 1) : s * ((c * rSum (cutLaw ε g lam R 0) 2 (wave (2 : Fin 4) (3 : Fin 4) p) - 6 * runningCoupling ε g lam R * (G / cutChi ε g lam R) ^ 2) / (R * ‖p‖)) ≤
      Cw * runningCoupling ε g lam R ^ 2 := by
    rw [← h4]
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCw (sq_nonneg _))).1 (le_trans ?_ hw.quarticShape)
    exact le_iSup_of_le _ (le_iSup_of_le (isLipschitzTest_wave hR hp0 s hs) le_rfl)
  have h7 : |(c * rSum (cutLaw ε g lam R 0) 2 (wave (2 : Fin 4) (3 : Fin 4) p) - 6 * runningCoupling ε g lam R * (G / cutChi ε g lam R) ^ 2) / (R * ‖p‖)| ≤
      Cw * runningCoupling ε g lam R ^ 2 := by
    refine abs_le'.2 ⟨?_, ?_⟩
    · simpa only [one_mul] using h5 1 abs_one
    · simpa only [neg_one_mul] using h5 (-1) (by rw [abs_neg, abs_one])
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, h6, mul_assoc, ← mul_sub, abs_mul, abs_of_pos hc0] at h7
  refine le_of_mul_le_mul_left (h7.trans_eq ?_) hc0
  calc _ = Cw * (R * ‖p‖) * runningCoupling ε g lam R * (6 * runningCoupling ε g lam R) / 6 := by ring
    _ = _ := by rw [h6]; ring

end Phi44Eps.Proofs.ResponseWave
