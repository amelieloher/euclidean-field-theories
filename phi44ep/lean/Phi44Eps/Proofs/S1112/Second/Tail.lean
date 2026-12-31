module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Phi44Eps.Proofs.Closed.ProofsCutoffCovarianceFlow
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataFlow
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataMass
import Phi44Eps.Proofs.Closed.ProofsCutoffFixedPointDataSymmetry
import Phi44Eps.Proofs.Closed.ProofsShiftedCovarianceMass
import Phi44Eps.Proofs.S1112.Second.Derivative
import Phi44Eps.Proofs.S1112.Second.Fourier

/-!
# Proposition 12.4, the tail

Paper `paper/phi44eps.tex`, line 4448 (e.ampl.tail) and Step 4 of the proof (lines 4508–4516). The derivative of `∫ψ d𝒟_r` is at most `K ε² r^{α-3}`, and `2 - α ≥ 1/4`. So `∫ψ d𝒟_r ± 4K ε² r^{α-2}` are
monotone in `r`, and e.ampl.limit gives the bound. No integral over `(r, ∞)` is needed.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace Phi44Eps.Proofs.SecondOrder

/-- A function on `[1, ∞)` with `|f'(r)| ≤ K r^{-b-1}` and the limit `l` satisfies `|l - f(r)| ≤ (K/b) r^{-b}`. -/
private theorem abs_limit_sub_le {f f' : ℝ → ℝ} {K b l : ℝ} (hb : 0 < b) (hf : ∀ r, 1 ≤ r → HasDerivAt f (f' r) r) (hf' : ∀ r, 1 ≤ r → |f' r| ≤ K * r ^ (-b - 1))
    (hl : Tendsto f atTop (𝓝 l)) {r : ℝ} (hr : 1 ≤ r) : |l - f r| ≤ K / b * r ^ (-b) := by
  have hg (s : ℝ) (hs : 1 ≤ s) : HasDerivAt (fun s : ℝ => K / b * s ^ (-b)) (-(K * s ^ (-b - 1))) s := by
    refine ((Real.hasDerivAt_rpow_const (p := -b) (Or.inl (by linarith))).const_mul (K / b)).congr_deriv ?_
    field_simp
  have hg0 : Tendsto (fun s : ℝ => K / b * s ^ (-b)) atTop (𝓝 0) := by simpa using (tendsto_rpow_neg_atTop hb).const_mul (K / b)
  have hint (s : ℝ) (hs : s ∈ interior (Ici (1 : ℝ))) : 1 ≤ s := interior_subset hs
  have hmono : MonotoneOn (fun s => f s - K / b * s ^ (-b)) (Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1) (fun s hs => ((hf s hs).sub (hg s hs)).continuousAt.continuousWithinAt)
      (fun s hs => ((hf s (hint s hs)).sub (hg s (hint s hs))).hasDerivWithinAt) fun s hs => ?_
    linarith [(abs_le.1 (hf' s (hint s hs))).1]
  have hanti : AntitoneOn (fun s => f s + K / b * s ^ (-b)) (Ici 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1) (fun s hs => ((hf s hs).add (hg s hs)).continuousAt.continuousWithinAt)
      (fun s hs => ((hf s (hint s hs)).add (hg s (hint s hs))).hasDerivWithinAt) fun s hs => ?_
    linarith [(abs_le.1 (hf' s (hint s hs))).2]
  have h1 : f r - K / b * r ^ (-b) ≤ l := by
    refine ge_of_tendsto (by simpa using hl.sub hg0) ?_
    filter_upwards [eventually_ge_atTop r] with s hs using hmono hr (hr.trans hs) hs
  have h2 : l ≤ f r + K / b * r ^ (-b) := by
    refine le_of_tendsto (by simpa using hl.add hg0) ?_
    filter_upwards [eventually_ge_atTop r] with s hs using hanti hr (hr.trans hs) hs
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Proposition 12.4**, second part (`p.ampl.bounds`, e.ampl.tail, line 4448), from the bound of the forcing and the formula of the solution. -/
theorem secondOrderBoundsTail_of (h1 : Phi44Eps.CovarianceForcingBound.Stmt) (h2 : Phi44Eps.CovarianceDefectFormula.Stmt) : Phi44Eps.SecondOrderBounds.partTail.Stmt := by
  obtain ⟨C₀, ε₀, hε₀, H0⟩ := secondOrderBoundsFourier_of h1 h2
  obtain ⟨C₁, ε₁, hε₁, H1⟩ := h1
  obtain ⟨ε₂, hε₂, H2⟩ := Phi44Eps.Proofs.cutoffCovarianceFlow
  obtain ⟨ε₃, hε₃, H3⟩ := exists_flowData Phi44Eps.Proofs.shiftedCovarianceMass Phi44Eps.Proofs.cutoffFixedPointDataMass Phi44Eps.Proofs.cutoffFixedPointDataSymmetry
    Phi44Eps.Proofs.cutoffFixedPointDataFlow
  refine ⟨fun a => 4 * (a * volume.real (Metric.closedBall (0 : Space) a) * (6 * smoothConst * |C₀|) + a ^ 3 * |C₁|), min (min ε₀ ε₁) (min (min ε₂ ε₃) (1 / 2)), by positivity,
    fun ε h0 hlt r hr a ψ hψ hψ0 hψa => ?_⟩
  obtain ⟨⟨e0, e1⟩, ⟨e2, e3⟩, e4⟩ : (ε < ε₀ ∧ ε < ε₁) ∧ (ε < ε₂ ∧ ε < ε₃) ∧ ε < 1 / 2 := by simpa only [lt_min_iff] using hlt
  have ha : 0 ≤ a := (abs_nonneg _).trans (hψa 0)
  have hsc := smoothConst_nonneg
  have H := H3 ε h0 e3
  obtain ⟨Hf, Hl⟩ := H2 ε h0 e2
  have hα : alphaExp ε = (3 + ε) / 2 := rfl
  set V : ℝ := a * volume.real (Metric.closedBall (0 : Space) a) with hV
  have hV0 : 0 ≤ V := by positivity
  set K : ℝ := (V * (6 * smoothConst * |C₀|) + a ^ 3 * |C₁|) * ε ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hder (s : ℝ) (hs : 1 ≤ s) := (Hf s (by linarith)).2.2.2 ψ hψ
  have key := abs_limit_sub_le (b := 2 - alphaExp ε) (K := K) (by linarith) hder (fun s hs => ?_) (Hl ψ hψ).2 hr
  · refine key.trans ?_
    have hx : 0 ≤ r ^ (-(2 - alphaExp ε)) := Real.rpow_nonneg (by linarith) _
    have h4 : K / (2 - alphaExp ε) ≤ 4 * K := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    refine (mul_le_mul_of_nonneg_right h4 hx).trans_eq ?_
    rw [neg_sub, hK]
    ring
  · have hs0 : 0 < s := by linarith
    have t1 := abs_flow_term_le H hs0 (N := |C₀| * ε ^ 2) (by positivity) (fun q => (H0 ε h0 e0 s hs0 q).trans (by gcongr; exact le_abs_self _)) hψ
    have hI := integral_abs_le hψ0 hψa
    have hp : s ^ (alphaExp ε - 3) ≤ s ^ (alphaExp ε - 2) := Real.rpow_le_rpow_of_exponent_le hs (by linarith)
    have hp0 : 0 ≤ s ^ (alphaExp ε - 2) := Real.rpow_nonneg hs0.le _
    have t1' := t1.trans (mul_le_mul hI (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity) hV0)
    have t2 := abs_vintegral_le_inv_sq (μ := covForcing ε s) (M := |C₁| * ε ^ 2 * s ^ (alphaExp ε - 2)) (by positivity)
      (((H1 ε h0 e1).2 s hs0).2.1.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self _))) hψ0 hψa
    have h3 : s ^ (-(2 - alphaExp ε) - 1) = s⁻¹ * s ^ (alphaExp ε - 2) := by
      rw [neg_sub, Real.rpow_sub_one hs0.ne', div_eq_inv_mul]
    rw [h3, abs_mul, abs_of_pos (inv_pos.2 hs0), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (inv_pos.2 hs0).le
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine (add_le_add t1' ((mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans t2)).trans_eq ?_
    rw [hK, hV]
    ring

end Phi44Eps.Proofs.SecondOrder
