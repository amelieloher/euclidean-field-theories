module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Proofs.S1112.CovarianceFlow.Data
public import Phi44Eps.Proofs.S1112.Second.Smooth
import Phi44Eps.Proofs.S10.Calculus.Signed
import Phi44Eps.Proofs.S1112.CovarianceFlow.Weak

/-!
# The derivative of `∫ψ d𝒟_r` for long lengths

Paper `paper/phi44eps.tex`, Step 4 of the proof of Proposition 12.4 (lines 4508–4516): the two terms of the right side of e.ampl.D, integrated against `ψ ∈ C_c(ℝ³)`, are at most `C_ψ ε² r^{α-2}` for `r ≥ 1`.
The first one has a density by `|𝒟̂_r(q)| ≤ C ε² r^{α+2} |q|²`; in the second one `|ψ(x)| ≤ a³ |x|⁻²`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.SecondOrder

open CovFlow

/-- The unnumbered facts of Section 12 give the data of the equation, with the bound `2/d_r` of `‖𝒫_r°‖`. -/
theorem exists_flowData (h1 : Phi44Eps.ShiftedCovariance.partMass.Stmt) (h4 : Phi44Eps.CutoffFixedPointData.partMass.Stmt) (h7 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt)
    (h8 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → FlowData ε 2 := by
  obtain ⟨C, ε₁, hε₁, H1⟩ := h1
  obtain ⟨C', ε₂, hε₂, H4⟩ := h4
  obtain ⟨ε₃, hε₃, H7⟩ := h7
  obtain ⟨ε₄, hε₄, H8⟩ := h8
  refine ⟨min (min ε₁ ε₂) (min (min ε₃ ε₄) (min 1 (1 / (|C| + 1)))), by positivity, fun ε h0 hlt => ?_⟩
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ (ε < ε₃ ∧ ε < ε₄) ∧ ε < 1 ∧ ε < 1 / (|C| + 1) := by simpa only [lt_min_iff] using hlt
  obtain ⟨y1, -, -, -, -, Hm⟩ := H4 ε h0 e2
  have hd (r : ℝ) (hr : 0 < r) : 0 < cutMass ε r := div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith))
  refine
    { pos := h0
      lt_one := e5
      one_le := y1
      finP := fun r hr => ⟨by rw [(Hm r hr).1]; exact ENNReal.ofReal_lt_top⟩
      evenP := fun r hr => (H7 ε h0 e3 r hr).1
      massP := fun r hr => ?_
      finV := fun r hr => ⟨by rw [(Hm r hr).2]; exact ENNReal.ofReal_lt_top⟩
      evenV := fun r hr => ((H7 ε h0 e3 r hr).2 2 (by norm_num)).1
      massV := fun r hr => ?_
      finS := fun r hr => (H1 ε h0 e1 r hr).2.2.1
      tvS := fun r hr => ?_
      massS := fun r hr => (H1 ε h0 e1 r hr).2.2.2.2.1
      fourierS := fun r hr => (H1 ε h0 e1 r hr).2.2.2.2.2.1
      flow := fun r hr => (H8 ε h0 e4 r hr).1 }
  · rw [measureReal_def, (Hm r hr).1, ENNReal.toReal_ofReal (div_nonneg (zero_le_one.trans y1) (hd r hr).le)]
  · rw [measureReal_def, (Hm r hr).2, ENNReal.toReal_ofReal']
    exact max_le (le_abs_self _) (abs_nonneg _)
  · have := hd r hr
    refine tv_le_of_le (by positivity) ((H1 ε h0 e1 r hr).2.2.2.1.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ this.le)))
    rw [lt_div_iff₀ (by positivity)] at e6
    linarith [mul_le_mul_of_nonneg_right (le_abs_self C) h0.le]

variable {ε r a : ℝ} {ψ : Space → ℝ}

/-- `∫|ψ|` for a function with `|ψ| ≤ a` that vanishes outside the ball of radius `a`. -/
theorem integral_abs_le (h0 : ∀ x, a < ‖x‖ → ψ x = 0) (hb : ∀ x, |ψ x| ≤ a) : ∫ x, |ψ x| ≤ a * volume.real (Metric.closedBall (0 : Space) a) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.closedBall (0 : Space) a) fun x hx => by
    rw [h0 x (by simpa using hx), abs_zero]]
  refine (le_abs_self _).trans ?_
  exact norm_setIntegral_le_of_norm_le_const (f := fun x => |ψ x|) (measure_closedBall_lt_top) fun x _ => by simpa using hb x

/-- `|∫ψ dμ| ≤ a³ ∫|x|⁻² d|μ|`. -/
theorem abs_vintegral_le_inv_sq {μ : SignedMeasure Space} {M : ℝ} (hM : 0 ≤ M) (hμ : ∫⁻ x, (‖x‖ₑ ^ 2)⁻¹ ∂μ.variation ≤ ENNReal.ofReal M) (h0 : ∀ x, a < ‖x‖ → ψ x = 0)
    (hb : ∀ x, |ψ x| ≤ a) : |∫ᵛ x, ψ x ∂•μ| ≤ a ^ 3 * M := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (hb 0)
  have hpt (x : Space) : ‖ψ x‖ₑ ≤ ENNReal.ofReal (a ^ 3) * (‖x‖ₑ ^ 2)⁻¹ := by
    by_cases hx : a < ‖x‖
    · simp [h0 x hx]
    rcases ha.eq_or_lt with rfl | ha'
    · have : ψ x = 0 := abs_nonpos_iff.1 (hb x)
      simp [this]
    have h1 : ‖x‖ₑ ^ 2 ≤ ENNReal.ofReal (a ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 hx) 2)
    calc ‖ψ x‖ₑ ≤ ENNReal.ofReal a := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb x)
      _ = ENNReal.ofReal (a ^ 3) * (ENNReal.ofReal (a ^ 2))⁻¹ := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      _ ≤ _ := mul_le_mul_right (ENNReal.inv_le_inv.2 h1) _
  have h : ‖∫ᵛ x, ψ x ∂•μ‖ₑ ≤ ENNReal.ofReal (a ^ 3 * M) := by
    refine (KernelNorm.enorm_integral_le μ ψ).trans ((lintegral_mono hpt).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right hμ _
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- The first term of the right side of e.ampl.D against `ψ` (line 4508). -/
theorem abs_flow_term_le (H : FlowData ε 2) (hr : 0 < r) {N : ℝ} (hN : 0 ≤ N) (hD : ∀ q, |signedFourier (covDefect ε r) q| ≤ N * r ^ (alphaExp ε + 2) * ‖q‖ ^ 2) (hψ : IsCc ψ) :
    |∫ᵛ x, ψ x ∂•signedConv (signedConv (signedDiff (cutDensityMeasure ε r) 0) (shiftedCov ε r + signedDiff (freeCutCov ε r) 0)) (covDefect ε r)| ≤
      (∫ x, |ψ x|) * (6 * smoothConst * N * r ^ (alphaExp ε - 3)) := by
  have hd := H.cutMass_pos hr
  have hα : alphaExp ε ≤ 2 := by have := H.lt_one; unfold alphaExp; linarith
  obtain ⟨g1, g2, -⟩ := H.free hr
  obtain ⟨k1, -, -⟩ := H.kernel hr
  obtain ⟨d1, -, -⟩ := H.defect hr
  set S : SignedMeasure Space := shiftedCov ε r + signedDiff (freeCutCov ε r) 0 with hS
  have s1 : SineFree S := (H.sineFree_shiftedCov hr).add g1
  have s2 : tv S ≤ 3 / cutMass ε r := ((tv_add_le _ _).trans (add_le_add (H.tvS r hr) g2)).trans_eq (by ring)
  have hν : SineFree (signedConv S (covDefect ε r)) := s1.conv d1
  rw [vintegral_eq_of_fourier ((k1.conv s1).conv d1) (k1.conv hν) (fun q => by rw [fourier_conv _ d1, fourier_conv _ s1, fourier_conv _ hν, fourier_conv _ d1, mul_assoc]) hψ]
  have hB (q : Space) : |signedFourier (signedConv S (covDefect ε r)) q| ≤ 3 / cutMass ε r * (N * r ^ (alphaExp ε + 2)) * ‖q‖ ^ 2 := by
    rw [fourier_conv _ d1, abs_mul, mul_assoc]
    exact mul_le_mul ((abs_signedFourier_le _ _).trans s2) (hD q) (abs_nonneg _) (by positivity)
  refine (abs_vintegral_kernel_conv_le (H.density_nonneg hr) hr hν hB hψ).trans (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => abs_nonneg _))
  have hp : r ^ (alphaExp ε + 2) * r ^ (-5 : ℝ) = r ^ (alphaExp ε - 3) := by
    rw [← Real.rpow_add hr]
    ring_nf
  have hs := smoothConst_nonneg
  calc alphaExp ε * cutMass ε r * (smoothConst * (3 / cutMass ε r * (N * r ^ (alphaExp ε + 2))) * r ^ (-5 : ℝ))
      = alphaExp ε * (3 * smoothConst * N * (r ^ (alphaExp ε + 2) * r ^ (-5 : ℝ))) := by field_simp
    _ ≤ 2 * (3 * smoothConst * N * (r ^ (alphaExp ε + 2) * r ^ (-5 : ℝ))) := mul_le_mul_of_nonneg_right hα (by positivity)
    _ = _ := by rw [hp]; ring

end Phi44Eps.Proofs.SecondOrder
