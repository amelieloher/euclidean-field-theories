module

public import Phi44Eps.Statements.S1314.GrowthRate
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Average
import Phi44Eps.Proofs.S1314.ResponseCoefficient.Instance
import Phi44Eps.Proofs.S1314.ResponseCoefficient.StepTwo
import Phi44Eps.Proofs.S7.Coupling.Bounds
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.Shape
import Phi44Eps.Proofs.S8.Response.Derivatives

/-!
# Proposition 14.1, The coefficient of the response

Paper `paper/phi44eps.tex`, lines 5063–5153. `R ∂_R log(θ/χ) = 2ρ_R - ι_R`, and `2ρ_R - ι_R + β_R g_R/3` is an average over the momenta (`rate_eq`). For every momentum `StepTwo.lean` gives
`a'/(2χ') = (u/χ) w² (1 + w) + O((1 + R|p|)(g_R + r/R) u/χ)` with `w = Ĝ/χ`, and `a/χ = (u/χ) w² + O(R|p| g_R u/χ)`. So the main terms cancel, and the average of the error is
`O(g_R (g_R + r/R))`, since `(2π)⁻³ ∫ K̂_R (1 + R|p|) ≤ C R⁻³` and `q u/(χ R³) ≤ C g_R`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace ResponseWave

open InsertionResponse

variable {ε : ℝ} {g : ℝ≥0∞} {lam R r : ℝ}

/-- The main terms cancel at every momentum. -/
private theorem scalar_cancel {a b X Y V G e₁ e₂ B P T : ℝ} (hX : 0 < X) (hY : 0 < Y) (hV : 0 < V) (hB : 1 ≤ B) (hP : 0 ≤ P) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hT : T = e₁ + e₂)
    (ha : |a - V * (G / X) ^ 2| ≤ B * P * (e₁ * V)) (hb : |b - 2 * (Y * V / X) * ((G / X) ^ 2 * (1 + G / X))| ≤ 20 * (70 * B ^ 3) * ((1 + P) * T * (Y * V / X))) :
    |X⁻¹ * a + (-(2 * Y)⁻¹ * b + V / X ^ 4 * G ^ 3)| ≤ 701 * B ^ 3 * T * (V / X) * (1 + P) := by
  have e : X⁻¹ * a + (-(2 * Y)⁻¹ * b + V / X ^ 4 * G ^ 3) = X⁻¹ * (a - V * (G / X) ^ 2) - (2 * Y)⁻¹ * (b - 2 * (Y * V / X) * ((G / X) ^ 2 * (1 + G / X))) := by
    field_simp
    ring
  have h1 : |X⁻¹ * (a - V * (G / X) ^ 2)| ≤ X⁻¹ * (B * P * (e₁ * V)) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hX)]
    exact mul_le_mul_of_nonneg_left ha (inv_pos.2 hX).le
  have h2 : |(2 * Y)⁻¹ * (b - 2 * (Y * V / X) * ((G / X) ^ 2 * (1 + G / X)))| ≤ (2 * Y)⁻¹ * (20 * (70 * B ^ 3) * ((1 + P) * T * (Y * V / X))) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have h3 : B * P * e₁ ≤ B ^ 3 * ((1 + P) * T) := by
    have h4 : B ≤ B ^ 3 := le_self_pow₀ hB (by norm_num)
    have h5 : P * e₁ ≤ (1 + P) * T := mul_le_mul (by linarith) (by linarith) he₁ (by linarith)
    rw [mul_assoc]
    exact mul_le_mul h4 h5 (mul_nonneg hP he₁) (by positivity)
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
  have h6 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ V / X by positivity)
  calc _ = B * P * e₁ * (V / X) + 700 * B ^ 3 * ((1 + P) * T) * (V / X) := by field_simp; ring
    _ ≤ B ^ 3 * ((1 + P) * T) * (V / X) + 700 * B ^ 3 * ((1 + P) * T) * (V / X) := add_le_add_left h6 _
    _ = _ := by ring

/-- `2ρ_R - ι_R = -β_R g_R/3 + O(g_R² + g_R r/R)`. -/
private theorem exists_rate_bound {Cw C₀ : ℝ} (hCw : 0 ≤ Cw) (hC₀ : 0 ≤ C₀) : ∃ C : ℝ, ∃ η > (0 : ℝ), ∀ (ε : ℝ) (g : ℝ≥0∞) (lam r R : ℝ), IsFlowParam ε g lam → ε < 1 / 100 → 2 ≤ r → r ≤ R →
    (∀ S ∈ Icc r R, InRegion Cw η ε g lam S) → (∀ S ∈ Icc r R, massLoop ε g lam S ≤ C₀ * runningCoupling ε g lam S ∧ couplingLoop ε g lam S ≤ C₀ * runningCoupling ε g lam S) →
    |2 * massLoop ε g lam R - insertedMassLoop ε g lam R r + 1 / 3 * runningBeta ε g lam R * runningCoupling ε g lam R| ≤
      C * (runningCoupling ε g lam R ^ 2 + runningCoupling ε g lam R * (r / R)) := by
  obtain ⟨B, hB, η, hη, hsys⟩ := exists_waveSystem hCw hC₀
  obtain ⟨N, hN, hkey⟩ := exists_key
  obtain ⟨I, hI, hint⟩ := exists_integral_symbol_le
  refine ⟨701 * B ^ 3 * I * N, η, hη, fun ε g lam r R hp hε hr2 hrR hw hl => ?_⟩
  have hr : 0 < r := by linarith
  have hR : 0 < R := hr.trans_le hrR
  have hRR : R ∈ Icc r R := ⟨hrR, le_rfl⟩
  have hreg := hw R hRR
  have hχ := hreg.finite
  have hsys' := hsys ε g lam r R hp hε (by linarith) hrR hw hl
  have hzero : (0 : Space) ∈ brillouinZone := fun k => ⟨by simpa using Real.pi_pos.le, by simpa using Real.pi_pos.le⟩
  obtain ⟨hX, hY, hV, hg, hq⟩ := (hsys' 0 hzero).pos R hRR
  set X := cutChi ε g lam R with hXdef
  set Y := dSum ε g lam R (flowKernel ε r) 1 (wOne 1) with hYdef
  set V := rSum (cutLaw ε g lam R 0) 2 (wOne 2) with hVdef
  set γ := runningCoupling ε g lam R with hγ
  set q := alphaExp ε * cutMass ε R with hqdef
  have hrR0 : 0 ≤ r / R := by positivity
  have hT : 0 ≤ γ + r / R := by linarith
  rw [rate_eq hp hR hχ hr, abs_mul, abs_of_pos hq]
  have h1 := abs_average_le (h := fun p => 701 * B ^ 3 * (γ + r / R) * (V / X) * (1 + R * ‖p‖)) R (by fun_prop) fun p hpz =>
    scalar_cancel (P := R * ‖p‖) hX hY hV hB (by positivity) hg.le hrR0 rfl ((hsys' p hpz).ba R hRR) ((hsys' p hpz).step_two hrR R hRR)
  rw [average_const_mul] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (hint R (hr2.trans hrR)) (by positivity))
  refine (mul_le_mul_of_nonneg_left h2 hq.le).trans ?_
  have h3 := mul_le_mul_of_nonneg_left (hkey ε g lam R hp hR hX hreg.strip hreg.slow hV) (show 0 ≤ 701 * B ^ 3 * (γ + r / R) * I / X by positivity)
  refine (le_of_eq ?_).trans (h3.trans_eq ?_)
  · ring
  · rw [← hXdef, ← hγ]
    field_simp

/-- The choice of the constants (adapted from `Proofs/S8/Response/Main.lean`). -/
private theorem region (Cw : ℝ) : ∃ C₀ ≥ (0 : ℝ), ∀ η > (0 : ℝ), ForStaticConstants Cw fun K => 2 ≤ K.Rstar ∧
    ∀ (ε : ℝ), 0 ≤ ε → ε < 1 / 100 → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) → ∀ R, K.Rstar ≤ R → IsWeak K ε g lam R →
      InRegion Cw η ε g lam R ∧ massLoop ε g lam R ≤ C₀ * runningCoupling ε g lam R ∧ couplingLoop ε g lam R ≤ C₀ * runningCoupling ε g lam R := by
  obtain ⟨r₂, -, η', hη', h⟩ := exists_slow Cw
  obtain ⟨r₃, -, _, -, C, hC⟩ := couplingEquationBounds Cw
  refine ⟨|C|, abs_nonneg _, fun η hη => ?_⟩
  refine (forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => min η η') (fun _ _ => lt_min hη hη') fun _ _ => max 2 (max r₂ r₃)).mono fun K hK h1 => ?_
  obtain ⟨⟨h2, h3⟩, ⟨h4, h5⟩, h6⟩ := h1
  obtain ⟨h7, h8⟩ := max_le_iff.1 h6
  obtain ⟨h9, h10⟩ := max_le_iff.1 h8
  refine ⟨h7, fun ε e0 e1 g lam hgb R hR hw => ?_⟩
  have hs := h K hK h2 h3 h4 (h5.trans (min_le_right _ _)) h9 ε g lam e0 e1.le hgb R hR hw
  obtain ⟨-, -, -, -, b1, -, b2, -⟩ := hC K hK h2 h3 h4 ε g lam R ⟨e0, e1.le.trans (by norm_num), hgb⟩ (h10.trans hR) hw
  have hle := mul_le_mul_of_nonneg_right (le_abs_self C) hs.coupling.le
  exact ⟨⟨hw.chi_lt_top, hw.mass.trans h3, hK ▸ hw.bounds, hs, hw.coupling.trans (h5.trans (min_le_left _ _))⟩, b1.trans hle, b2.trans hle⟩

/-- `R ∂_R log(θ/χ) = 2ρ - ι`. -/
private theorem hasDerivAt_log (hp : IsFlowParam ε g lam) (hr : 0 < r) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    0 < response ε g lam R r ∧ 0 < cutChi ε g lam R ∧
      HasDerivAt (fun S => Real.log (response ε g lam S r / cutChi ε g lam S)) ((2 * massLoop ε g lam R - insertedMassLoop ε g lam R r) / R) R := by
  have hX := (shapeSeries ε g lam R hp hR hχ).chi_pos
  have hθ : 0 < response ε g lam R r := div_pos (insertedChi_pos hp hR hχ hr) hX
  have hd := logD_chi hp hR hχ
  have h1 := ((logD_inserted hp hR hχ hr).div hd hX.ne').div hd hX.ne'
  have e : (fun S => response ε g lam S r / cutChi ε g lam S) =ᶠ[𝓝 R] fun S => dSum ε g lam S (flowKernel ε r) 1 (wOne 1) / cutChi ε g lam S / cutChi ε g lam S := by
    filter_upwards [finite_nhds hp hR hχ] with S hS
    rw [response, insertedChi_eq hp (isInsertion_flowKernel hp hr) (decays_flowKernel hp hr) hS.1 hS.2]
  have h2 := HasDerivAt.congr_of_eventuallyEq h1 e
  rw [← e.self_of_nhds] at h2
  refine ⟨hθ, hX, (h2.log (div_pos hθ hX).ne').congr_deriv ?_⟩
  field_simp
  ring

end ResponseWave

open ResponseWave InsertionResponse

/-- **Proposition 14.1, The coefficient of the response** (line 5063). -/
theorem responseCoefficient : Phi44Eps.ResponseCoefficient.Stmt := by
  filter_upwards [eventually_ge_atTop 0] with Cw hCw
  obtain ⟨C₀, hC₀, hreg⟩ := region Cw
  obtain ⟨C, η, hη, hrate⟩ := exists_rate_bound hCw hC₀
  refine ⟨C, (hreg η hη).mono fun K _ ⟨hK, h⟩ => ⟨1 / 100, by norm_num, fun ε h0 h1 g lam hgb r R hr hrR hw => ?_⟩⟩
  have hp : IsFlowParam ε g lam := ⟨h0.le, h1.le.trans (by norm_num), hgb⟩
  have hr2 : 2 ≤ r := hK.trans hr
  have hr0 : 0 < r := by linarith
  have hw' (S : ℝ) (hS : S ∈ Icc r R) := h ε h0.le h1 g lam hgb S (hr.trans hS.1) (hw S hS)
  obtain ⟨hθ, hX, hD⟩ := hasDerivAt_log hp hr0 (hr0.trans_le hrR) (hw' R ⟨hrR, le_rfl⟩).1.finite
  exact ⟨hθ, hX, _, hD, hrate ε g lam r R hp h1 hr2 hrR (fun S hS => (hw' S hS).1) fun S hS => (hw' S hS).2⟩

end Phi44Eps.Proofs
