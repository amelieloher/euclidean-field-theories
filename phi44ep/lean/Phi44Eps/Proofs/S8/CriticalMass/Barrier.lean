module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S8.Response.Main
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The upper bound of `y_R` at the critical mass

Paper `paper/phi44eps.tex`, lines 2473–2477. The paper solves (e.flow.y) from `R` to infinity. Here the same bound follows without an integral: `w = y_R - 1 - Cg_R` satisfies `R ∂_R w ≥ w`, so if it is positive at one length,
it grows at least like `R`, which contradicts `w ≤ δ`.
-/

public section

open Filter Set
open scoped ENNReal

namespace Phi44Eps.Proofs.CriticalMassFlow

/-- A bounded function with `R ∂_R w ≥ w` is nowhere positive. -/
theorem nonpos_of_growth {w v : ℝ → ℝ} {r₀ : ℝ} (h0 : 0 < r₀) (hw : ∀ R, r₀ ≤ R → HasDerivAt w (R⁻¹ * v R) R) (hv : ∀ R, r₀ ≤ R → w R ≤ v R)
    (hb : ∀ R, r₀ ≤ R → w R ≤ 1) : ∀ R, r₀ ≤ R → w R ≤ 0 := by
  intro R hR
  by_contra! hpos
  have hR0 := h0.trans_le hR
  have hd (S : ℝ) (hS : R ≤ S) : HasDerivAt (fun S => w S / S) ((v S - w S) / S ^ 2) S := by
    have hS0 := hR0.trans_le hS
    refine ((hw S (hR.trans hS)).div (hasDerivAt_id S) hS0.ne').congr_deriv ?_
    simp only [id_eq, mul_one]
    rw [mul_right_comm, inv_mul_cancel₀ hS0.ne', one_mul]
  have hm : MonotoneOn (fun S => w S / S) (Ici R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici R) (fun S hS => (hd S hS).continuousAt.continuousWithinAt)
      (fun S hS => (hd S (interior_subset hS)).differentiableAt.differentiableWithinAt) fun S hS => ?_
    rw [(hd S (interior_subset hS)).deriv]
    exact div_nonneg (sub_nonneg.2 (hv S (hR.trans (interior_subset hS)))) (sq_nonneg S)
  set T := max R (2 * R / w R) with hT
  have hRT : R ≤ T := le_max_left _ _
  have hT0 := hR0.trans_le hRT
  have h1 : w R / R ≤ w T / T := hm (mem_Ici.2 le_rfl) hRT hRT
  have h2 : 2 * R / w R ≤ T := le_max_right _ _
  rw [div_le_iff₀ hpos] at h2
  rw [div_le_div_iff₀ hR0 hT0] at h1
  have h3 := mul_le_mul_of_nonneg_right (hb T (hR.trans hRT)) hR0.le
  linarith

/-- **`y_R ≤ 1 + Cg_R` for a law that is weak with `y_R ≥ 1` at all lengths** (lines 2473–2477). -/
theorem exists_mass_le : ∀ᶠ Cw in atTop, ∃ C : ℝ, ForStaticConstants Cw fun K => ∃ εstar > (0 : ℝ), ∀ ε : ℝ, 0 ≤ ε → ε < εstar → ∀ (g : ℝ≥0∞) (lam : ℝ), IsFerroParam g (-lam) →
    WeakOn K ε g lam (Ici K.Rstar) → (∀ R, K.Rstar ≤ R → 1 ≤ runningMass ε g lam R) →
      ∀ R, K.Rstar ≤ R → runningMass ε g lam R ≤ 1 + C * runningCoupling ε g lam R := by
  obtain ⟨C₀, hL⟩ := loopBounds
  filter_upwards [slowVariation] with Cw h1
  refine ⟨2 * |C₀|, (h1.and (forStaticConstants_bounds Cw (δ₀ := 1 / 10) (by norm_num) (G := fun _ => 1) (fun _ _ => one_pos) fun _ _ => 1)).mono
    fun K _ ⟨⟨ε₁, hε₁, r1⟩, ⟨hδ, hδ1⟩, _, hK⟩ => ⟨min ε₁ (1 / 10), lt_min hε₁ (by norm_num), fun ε h0 hε g lam hgb hw hy => ?_⟩⟩
  have hp : IsFlowParam ε g lam := ⟨h0, (hε.trans_le (min_le_right _ _)).le, hgb⟩
  have hK0 : 0 < K.Rstar := one_pos.trans_le hK
  have hs := (r1 ε h0 (hε.trans_le (min_le_left _ _)) g lam hgb).1
  set e : ℝ → ℝ := fun R => ε + 4 * massLoop ε g lam R - couplingLoop ε g lam R with he
  set v : ℝ → ℝ := fun R => alphaExp ε * runningMass ε g lam R * (runningMass ε g lam R - 1) - massLoop ε g lam R * runningMass ε g lam R -
    2 * |C₀| * (e R * runningCoupling ε g lam R) with hvdef
  have hdata (R : ℝ) (hR : K.Rstar ≤ R) := runningEquations ε g lam R hp (hK0.trans_le hR) (hw R hR).chi_lt_top
  have hgrow : ∀ R, K.Rstar ≤ R → runningMass ε g lam R - 1 - 2 * |C₀| * runningCoupling ε g lam R ≤ 0 := by
    refine nonpos_of_growth (v := v) hK0 (fun R hR => ?_) (fun R hR => ?_) fun R hR => ?_
    · obtain ⟨-, -, -, -, -, h2, h3⟩ := hdata R hR
      refine ((h2.sub_const 1).sub (h3.const_mul (2 * |C₀|))).congr_deriv ?_
      simp only [hvdef, he]
      ring
    · have hR0 := hK0.trans_le hR
      obtain ⟨-, hg, -, hlog, -, -⟩ := hs R hR (hw R hR)
      have hdg := (hdata R hR).2.2.2.2.2.2
      have h4 : R * deriv (fun S => Real.log (runningCoupling ε g lam S)) R = e R := by
        rw [(hdg.log hg.ne').deriv, he]
        field_simp
      rw [h4] at hlog
      have hy10 := (hw R hR).mass.trans hδ1
      obtain ⟨-, hρ0, hρ, -, -⟩ := hL ε g lam R hp (hK.trans hR) (hw R hR).chi_lt_top hy10
      have hy1 := hy R hR
      simp only [hvdef]
      have hα : 3 / 2 ≤ alphaExp ε := by unfold alphaExp; linarith
      generalize runningMass ε g lam R = y at *
      generalize runningCoupling ε g lam R = G at *
      generalize massLoop ε g lam R = ρ at *
      generalize e R = q at *
      generalize alphaExp ε = α at *
      have hu : 0 ≤ y - 1 := sub_nonneg.2 hy1
      have hA := abs_nonneg C₀
      have hAG : 0 ≤ |C₀| * G := mul_nonneg hA hg.le
      have k1 : 3 / 2 * (y - 1) ≤ α * y * (y - 1) := by
        refine mul_le_mul_of_nonneg_right ?_ hu
        exact hα.trans (le_mul_of_one_le_right (by linarith) hy1)
      have k2 : ρ * y ≤ |C₀| * G * (11 / 10) :=
        mul_le_mul (hρ.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) hg.le)) (by linarith [(abs_le.1 hy10).2]) (by linarith) hAG
      have k3 : 2 * |C₀| * (q * G) ≤ 1 / 8 * (2 * (|C₀| * G)) := by
        calc 2 * |C₀| * (q * G) = q * (2 * (|C₀| * G)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (abs_le.1 hlog).2 (by linarith)
      linarith
    · have hg := (hs R hR (hw R hR)).2.1
      have h5 := (abs_le.1 ((hw R hR).mass.trans hδ1)).2
      have h6 : 0 ≤ 2 * |C₀| * runningCoupling ε g lam R := by positivity
      linarith
  exact fun R hR => by linarith [hgrow R hR]

end Phi44Eps.Proofs.CriticalMassFlow
