module

public import Phi44Eps.Proofs.S10.Compare.Setting
import Phi44Eps.Proofs.S10.Compare.Lattice
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.S1112.CutoffData.Trees
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S7.Bounds.Numbers
import Phi44Eps.Proofs.S7.Running.Proof

/-!
# The two laws of Proposition 10.5 as one situation

Paper `paper/phi44eps.tex`, lines 3448–3482. Changes of the constants, the waiting times, the lengths of the window, and the distance of the statement in terms of the differences of `Point.lean`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal

namespace Phi44Eps.Proofs.Compare

/-! ### Changes of the constants -/

theorem LateIndex.enlarge {C C' : ℝ≥0∞} (h : C ≤ C') (j : LateIndex C) : ∃ i : LateIndex C', i.ε = j.ε ∧ i.g = j.g ∧ i.lam = j.lam ∧ i.R = j.R := by
  have hs := j.sizes
  have up {x y : ℝ≥0∞} (hx : x ≤ C * y) : x ≤ C' * y := hx.trans (mul_le_mul' h le_rfl)
  exact ⟨⟨j.ε, j.g, j.lam, j.R, j.param, j.one_le, j.finite, ⟨hs.profile.trans h, hs.jump.trans h, up hs.defect, fun n h1 h2 => up (hs.shape n h1 h2), up hs.quartic, up hs.sextic, up hs.forcing⟩,
    j.mass, j.loop, up j.coupling, up j.quartic, j.scale.trans h, j.kernel.trans h⟩, rfl, rfl, rfl, rfl⟩

theorem linear_enlarge {l₀ l₁ : ℕ} {c C C' R₀ : ℝ} (hR₀ : 0 < R₀) (hC : C ≤ C') {R₁ : ℝ≥0∞} {gbar : ℝ → ℝ} {a z s : ℕ → ℝ → ℝ≥0∞} (H : LinearEquationBounds l₀ l₁ c C R₀ R₁ gbar a z s) :
    LinearEquationBounds l₀ l₁ c C' R₀ R₁ gbar a z s := by
  have h1 {R : ℝ} (hR : R₀ ≤ R) : ENNReal.ofReal (C * (R₀ / R) ^ c) ≤ ENNReal.ofReal (C' * (R₀ / R) ^ c) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (div_nonneg hR₀.le (hR₀.le.trans hR)) _))
  exact ⟨fun R hR hR' l hl hl' => (H.gap R hR hR' l hl hl').trans (add_le_add (mul_le_mul' (h1 hR) le_rfl) (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl)),
    fun R hR hR' => (H.all R hR hR').trans (add_le_add (mul_le_mul' (h1 hR) le_rfl) (mul_le_mul' (ENNReal.ofReal_le_ofReal hC) le_rfl))⟩

/-- `Γ(1-α/2)⁻¹` is bounded. -/
theorem exists_unscale : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 10 → ‖cutMass ε 1‖ₑ ≤ C := by
  obtain ⟨m, hm, M, hM, h⟩ := KernelBounds.exists_Gamma_bounds
  refine ⟨ENNReal.ofReal (1 / m), ENNReal.ofReal_ne_top, fun ε h0 h1 => ?_⟩
  obtain ⟨h2, h3⟩ := h (1 - alphaExp ε / 2) (by constructor <;> unfold alphaExp <;> linarith only [h0, h1])
  rw [cutMass, Real.one_rpow, Real.enorm_of_nonneg (one_div_nonneg.2 (hm.le.trans h2))]
  exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hm h2)

/-! ### Lengths -/

/-- The waiting time of (e.fix.wait) is at least `R_*` and at least `ε⁻²`. -/
theorem wait_le {Rstar ε N : ℝ} {g : ℝ≥0∞} (hR : 1 ≤ Rstar) (h0 : 0 < ε) (h1 : ε ≤ 1) (hN : ε ^ (-2 : ℝ) * earlyLateLength Rstar ε g ≤ N) : ε ^ (-2 : ℝ) ≤ N ∧ Rstar ≤ N := by
  have h2 : 1 ≤ ε ^ (-2 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1 (by norm_num)
  have h3 : Rstar ≤ earlyLateLength Rstar ε g := by
    refine le_mul_of_one_le_right (zero_le_one.trans hR) (Real.one_le_exp (mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg ?_) Real.posLog_nonneg)))
    rwa [le_div_iff₀ h0, one_mul]
  exact ⟨(le_mul_of_one_le_right (zero_le_one.trans h2) (hR.trans h3)).trans hN, (h3.trans (le_mul_of_one_le_left (zero_le_one.trans (hR.trans h3)) h2)).trans hN⟩

theorem window_lt {N R r : ℝ} {S : ℝ≥0∞} (hN : 0 < N) (hR : R ∈ lengthWindow S) (hr : r ≤ N * R) : ENNReal.ofReal r < ENNReal.ofReal N * S := by
  refine (ENNReal.ofReal_le_ofReal hr).trans_lt ?_
  rw [ENNReal.ofReal_mul hN.le]
  exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hN).ne' ENNReal.ofReal_ne_top hR.2

/-! ### The distance -/

private theorem profile_signed {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ} (H : ShapeSeriesConverge ε g lam R) : signedDiff (runningProfile ε g lam R) 0 = siteMeasure R (profileWeight ε g lam R) := siteLaw_signed H.profile.1

private theorem map_signed (α : Measure Space) [IsFiniteMeasure α] (O : Space ≃ₗᵢ[ℝ] Space) : signedDiff (α.map O) 0 = (signedDiff α 0).map O := by
  have hO : Measurable (O : Space → Space) := O.continuous.measurable
  have i1 : IsFiniteMeasure (α.map O) := Measure.isFiniteMeasure_map α O
  ext s hs
  rw [signedDiff_apply _ _ hs, VectorMeasure.map_apply _ hO hs, signedDiff_apply _ _ (hO hs)]
  simp only [Measure.real, Measure.map_apply hO hs, Measure.coe_zero, Pi.zero_apply]

namespace Duo

variable {C : ℝ≥0∞}

private theorem converge (D : Duo C) {R : ℝ} (hR : R ∈ lengthWindow D.S) : ShapeSeriesConverge D.ε D.g₁ D.lam₁ (D.N₁ * R) ∧ ShapeSeriesConverge D.ε D.g₂ D.lam₂ (D.N₂ * R) := by
  obtain ⟨i, h1, h2, h3, h4⟩ := D.late₁ R hR
  obtain ⟨i', h1', h2', h3', h4'⟩ := D.late₂ R hR
  have e1 := i.converge
  have e2 := i'.converge
  rw [h1, h2, h3, h4] at e1
  rw [h1', h2', h3', h4'] at e2
  exact ⟨e1, e2⟩

private theorem profile_eq (D : Duo C) {R : ℝ} (hR : R ∈ lengthWindow D.S) :
    signedDiff (runningProfile D.ε D.g₁ D.lam₁ (D.N₁ * R)) ((runningProfile D.ε D.g₂ D.lam₂ (D.N₂ * R)).map D.O) = (D.fst R).P - (D.snd R).P := by
  obtain ⟨c1, c2⟩ := D.converge hR
  have p1 := CutoffData.runningProfile_prob c1
  have p2 := CutoffData.runningProfile_prob c2
  have i2 : IsFiniteMeasure ((runningProfile D.ε D.g₂ D.lam₂ (D.N₂ * R)).map D.O) := Measure.isFiniteMeasure_map _ _
  rw [← LatticeOps.signedDiff_eq_sub, map_signed, profile_signed c1, profile_signed c2]
  rfl

/-- The distance of the statement. -/
theorem dist_eq (D : Duo C) {R : ℝ} (hR : R ∈ lengthWindow D.S) : lawDistance D.ε D.O D.g₁ D.lam₁ (D.N₁ * R) D.g₂ D.lam₂ (D.N₂ * R) = D.dist R := by
  have h1 : ENNReal.ofReal |runningMass D.ε D.g₁ D.lam₁ (D.N₁ * R) - runningMass D.ε D.g₂ D.lam₂ (D.N₂ * R)| = D.dy R := (Real.enorm_eq_ofReal_abs _).symm
  have h2 : ENNReal.ofReal D.ε⁻¹ = (ENNReal.ofReal D.ε)⁻¹ := ENNReal.ofReal_inv_of_pos D.ε_pos
  have h3 : ENNReal.ofReal (D.ε ^ 2)⁻¹ = (ENNReal.ofReal D.ε)⁻¹ ^ 2 := by rw [ENNReal.ofReal_inv_of_pos (pow_pos D.ε_pos 2), ENNReal.ofReal_pow D.ε_pos.le, ENNReal.inv_pow]
  unfold lawDistance
  simp only
  rw [h1, h2, h3, D.profile_eq hR]
  rfl

end Duo

end Phi44Eps.Proofs.Compare
