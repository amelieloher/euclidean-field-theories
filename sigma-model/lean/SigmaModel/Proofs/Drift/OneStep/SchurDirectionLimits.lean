module

public import SigmaModel.Proofs.Drift.OneStep.SchurPlaneLine
public import SigmaModel.Proofs.Drift.OneStep.ScalarDirection
public import SigmaModel.Proofs.Drift.OneStep.ScalarCorrectionRow
import SigmaModel.Proofs.Drift.OneStep.AffineDerivative

/-!
# Scalar directional time coefficients

L2387, L2390 and L2406. The first and second scalar directional
derivatives are the plane limits of the finite Schur line jets.
The finite line is shortened to lie in the input neighborhood.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapOneStepBounds

open FreeStep DriftWard DriftMapRegularity

/-- The first and second derivatives of the finite scalar kernel along the
unscaled input line. -/
@[expose] noncomputable def squareSchurDirection (φ : ℝ → ℝ) (L s : ℕ) [NeZero L]
    (k v : Lattice → ℝ) (j : ℕ) (x : Site (s+3) (s+3)) : ℝ :=
  iteratedDeriv j (fun t : ℝ => squareSchur φ L s (k + t • v) 0 x) 0

/-- Directional limits have a uniform output decay proportional to the power
of the direction size. The size and localization of the direction may be
arbitrary; only the neighborhood of time zero depends on them. -/
theorem schur_direction_limits (hSchur : DriftSchurBounds.Stmt)
    (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ M : ℝ, 0 < M ∧
      ∀ k v : Lattice → ℝ, IsDriftScalar F h 0 k →
        Summable (fun x => |v x| * Real.exp (h * latticeSize x)) →
        (∑' x, v x) = 0 →
        (∀ x, v (quarterTurn x) = v x ∧ v (swapAxes x) = v x) →
        driftAffine v = 0 →
        ∃ τ r : ℝ, 0 < τ ∧ 0 < r ∧ ∃ C : ℝ → Lattice → Lattice → ℝ,
          (∀ t ∈ Set.Ioo (-r) (1+r),
            (ordinaryGrid φ L).IsCovariance (k + (t*τ) • v) (C t)) ∧
          ∀ j : ℕ, 0 < j → j ≤ 2 →
            let D (x : Lattice) := τ⁻¹ ^ j *
              iteratedDeriv j (fun t => (ordinaryGrid φ L).nextForm (C t) x) 0
            (∀ x, Tendsto (fun s => squareSchurDirection φ L s k v j
              ((squarePeriods s).proj x)) atTop (𝓝 (D x))) ∧
            (∀ x, |D x| ≤ M * Real.exp (-c * euclNorm x) * (driftStripNorm v h).toReal ^ j) ∧
            (∀ x, DifferentiableAt ℝ (fun t => (ordinaryGrid φ L).nextForm (C t) x) 0) := by
  obtain ⟨c, h₀, hc, hh₀, line⟩ := plane_schur_line hSchur φ hφ F
  refine ⟨c, h₀, hc, hh₀, fun h hh hSmall => ?_⟩
  obtain ⟨ε, hε, L₀, line⟩ := line h hh hSmall
  refine ⟨L₀, fun L _ hL => ?_⟩
  obtain ⟨M, hM, line⟩ := line L hL
  refine ⟨M, hM, fun k v hk hv hz hSym haff => ?_⟩
  obtain ⟨τ, hτ, hRad⟩ := scalar_direction_radius hh hε hk hv hz hSym haff
  have hk' := (hRad τ (by rw [abs_of_pos hτ])).1
  obtain ⟨r, hr, C, hC, hJet⟩ := line k (k + τ • v)
    (scalar_radius_mono (by positivity) hk) hk'
  have hMix (t : ℝ) : scalarMix k (k + τ • v) t = k + (t*τ) • v := by
    funext x
    simp only [scalarMix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨τ, r, hτ, hr, C, fun t ht => hMix t ▸ hC t ht, fun j hj hj' => ?_⟩
  let D (x : Lattice) := τ⁻¹ ^ j *
    iteratedDeriv j (fun t => (ordinaryGrid φ L).nextForm (C t) x) 0
  have hZero : (0 : ℝ) ∈ Set.Ioo (-r) (1+r) := ⟨by linarith, by linarith⟩
  have hv' := DriftSchur.stripNorm_finite hh hv (even_of_turn fun x => (hSym x).1)
  have hδ : (driftStripNorm (k + τ • v - k) h).toReal ≤ τ * (driftStripNorm v h).toReal := by
    rw [show k + τ • v - k = τ • v by abel]
    have hb := stripNorm_smul_le (h := h) v τ
    rw [abs_of_pos hτ] at hb
    have hfin : ENNReal.ofReal τ * driftStripNorm v h ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv'
    have ht := ENNReal.toReal_mono hfin hb
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ.le] using ht
  refine ⟨fun x => ?_, fun x => ?_, fun x => (hJet 0 hZero x).1⟩
  · have h := ((hJet 0 hZero x).2.2 j hj').1.const_mul (τ⁻¹ ^ j)
    have he (s : ℕ) :
        τ⁻¹ ^ j * iteratedDeriv j (fun t =>
          squareSchur φ L s (scalarMix k (k + τ • v) t) 0 ((squarePeriods s).proj x)) 0 =
        squareSchurDirection φ L s k v j ((squarePeriods s).proj x) := by
      let f (t : ℝ) := squareSchur φ L s (k + t • v) 0 ((squarePeriods s).proj x)
      have hf : (fun t => squareSchur φ L s (scalarMix k (k + τ • v) t) 0
          ((squarePeriods s).proj x)) = fun t => f (τ * t) := by
        funext t
        rw [hMix, mul_comm t τ]
      rw [hf]
      change _ = iteratedDeriv j f 0
      interval_cases j
      · simp only [iteratedDeriv_one, deriv_rescale_zero, pow_one, ← mul_assoc,
          inv_mul_cancel₀ hτ.ne', one_mul]
      · rw [second_deriv_rescale_zero, ← mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hτ.ne', one_pow, one_mul]
    exact h.congr (fun s => he s)
  · have hbnd := ((hJet 0 hZero x).2.2 j hj').2 hj
    have h' := hbnd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hδ j)
      (by positivity : 0 ≤ M * Real.exp (-c * euclNorm x)))
    dsimp only [D]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ⁻¹ ^ j)]
    refine (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ τ⁻¹ ^ j)).trans_eq ?_
    rw [mul_pow]
    calc
      _ = (τ⁻¹ * τ) ^ j * (M * Real.exp (-c * euclNorm x) * (driftStripNorm v h).toReal ^ j) := by
        rw [mul_pow]
        ring
      _ = _ := by rw [inv_mul_cancel₀ hτ.ne', one_pow, one_mul]

end SigmaModel.DriftMapOneStepBounds
