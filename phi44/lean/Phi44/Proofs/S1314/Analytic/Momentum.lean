module

public import Phi44.Statements.S1314.InfVol
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Approximation by torus momenta in Lemma 13.8

The identification at real momenta at line 4722 uses Lemma 13.7 along a
sequence in the momentum grids. Rounding on the slightly smaller interval
also covers the lower boundary of the Brillouin zone.
-/

public section

open Filter
open scoped Topology

namespace Phi44.Proofs

private noncomputable def roundedMode (N : ℕ) (p : ℝ) : ℤ :=
  ⌊p * ((N : ℝ) - 2) / (2 * Real.pi)⌋

private theorem roundedMode_representative {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {p : ℝ} (hp : -Real.pi ≤ p ∧ p ≤ Real.pi) :
    (roundedMode N p : ZMod N).valMinAbs = roundedMode N p := by
  let T := (N : ℝ) - 2
  have hT : 0 ≤ T := sub_nonneg.mpr (by exact_mod_cast hN)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hlow : -(T / 2) ≤ p * T / (2 * Real.pi) := by
    apply (le_div_iff₀ hπ).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hp.1 hT]
  have hhigh : p * T / (2 * Real.pi) ≤ T / 2 := by
    apply (div_le_iff₀ hπ).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hp.2 hT]
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_, ?_⟩
  · have hh := Int.sub_one_lt_floor (p * T / (2 * Real.pi))
    have h : -(N : ℝ) < (roundedMode N p : ℝ) * 2 := by
      change p * T / (2 * Real.pi) - 1 < (roundedMode N p : ℝ) at hh
      dsimp [T] at hlow
      linarith
    exact_mod_cast h
  · have hh := Int.floor_le (p * T / (2 * Real.pi))
    have h : (roundedMode N p : ℝ) * 2 ≤ N := by
      change (roundedMode N p : ℝ) ≤ p * T / (2 * Real.pi) at hh
      dsimp [T] at hhigh
      linarith
    exact_mod_cast h

private theorem roundedMode_error {N : ℕ} [NeZero N] {p : ℝ} (hp : |p| ≤ Real.pi) :
    |2 * Real.pi * (roundedMode N p : ℝ) / N - p| ≤ (4 * Real.pi) / N := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  let v := p * ((N : ℝ) - 2) / (2 * Real.pi)
  have hdiff : |(roundedMode N p : ℝ) - v| ≤ 1 := by
    have hl := Int.sub_one_lt_floor v
    have hu := Int.floor_le v
    change v - 1 < (roundedMode N p : ℝ) at hl
    change (roundedMode N p : ℝ) ≤ v at hu
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have heq : 2 * Real.pi * (roundedMode N p : ℝ) / N - p =
      (2 * Real.pi * ((roundedMode N p : ℝ) - v) - 2 * p) / N := by
    dsimp [v]
    field_simp [Real.pi_ne_zero, hN.ne']
    ring
  rw [heq, abs_div, abs_of_pos hN]
  apply div_le_div_of_nonneg_right _ hN.le
  calc
    _ ≤ |2 * Real.pi * ((roundedMode N p : ℝ) - v)| + |2 * p| := by simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le _ (0 : ℝ) (2 * p)
    _ ≤ 4 * Real.pi := by
      rw [abs_mul (2 * Real.pi), abs_mul (2 : ℝ) p, abs_of_pos (by positivity : 0 < 2 * Real.pi),
        abs_of_pos (by norm_num : 0 < (2 : ℝ))]
      nlinarith only [mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2 * Real.pi), hp]

/-- Every point of the closed Brillouin zone is the limit of torus
momenta along any diverging sequence of positive side lengths. -/
theorem exists_torusMomentumBZ_tendsto
    (N : ℕ → ℕ) [∀ M, NeZero (N M)]
    (hN : Tendsto (fun M => (N M : ℝ)) atTop atTop)
    {p : Fin 4 → ℝ} (hp : p ∈ brillouinZone) :
    ∃ ks : ∀ M, TorusSite (N M),
      Tendsto (fun M => torusMomentumBZ (ks M)) atTop (𝓝 p) := by
  let ks (M : ℕ) (k : Fin 4) : ZMod (N M) := roundedMode (N M) (p k)
  refine ⟨ks, tendsto_pi_nhds.mpr fun k => ?_⟩
  have hpk : -Real.pi ≤ p k ∧ p k ≤ Real.pi := ⟨hp.1 k, hp.2 k⟩
  have hb : ∀ᶠ M in atTop, 2 ≤ N M :=
    (hN.eventually_ge_atTop (2 : ℝ)).mono fun M hM => by exact_mod_cast hM
  have ht : Tendsto (fun M => (4 * Real.pi) / (N M : ℝ)) atTop (𝓝 0) :=
    hN.const_div_atTop _
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [hb] with M hM
  simp only [torusMomentumBZ, ks, roundedMode_representative hM hpk, Real.dist_eq]
  exact roundedMode_error (abs_le.mpr hpk)

/-- Sides of the tuned tori diverge when the base of the scales exceeds one. -/
theorem tendsto_tunedSide_atTop (D : TunedSetup) (hb : 1 < D.b) :
    Tendsto (fun M => (D.side M : ℝ)) atTop atTop := by
  have hQ : 0 < (D.Q : ℝ) := by exact_mod_cast D.Q_pos
  simpa only [TunedSetup.side, levelSide, Nat.sub_zero, Nat.cast_mul, Nat.cast_pow] using
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (D.b : ℝ) by exact_mod_cast hb)).const_mul_atTop hQ

end Phi44.Proofs
