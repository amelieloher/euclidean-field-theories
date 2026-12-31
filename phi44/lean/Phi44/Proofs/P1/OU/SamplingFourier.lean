module

public import Phi44.Proofs.P1.OU.SymbolPeriodization
public import Phi44.Defs.S1314.Symbol
public import Phi44.Defs.S8b.Waves
public import Phi44.Defs.S9.FiniteVolume
import Phi44.Proofs.P1.OU.LatticeFolding

/-!
# Poisson summation for the periodized sampling weights

A symbol supported in the interior Brillouin zone is evaluated at the
centered torus momenta. Its inverse Fourier integral supplies the
lattice weights in the periodized test from paper lines 4948–4950.
-/

open MeasureTheory Set

namespace Phi44.Proofs

private theorem ou_torusMomentumBZ_mem_bz {L : ℕ} [NeZero L] (j : TorusSite L) :
    torusMomentumBZ j ∈ brillouinZone := by
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hk (k : Fin 4) : -Real.pi ≤ torusMomentumBZ j k ∧ torusMomentumBZ j k ≤ Real.pi := by
    have hh := (j k).valMinAbs_mem_Ioc
    have h₁ : -(L : ℝ) ≤ ((j k).valMinAbs : ℝ) * 2 := by exact_mod_cast hh.1.le
    have h₂ : ((j k).valMinAbs : ℝ) * 2 ≤ (L : ℝ) := by exact_mod_cast hh.2
    exact ⟨(le_div_iff₀ hL).mpr (by nlinarith only [mul_le_mul_of_nonneg_right h₁ Real.pi_pos.le]),
      (div_le_iff₀ hL).mpr (by nlinarith only [mul_le_mul_of_nonneg_right h₂ Real.pi_pos.le])⟩
  exact ⟨fun k => (hk k).1, fun k => (hk k).2⟩

private theorem ou_periodicSymbol_at_grid {H : (Fin 4 → ℝ) → ℂ}
    (hH : ∀ q, H q ≠ 0 → ∀ k, |q k| < Real.pi) {L : ℕ} [NeZero L] (j : TorusSite L) :
    ouPeriodicSymbol H (torusMomentum j) = H (torusMomentumBZ j) := by
  classical
  have hw (k : Fin 4) : ∃ v : ℤ, ((j k).valMinAbs : ℤ) = ((j k).val : ℤ) + (L : ℤ) * v :=
    (ZMod.intCast_eq_iff L _ _).mp (ZMod.coe_valMinAbs (j k))
  choose v hv using hw
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have he : torusMomentum j = ou_symbolTranslate (torusMomentumBZ j) (-v) := by
    funext k
    have hh : ((j k).valMinAbs : ℝ) = ((j k).val : ℝ) + (L : ℝ) * v k := by exact_mod_cast hv k
    simp only [ou_symbolTranslate, torusMomentum, torusMomentumBZ, Pi.neg_apply, Int.cast_neg]
    rw [hh]
    field_simp [hL]
    ring
  rw [he, ou_periodicSymbol_translate, ou_periodicSymbol_eq_on_bz hH (ou_torusMomentumBZ_mem_bz j)]

/-- In a period cell the inverse Fourier coefficient is the full inverse
Fourier integral of the unextended symbol. -/
public theorem ou_periodicSymbol_coeff {H : (Fin 4 → ℝ) → ℂ}
    (hH : ∀ q, H q ≠ 0 → ∀ k, |q k| < Real.pi) (z : Site) :
    fourierCoeff4 (ouPeriodicSymbol H) z = fourierIntegral4 H (fun k => (z k : ℝ)) := by
  unfold fourierCoeff4 fourierIntegral4
  congr 1
  have hm : MeasurableSet brillouinZone := measurableSet_Icc
  rw [← integral_indicator hm]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun q => ?_
  by_cases hq : q ∈ brillouinZone
  · rw [indicator_of_mem hq, ou_periodicSymbol_eq_on_bz hH hq]
    rfl
  · rw [indicator_of_notMem hq]
    dsimp only
    rw [show H q = 0 by
        by_contra hn
        exact hq ⟨fun k => (abs_lt.mp (hH q hn k)).1.le, fun k => (abs_lt.mp (hH q hn k)).2.le⟩, zero_mul]

private theorem ou_periodicSymbol_update (H : (Fin 4 → ℝ) → ℂ) (q : Fin 4 → ℝ) (k : Fin 4) :
    ouPeriodicSymbol H (Function.update q k (q k + 2 * Real.pi)) = ouPeriodicSymbol H q := by
  classical
  let v : Site := fun l => if l = k then 1 else 0
  have he : Function.update q k (q k + 2 * Real.pi) = ou_symbolTranslate q v := by
    funext l
    by_cases h : l = k
    · subst l
      simp [v, ou_symbolTranslate]
    · simp [v, h, ou_symbolTranslate]
  rw [he, ou_periodicSymbol_translate]

private theorem ou_momentumDot_liftSite {L : ℕ} [NeZero L] (j x : TorusSite L) :
    momentumDot (torusMomentum j) (liftSite x) = wavePhase j x := by
  unfold momentumDot torusMomentum liftSite wavePhase
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Testing a periodized torus field against a sampled inverse Fourier
integral gives the spin-wave sum. The mode coefficient is the symbol
value times L⁻², since the wave already contains one factor of L⁻². -/
public theorem ou_sampled_fourier_torus_test (hPoisson : TorusPoissonSummation.Stmt)
    {H : (Fin 4 → ℝ) → ℂ} (hC : Continuous H)
    (hH : ∀ q, H q ≠ 0 → ∀ k, |q k| < Real.pi)
    (a : Site → ℂ) (ha : Summable (fun z => ‖a z‖))
    (haH : ∀ z, a z = fourierIntegral4 H (fun k => (z k : ℝ)))
    {L : ℕ} [NeZero L] (φ : TorusField L) :
    (∑' z : Site, a z * (periodize L φ z : ℂ)) =
      ∑ j : TorusSite L, (((L : ℂ) ^ 2)⁻¹ * H (torusMomentumBZ j)) * wave j φ := by
  have hCoeff (z : Site) : fourierCoeff4 (ouPeriodicSymbol H) z = a z :=
    (ou_periodicSymbol_coeff hH z).trans (haH z).symm
  have hS : Summable (fun z => ‖fourierCoeff4 (ouPeriodicSymbol H) z‖) := by simpa only [hCoeff] using ha
  have hP (x : TorusSite L) := hPoisson (ouPeriodicSymbol H) (ou_periodicSymbol_continuous hC hH)
    (ou_periodicSymbol_update H) hS L (liftSite x)
  simp_rw [hCoeff, ou_momentumDot_liftSite, ou_periodicSymbol_at_grid hH] at hP
  rw [ou_lattice_fold_test a ha φ]
  simp_rw [← hP, wave, waveCoeff, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  rw [show ((L : ℂ) ^ 4)⁻¹ = ((L : ℂ) ^ 2)⁻¹ * ((L : ℂ) ^ 2)⁻¹ by
    rw [← mul_inv, ← pow_add]]
  ring

end Phi44.Proofs
