module

public import Phi44.Statements.S7.GaussianReference
public import Phi44.Proofs.S8b.Fixed.FourierFactors
public import Phi44.Proofs.S8b.Fixed.GaussianFactors
public import Phi44.Proofs.S8b.Fixed.Modulus
import Phi44.Proofs.S8b.Fixed.SpectralMass

/-! The depth-uniform change of a Gaussian average at fixed stiffness
under a change of scheduled mass, paper lines 2432–2441. -/

open MeasureTheory Set
open scoped Matrix

namespace Phi44.Proofs.Fixed

/-- At fixed stiffness the Gaussian averages of a field derivative
satisfy the square-root mass modulus with the same spatial envelope. -/
public theorem refAvgDeriv_mass_move
    (hS : ReferenceSymbols.Stmt) (hG : GaussianReference.Stmt) (ha : GaussianReference.alias.Stmt) :
    ∃ B > (0 : ℝ), ∀ (b N : ℕ) [NeZero b] [NeZero N], 3 ≤ b → Odd b → Even N →
    ∀ (m k : ℕ) (ν : ℝ), ν ∈ Icc (1 / 2 : ℝ) 2 →
    ∀ t t' : ℝ, t ∈ Ioc (0 : ℝ) 1 → t' ∈ Ioc (0 : ℝ) 1 →
    1 ≤ t * (N : ℝ) ^ 2 → 1 ≤ t' * (N : ℝ) ^ 2 →
    ∀ {r E : ℝ}, 0 < r → 0 ≤ E →
    ∀ {H : TorusField N → ℝ}, ContDiff ℝ (k + 1 : ℕ) H → DerivBound r (k + 1) H E →
    ∀ xs : Fin k → TorusSite N,
      Integrable (fun φ => derivEntry k H φ xs) (refLaw b m N ν t) →
      Integrable (fun φ => derivEntry k H φ xs) (refLaw b m N ν t') →
      |refAvgDeriv b m N ν t' k H xs - refAvgDeriv b m N ν t k H xs| ≤
        E * √(massModulus |t - t'|) * B *
          ((2 * (1 - Real.exp (-(r / 2)))⁻¹) ^ 4) ^ 2 * env r 1 xs := by
  obtain ⟨D, hD, hspec⟩ := spectral_sqrt_mass_comparison hS
  obtain ⟨_, _, V, _, hRef⟩ := hG
  obtain ⟨_, _, _, _, hS⟩ := hS
  refine ⟨D + 2 * Real.exp (2 * V), by positivity, ?_⟩
  intro b N _ _ hb ho hN m k ν hν t t' ht ht' hs hs' r E hr hE H hH hjet xs hi hi'
  by_cases he : t = t'
  · subst t'
    simp [massModulus]
  have hε : 0 < |t - t'| := abs_pos.mpr (sub_ne_zero.mpr he)
  have hlog : 0 < Real.log (2 + |t - t'|⁻¹) := Real.log_pos (by linarith [inv_nonneg.mpr hε.le])
  have hd : 0 < √(massModulus |t - t'|) := Real.sqrt_pos.2 (mul_pos hε hlog)
  have hp (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) (j : TorusSite N) :
      0 ≤ refSymbol b m ν u (centeredMomentum j) := by
    have hh := ((hS b hb ho m ν hν).1 u ⟨hu.1.le, hu.2⟩ _
      (centeredMomentum_mem j) (Or.inl hu.1)).2.2.1 1 (by simp)
    exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hh.2) (by norm_num)
  obtain ⟨S, T, hSS, hTT, hΔ⟩ := refCov_mass_factors ha hb ho hN m hν ht.1 ht'.1
    (fun j => ⟨hp t ht j, hp t' ht' j⟩)
  have hinc (x : TorusSite N) : ((T - S) * (T - S)ᵀ) x x ≤ D * √(massModulus |t - t'|) ^ 2 := by
    rw [hΔ, Real.sq_sqrt (massModulus_nonneg hε.le)]
    exact hspec b N hb ho m ν hν t t' ht ht' hs hs'
  have get (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) := (hRef b hb ho).1 N hN m ν hν u hu
  have hV (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) (hsize : 1 ≤ u * (N : ℝ) ^ 2)
      (x : TorusSite N) : refCov b m N ν u x x ≤ V := by
    have hh := (get u hu).2.2.2.2.2.2.2.1 hsize x x
    have hz : torusDist x x = 0 := by simp [torusDist, cdist]
    rw [hz, add_zero, one_pow, div_one] at hh
    exact (le_abs_self _).trans hh
  exact refAvgDeriv_move_of_factors hd hr hE hD.le (get t ht).1 (get t' ht').1
    (hV t ht hs) (hV t' ht' hs') S T hSS hTT hinc hH hjet xs hi hi'

end Phi44.Proofs.Fixed
