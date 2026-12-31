module

public import Phi44Eps.Statements.Foundations.P1b.PacketAndHeatBath
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Coefficients
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.Foundations.PacketWave.Decay
import Phi44Eps.Proofs.Foundations.PacketWave.Symbol
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The norms and the Fourier transform of the wave packet

Proofs of `Phi44Eps.PacketWaveNorms.Stmt` and `Phi44Eps.PacketWaveFourier.Stmt` (`paper/phi44eps.tex`, lines 377 and 5935). The `ℓ²` norm is Plancherel's formula
with `∫ ψ² = (2π)³`. The Fourier transform of a periodisation on the torus of side `N` is the Fourier transform on `ℤ³` at the momenta `2πk/N`, which may be
represented in `[-π,π]³`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs.PacketWave

open Phi44Eps.Proofs.Fourier

/-! ### The torus -/

variable {N : ℕ} [NeZero N]

/-- The momentum `2πk/N` represented in `[-π,π)³`. -/
private noncomputable def repMomentum (k : TorusSite N) : Space := (2 * Real.pi / (N : ℝ)) • siteToSpace (torusRep k)

private theorem repMomentum_mem (k : TorusSite N) : repMomentum k ∈ brillouinZone := by
  intro i
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hpi := Real.pi_pos
  have he : repMomentum k i = 2 * Real.pi / N * (-((-(k i)).valMinAbs : ℝ)) := by simp [repMomentum, siteToSpace, torusRep]
  have hm := ZMod.valMinAbs_mem_Ioc (-(k i))
  have h1 : -(N : ℝ) < ((-(k i)).valMinAbs : ℝ) * 2 := by exact_mod_cast hm.1
  have h2 : ((-(k i)).valMinAbs : ℝ) * 2 ≤ N := by exact_mod_cast hm.2
  have h3 : repMomentum k i = Real.pi * (-(((-(k i)).valMinAbs : ℝ) * 2) / N) := by rw [he]; ring
  have h4 : -(((-(k i)).valMinAbs : ℝ) * 2) / N ≤ 1 := (div_le_one hN).mpr (by linarith)
  have h5 : -1 ≤ -(((-(k i)).valMinAbs : ℝ) * 2) / N := (le_div_iff₀ hN).mpr (by linarith)
  rw [h3]
  exact ⟨by nlinarith, by nlinarith⟩

/-- `e^{ip·x}` is the character of the torus also for the representative `p` of the momentum in the zone. -/
private theorem exp_repMomentum (k : TorusSite N) (x : Site) :
    Complex.exp ((momentumDot (repMomentum k) x : ℂ) * Complex.I) = torusChar k (torusProj N x) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hq : momentumQuotient (repMomentum k) = momentumQuotient (torusMomentum k) := by
    refine (momentumQuotient_eq_iff _ _).mpr ?_
    have h (i : Fin 3) : ∃ m : ℤ, (torusRep k i) - ((k i).val : ℤ) = N * m := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp ?_
      have := congrFun (torusProj_torusRep k) i
      simp only [torusProj] at this
      simp [this]
    choose m hm using h
    refine ⟨m, ?_⟩
    ext i
    have hi : ((torusRep k i : ℤ) : ℝ) = ((k i).val : ℝ) + N * m i := by
      have := congrArg (Int.cast : ℤ → ℝ) (hm i)
      push_cast at this
      linarith
    simp only [repMomentum, torusMomentum, siteToSpace, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hi]
    field_simp
  rw [← mFourier_momentumQuotient, hq, mFourier_momentumQuotient, exp_momentumDot_torusMomentum]

/-- The Fourier transform of the periodisation is the restriction of the Fourier transform to the momenta of the torus. -/
private theorem torusFourier_periodize {a : Field} (ha : Summable a) (k : TorusSite N) :
    Phi44Eps.torusFourier (periodize N a) k = Phi44Eps.latticeFourier a (repMomentum k) := by
  have hexp (x : Site) : Complex.exp (-(momentumDot (repMomentum k) x : ℂ) * Complex.I) = torusChar k (-torusProj N x) := by
    rw [← conj_torusChar, ← exp_repMomentum, ← Complex.exp_conj]
    simp
  have hs := (summable_latticeFourier ha (repMomentum k)).hasSum.tsum_fiberwise (torusProj N)
  rw [Phi44Eps.latticeFourier, ← hs.tsum_eq, tsum_fintype, Phi44Eps.torusFourier]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [exp_neg_momentumDot_torusRep, periodize, Complex.ofReal_tsum, ← tsum_mul_right]
  refine tsum_congr fun x => ?_
  have hx : torusProj N (x : Site) = z := x.2
  rw [hexp, hx]

/-! ### The `ℓ²` norm -/

private theorem tsum_sq_packetWave (ψ : PacketProfile) {L : ℝ} (hL : 1 ≤ L) (hs : Summable (packetWave ψ L)) : ∑' x, packetWave ψ L x ^ 2 = 1 := by
  have hL0 : 0 < L := by linarith
  have hsq : (L ^ (3 / 2 : ℝ)) ^ 2 = L ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast]
    norm_num
  have hint : ∫ p in brillouinZone, (L ^ (3 / 2 : ℝ) * ψ.toFun (L • p)) ^ 2 = (2 * Real.pi) ^ 3 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
      rw [profile_smul_eq_zero_of_notMem ψ hL hp, mul_zero, zero_pow two_ne_zero]]
    simp_rw [mul_pow, hsq]
    rw [integral_const_mul, Measure.integral_comp_smul volume (fun q => ψ.toFun q ^ 2) L, ψ.integral_sq, finrank_euclideanSpace_fin,
      abs_of_pos (by positivity), smul_eq_mul, mul_inv_cancel_left₀ (by positivity), mul_pow]
  have h := (summable_mul_and_plancherel hs hs).2
  have hzone : ∫ p in brillouinZone, Phi44Eps.latticeFourier (packetWave ψ L) p * starRingEnd ℂ (Phi44Eps.latticeFourier (packetWave ψ L) p) =
      (((2 * Real.pi) ^ 3 : ℝ) : ℂ) := by
    rw [← hint, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_brillouinZone fun p hp => ?_
    simp only [latticeFourier_packetWave ψ hL hs hp, Complex.conj_ofReal]
    push_cast
    ring
  rw [hzone] at h
  apply Complex.ofReal_injective
  simp_rw [pow_two]
  rw [h]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

end Phi44Eps.Proofs.PacketWave

namespace Phi44Eps.Proofs

open Phi44Eps.Proofs.PacketWave Phi44Eps.Proofs.Fourier

/-- **The norms of the wave packet** (`Phi44Eps.PacketWaveNorms.Stmt`, line 5935). -/
theorem packetWaveNorms : Phi44Eps.PacketWaveNorms.Stmt := by
  intro ψ
  obtain ⟨C, hC, h⟩ := exists_packetWave_l1_bound ψ
  refine ⟨C, hC, fun L hL => ⟨(h L hL).1, (h L hL).2, tsum_sq_packetWave ψ hL (h L hL).1.of_abs, fun x => ?_⟩⟩
  simp only [packetWave, momentumDot_neg_right, Real.cos_neg]

/-- **The Fourier transform of the wave packet** (`Phi44Eps.PacketWaveFourier.Stmt`, lines 377 and 5935). -/
theorem packetWaveFourier : Phi44Eps.PacketWaveFourier.Stmt := by
  intro ψ L hL
  obtain ⟨C, -, h⟩ := exists_packetWave_l1_bound ψ
  have hs : Summable (packetWave ψ L) := (h L hL).1.of_abs
  exact ⟨(h L hL).1, fun p hp => latticeFourier_packetWave ψ hL hs hp, fun N _ k =>
    (torusFourier_periodize hs k).trans (latticeFourier_packetWave ψ hL hs (repMomentum_mem k))⟩

end Phi44Eps.Proofs
