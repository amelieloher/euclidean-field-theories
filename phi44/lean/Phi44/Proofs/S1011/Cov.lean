module

public import Phi44.Proofs.S1011.Cov.Momentum
public import Phi44.Statements.S1011.PoissonSlices
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Proofs.S1011.Cov.CriticalField
import Phi44.Proofs.S1011.Cov.PositionEstimate
import Phi44.Proofs.S1011.Cov.PositionSymmetry

/-! The two bounds of Theorem 10.1 (paper lines 3048–3235). -/

namespace Phi44.Proofs

open Filter MeasureTheory Set
open scoped Topology

/-- The covariance estimates in momentum and position space, together with
the domain conditions for the critical field. -/
public theorem criticalCovariance_of
    (h1 : LevelLawChain.Stmt) (h2 : FlowExports.Stmt)
    (h3 : GaussianReference.alias.Stmt) (h4 : GaussianReference.planeWave.Stmt)
    (h5 : TorusFourier.Stmt) (h6 : RiemannSum.ofCellOscillation.Stmt)
    (_h7 : TunedMass.Stmt) (h8 : TunedTori.Stmt) (h9 : CriticalPoint.Stmt)
    (h10 : CriticalFlow.Stmt) (h11 : PoissonSlices.Stmt) (h12 : FreeStateLaw.Stmt)
    (h13 : FreeStateCorrelationsNonnegative.ofLimit.Stmt) :
    CriticalCovariance.Stmt := by
  have hmom := criticalCovariance_momentum_of h1 h2 h3 h4 h5 h6 h8 h9 h10
  have hcomp := covariance_flow_comparison h10
  have hfield := covariance_criticalField_eventually h9 h12 h13
  obtain ⟨g₀, hg₀, _, _, _, _, hpoint⟩ := h9
  obtain ⟨g₁, hg₁, hslice⟩ := h11
  unfold CriticalCovariance.Stmt TunedSetup.Eventually
  unfold CriticalFlow.Stmt at h10
  unfold TunedTori.Stmt at h8
  unfold TunedSetup.Eventually at hmom hcomp h10 h8
  filter_upwards [hmom, hcomp, h10, h8] with kap hm hc hf ht
  filter_upwards [hm, hc, hf, ht, eventually_ge_atTop (8 : ℕ)] with b hm hc hf ht hb
  intro bpos ho
  filter_upwards [hm bpos ho, hc bpos ho, hf bpos ho, ht bpos ho] with θ hm hc hf ht
  intro Q Qpos hratio
  filter_upwards [hm Q Qpos hratio, hc Q Qpos hratio, hf Q Qpos hratio, ht Q Qpos hratio]
    with Cbar hm hc hf ht
  filter_upwards [hm, hc, hf, ht] with K' hm hc hf ht
  let D : TunedSetup := ⟨kap, b, θ, Q, Cbar, K', bpos, Qpos⟩
  let : NeZero b := ⟨bpos.ne'⟩
  obtain ⟨M, hM, hm⟩ := hm
  obtain ⟨K, hK, hc⟩ := hc
  obtain ⟨c, hcp, L, _, hf⟩ := hf
  obtain ⟨B, hB, hposition⟩ := covariance_position_estimate hb hM.le hK.le
  let C := max M B
  refine ⟨C, hM.trans_le (le_max_left _ _), ?_⟩
  have hsmall : Ioo (0 : ℝ) (min (min g₀ g₁) 1) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_min (lt_min hg₀ hg₁) zero_lt_one))
  filter_upwards [hm, hc, hf, ht, hfield, hsmall] with g hm hc hf ht hfield hg
  have hg' := (lt_min_iff.mp hg.2)
  have hg₀' := (lt_min_iff.mp hg'.1).1.le
  have hg₁' := (lt_min_iff.mp hg'.1).2.le
  refine ⟨hfield, fun T => ⟨?_, ?_⟩⟩
  · intro G hG
    filter_upwards [hm T G hG] with p hp hpz
    exact (hp hpz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · intro m x hlo hhi
    obtain ⟨_, _, _, _, _, _, _, _, _, _, G₀, hG₀, _⟩ := hpoint g hg.1 hg₀'
    obtain ⟨G, hGm, hG⟩ := covariance_measurable_spectral hG₀
    have hlevels := (hf.2 T).2.2.1
    have hpos (i : ℕ) : 0 ≤ T.critG i :=
      (div_nonneg hcp.le (by have := hg.1; positivity)).trans (hlevels i).1
    have hsym := covariance_twoPoint_signedPerm T (TunedTori.Stmt.tunedFlow ht T).2
    have hP := covariance_direction_poisson hG (hslice g hg.1 hg₁').2 hsym
    obtain ⟨e, s, hmax, hnorm, hfirst⟩ := covariance_site_first_max x
    let y := covariance_signedPerm e s x
    have hylo : (b : ℝ) ^ m ≤ siteNorm y := by rw [hnorm]; exact hlo
    have hyhi : siteNorm y < (b : ℝ) ^ (m + 1) := by rw [hnorm]; exact hhi
    have hy := hposition hg'.2.le hpos (fun i => (hlevels i).2.2) (hc T).2
      hGm hG hP hfield.integrableOn_inv_latticeSymbol (hm T G hG)
      m y (fun i => (hmax i).1) hfirst hylo hyhi
    rw [hsym e s x, covariance_latticeGreen_signedPerm e s x, hnorm] at hy
    exact hy.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)) (sq_nonneg _))

end Phi44.Proofs
