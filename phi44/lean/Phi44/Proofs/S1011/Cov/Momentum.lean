module

public import Phi44.Proofs.S1011.Cov.FlowComparison
public import Phi44.Proofs.S1011.Cov.TunedExports
public import Phi44.Proofs.S1011.Cov.IntegratedBound
public import Phi44.Statements.S1011.Covariance
public import Phi44.Statements.S9.CriticalPoint
import Phi44.Proofs.S1011.Cov.LimitSymbol
import Phi44.Proofs.S1011.Cov.MomentumInduction
import Phi44.Proofs.S1011.Cov.SpectralUniqueness

/-! The momentum bound of Theorem 10.1 (paper lines 3060–3121). -/

namespace Phi44.Proofs

open Filter MeasureTheory
open scoped Topology

private theorem ae_positive_momentum : ∀ᵐ p : Fin 4 → ℝ, 0 < euclidNorm p := by
  have h : ∀ᵐ p : Fin 4 → ℝ, p ∈ ({0} : Set (Fin 4 → ℝ))ᶜ := by
    apply ae_iff.mpr
    change volume (({0} : Set (Fin 4 → ℝ))ᶜ)ᶜ = 0
    rw [compl_compl]
    exact measure_singleton _
  filter_upwards [h] with p hp
  by_contra! hnp
  have hzero : p = 0 := by
    funext j
    have := (covariance_coordinate_le_norm p j).trans hnp
    exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
  exact hp (by simp only [Set.mem_singleton_iff, hzero])

/-- The first bound of Theorem 10.1 for every spectral version and all tuned
flows, with the comparison constant chosen before the coupling. -/
public theorem criticalCovariance_momentum_of
    (h1 : LevelLawChain.Stmt) (h2 : FlowExports.Stmt)
    (h3 : GaussianReference.alias.Stmt) (h4 : GaussianReference.planeWave.Stmt)
    (h5 : TorusFourier.Stmt) (h6 : RiemannSum.ofCellOscillation.Stmt)
    (h8 : TunedTori.Stmt) (h9 : CriticalPoint.Stmt) (h10 : CriticalFlow.Stmt) :
    TunedSetup.Eventually fun D => ∃ C > (0 : ℝ), ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ T : TunedFlow D g, ∀ Ghat : (Fin 4 → ℝ) → ℝ, IsCriticalSpectralDensity g Ghat →
        ∀ᵐ p : Fin 4 → ℝ, p ∈ brillouinZone →
          |latticeSymbol p * Ghat p - (T.critNu (momentumLevel D.b (euclidNorm p)))⁻¹| ≤
            C * T.critG (momentumLevel D.b (euclidNorm p)) ^ 2 := by
  have hexp := covariance_tuned_exports h2
  have hcomp := covariance_flow_comparison h10
  unfold TunedSetup.Eventually CriticalFlow.Stmt TunedTori.Stmt at *
  obtain ⟨g₀, hg₀, _, _, cG, hcG, hpoint⟩ := h9
  filter_upwards [hexp, h8, hcomp, h10] with kap he ht hc hf
  filter_upwards [he, ht, hc, hf, eventually_ge_atTop (3 : ℕ)] with b he ht hc hf hb
  intro bpos ho
  have hθmax : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ≤ 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds zero_lt_one)).mono fun _ h => h.le
  filter_upwards [he bpos ho, ht bpos ho, hc bpos ho, hf bpos ho, hθmax] with θ he ht hc hf hθ
  intro Q Qpos hratio
  filter_upwards [he Q Qpos hratio, ht Q Qpos hratio, hc Q Qpos hratio, hf Q Qpos hratio]
    with Cbar he ht hc hf
  filter_upwards [he, ht, hc, hf] with K' he ht hc hf
  let D : TunedSetup := ⟨kap, b, θ, Q, Cbar, K', bpos, Qpos⟩
  let : NeZero b := ⟨bpos.ne'⟩
  obtain ⟨E, hE, he⟩ := he
  obtain ⟨K, hK, hc⟩ := hc
  obtain ⟨c, hc₀, L, hL, hf⟩ := hf
  let δ := (b : ℝ)⁻¹ ^ 2 / 8
  have hb₀ : 0 < (b : ℝ) := Nat.cast_pos.mpr bpos
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let A := 2 * (36 / δ) ^ 2 * E
  have hA : 0 < A := by dsimp only [A]; positivity
  let C := 64 * (A + K / 64) + 24 * K + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hpointg : Set.Ioo 0 g₀ ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iio_mem_nhds hg₀)
  have heSmall : ∀ᶠ g in 𝓝[>] (0 : ℝ), E * (L * g) ^ 2 < (2 * (36 / δ))⁻¹ := by
    have hcont : Continuous fun g : ℝ => E * (L * g) ^ 2 := by fun_prop
    have hval : E * (L * (0 : ℝ)) ^ 2 < (2 * (36 / δ))⁻¹ := by
      simp only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
    exact eventually_nhdsWithin_of_eventually_nhds (hcont.continuousAt.eventually (gt_mem_nhds hval))
  have hkSmall : ∀ᶠ g in 𝓝[>] (0 : ℝ), K * g ≤ 1 / 25 :=
    (eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul continuous_id' : Continuous (fun g : ℝ => K * g)).continuousAt.eventually
        (gt_mem_nhds (by norm_num : K * (0 : ℝ) < 1 / 25)))).mono fun _ h => h.le
  filter_upwards [he, ht, hc, hf, hpointg, heSmall, hkSmall] with g he ht hc hf hg hEs hKs
  intro T Ghat hG
  have hft := hf.2 T
  have hlevels := hft.2.2.1
  have hpos (m : ℕ) : 0 < T.critG m :=
    (div_pos hc₀ (by have := hg.1; positivity)).trans_le (hlevels m).1
  have hle (m : ℕ) : T.critG m ≤ L * g := by
    calc
      _ ≤ L / (g⁻¹ + m) := (hlevels m).2.1
      _ ≤ L / g⁻¹ := div_le_div_of_nonneg_left hL.le (inv_pos.mpr hg.1)
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
      _ = _ := by rw [div_inv_eq_mul]
  have hν (m : ℕ) : 0 < T.critNu m := by linarith only [(abs_le.mp (hlevels m).2.2).1]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, G₀, hG₀, hGbounds⟩ := hpoint g hg.1 hg.2.le
  have hnonneg : ∀ᵐ p ∂volume.restrict brillouinZone, 0 ≤ Ghat p := by
    have hGs := covariance_spectral_ae_eq hG hG₀
    filter_upwards [hGs, ae_restrict_of_ae hGbounds] with p hp hbnd
    rw [hp]
    have hω : 0 ≤ latticeSymbol p := by
      unfold latticeSymbol
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _))
    exact (div_nonneg hcG.le hω).trans hbnd.1
  obtain ⟨H, hHm, hHi, hHe⟩ := covariance_exists_torus_density hG.1
  have hlocal := (TunedTori.Stmt.tunedFlow ht T).2
  have hcenter (m : ℕ) :=
    covariance_centered_limit_symbol (s := b ^ m) (ho.pow) hδ (hν m) hHm hHe
      (covariance_ae_alias_of_integrated (s := b ^ m) (A := A * T.critG m ^ 2) hδ (hν m) hG.1 hnonneg
        hHm hHi hHe fun ϑ hϑ hcut => by
          have hfin := (eventually_ge_atTop (max 1 m)).mono fun M hM =>
            he T M (le_max_left _ _ |>.trans hM) m (le_max_right _ _ |>.trans hM)
          have hsm : E * T.critG m ^ 2 < (2 * (36 / δ))⁻¹ :=
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hpos m).le (hle m) 2) hE.le).trans_lt hEs
          have hh := covariance_integrated_bound h1 h3 h4 h5 h6 T hb ho hratio.2.2.1
            hθ hg.1 hlocal m hδ (hν m) hsm hfin hG hnonneg ϑ hϑ hcut
          simpa only [A, mul_assoc] using hh)
  have hbound := covariance_momentum_induction h4 hb ho hC.le hA.le hK.le hg.1.le hKs
    (by dsimp only [C]; linarith) (fun m => (hpos m).le) hν hft.1 (hc T).2 hcenter
  filter_upwards [hbound, ae_positive_momentum] with p hp hpp hpzone
  rw [covariance_latticeSymbol_eq]
  exact hp hpzone hpp

end Phi44.Proofs
