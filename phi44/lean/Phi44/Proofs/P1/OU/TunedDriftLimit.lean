module

public import Phi44.Statements.S1314.Source
public import Phi44.Statements.S1314.Mobility
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S9.CriticalFlow
public import Phi44.Proofs.P1.OU.AnnularGrid
public import Phi44.Proofs.P1.OU.UniformSlowDrift
public import Phi44.Proofs.P1.OU.ResponseSector
import Phi44.Proofs.S1314.Analytic.Momentum
import Phi44.Proofs.S1314.Analytic.TorusForm
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Uniform slow drift on the tuned tori

The inner limit takes the volume to infinity at fixed observation scale,
using the lower cutoff of the Fourier annulus. The outer limit takes the
scale to infinity, where the stiffness approximation improves and the
mobility and nonlinear-response errors vanish with the coupling.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace Phi44.Proofs

/-- At fixed coupling and annulus, the drift bound in lines 4956–4958
is uniform over all coefficient families with bounded rescaled norm.
The small-momentum stiffness is the input from the static covariance. -/
public theorem ou_tuned_slow_drift_limit
    (hInf : InfiniteVolume.Stmt) (hMob : Mobility.Stmt) (hAll : ResponseAllMomenta.Stmt)
    (hComp : ResponseComparison.Stmt) (hFlow : CriticalFlow.Stmt)
    (hEx : ResponseFamily.ExistsUnique.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ (η ν : ℝ), 0 < η → 0 < ν → dynInverseMobility φ P = η⁻¹ →
        (∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ p, euclidNorm p < d →
          |symbolAtInfinity φ P p - ν * latticeSymbol p| ≤ ε * latticeSymbol p) →
      ∀ (a Q : ℝ), 0 < a → 0 ≤ Q → ∀ ε > (0 : ℝ), ∀ᶠ R in atTop,
      ∀ m : ℕ, a * R ∈ Icc (D.ell m) (D.ell (m + 1)) →
      ∀ (A : ∀ M, TorusSite (D.side M) → ℝ → ℝ)
        (Z : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → ℂ)
        (G : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        (∀ M, 1 ≤ M → ∀ j, IsResponseFamily (T.gibbs M) (wave j) (waveCoeff j)
          (A M j) (Z M j) (G M j)) →
      ∀ᶠ M in atTop, ∀ (J : Finset (TorusSite (D.side M))) (c : TorusSite (D.side M) → ℂ),
        (∀ j ∈ J, torusMomentumBZ j ∈ brillouinZone ∧
          euclidNorm (torusMomentumBZ j) ∈ Icc (a / R) (a * R)⁻¹) →
        R ^ 2 * ∑ j ∈ J, ‖c j‖ ^ 2 ≤ Q ^ 2 →
        let s := a * R
        let μ := T.gibbs M
        let α := fun j => responseCoeff μ (wave j) (Z M j s)
        let n := fun j => (sqNorm μ (wave j)).toReal
        let W := fun j => nonlinearResponse μ (wave j) (Z M j s)
        let gen := fun j z => -((n j)⁻¹ : ℝ) * wave j z + ((s ^ 2)⁻¹ : ℝ) * W j z
        lpNorm (fun z => ∑ j ∈ J, c j * (((R ^ 2 : ℝ) : ℂ) * gen j z / (α j : ℂ) +
          ((η * ν * (R * euclidNorm (torusMomentumBZ j)) ^ 2 : ℝ) : ℂ) * wave j z)) 2 μ ≤ ε := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    MobilityAux.tunedEventually_three_le_b (MobilityAux.tunedEventually_and hInf.1
      (MobilityAux.tunedEventually_and hMob.1 (MobilityAux.tunedEventually_and hAll
        (MobilityAux.tunedEventually_and hComp hFlow)))))
  intro D hData
  obtain ⟨hb, hInf, ⟨Cmob, hCmob, hMob⟩, ⟨Cw, hCw, hAll⟩, ⟨_, _, hComp⟩, _, _, _, _, hFlow⟩ := hData
  filter_upwards [hInf, hMob, hAll, hComp, hFlow, self_mem_nhdsWithin] with g hInf hMob hAll hComp hFlow hg
  have hg₀ : 0 < g := hg
  intro T Ω _ P _ ξ φ hφ η ν hη hν hInv hStiff a Q ha hQ ε hε
  let κ := ν / 2
  let C := (1 + η * ν) / a / Real.sqrt κ + a⁻¹
  have hκ : 0 < κ := half_pos hν
  have hC : 0 < C := add_pos_of_nonneg_of_pos (by positivity) (inv_pos.mpr ha)
  let δ := min κ (ε / (C * (Q + 1)))
  have hδ : 0 < δ := lt_min hκ (div_pos hε (mul_pos hC (by positivity)))
  have hδε : δ * (C * Q) ≤ ε := calc
    _ ≤ δ * (C * (Q + 1)) := by gcongr; exact le_add_of_nonneg_right zero_le_one
    _ ≤ ε := (le_div_iff₀ (mul_pos hC (by positivity))).mp (min_le_right _ _)
  obtain ⟨d, hd, hSym⟩ := ou_relative_continuum_symbol _ hν hStiff (δ / 2) (half_pos hδ)
  obtain ⟨_, _, _, _, _, hSummable, _, _⟩ := hFlow.2 T
  have hCoupling : Tendsto (fun m => |T.critG m|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hSummable.tendsto_atTop_zero)
  let τ := min (δ / (2 * Cmob)) (δ / Cw)
  have hτ : 0 < τ := lt_min (div_pos hδ (by positivity)) (div_pos hδ hCw)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hCoupling.eventually_lt_const hτ)
  have hℓ : Monotone D.ell := pow_right_mono₀ (by exact_mod_cast (show 1 ≤ D.b by omega))
  let R₀ := max 1 (max (D.ell N / a) (d⁻¹ / a))
  filter_upwards [eventually_gt_atTop R₀] with R hR m hm A Z G hResp
  have hR₁ : 1 < R := (le_max_left _ _).trans_lt hR
  have hRpos : 0 < R := zero_lt_one.trans hR₁
  let s := a * R
  have hs : 0 < s := mul_pos ha hRpos
  have hlarge : D.ell N < s := by
    have hh := (div_lt_iff₀ ha).mp (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hR)
    simpa only [s, mul_comm a] using hh
  have hSmall : s⁻¹ < d := by
    have hh := (div_lt_iff₀ ha).mp (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hR)
    exact (inv_lt_comm₀ hs hd).2 (by simpa only [s, mul_comm a] using hh)
  have hNm : N ≤ m := by
    by_contra! h
    exact hlarge.not_ge (hm.2.trans (hℓ h))
  have hgMob : Cmob * T.critG m ≤ δ / 2 := by
    have hgm := (le_abs_self (T.critG m)).trans ((hN m hNm).le.trans (min_le_left _ _))
    apply le_of_mul_le_mul_right ?_ (by norm_num : (0 : ℝ) < 2)
    have hδ' := (le_div_iff₀ (mul_pos (by norm_num) hCmob)).mp hgm
    linarith only [show T.critG m * (2 * Cmob) = Cmob * T.critG m * 2 by ring, hδ']
  have hgW : |T.critG m| < δ / Cw := (hN m hNm).trans_le (min_le_right _ _)
  let S := brillouinZone ∩ euclidNorm ⁻¹' Icc (a / R) s⁻¹
  have hClosed : IsClosed (euclidNorm ⁻¹' Icc (a / R) s⁻¹) :=
    isClosed_Icc.preimage (by unfold euclidNorm; fun_prop)
  have hS : IsCompact S := isCompact_Icc.inter_right hClosed
  have hSB : S ⊆ brillouinZone := inter_subset_left
  let n (M : ℕ) (j : TorusSite (D.side M)) := (sqNorm (T.gibbs M) (wave j)).toReal
  let α (M : ℕ) (j : TorusSite (D.side M)) := responseCoeff (T.gibbs M) (wave j) (Z M j s)
  have hI := hInf T Ω P ξ φ hφ
  have hM := (hMob T Ω P ξ φ hφ).2.2
  have hVol := ou_band_limit_transfer D.side (tendsto_tunedSide_atTop D (by omega))
    hS hSB (ν := ν) (ζ := η⁻¹) (div_pos ha hRpos) hδ (fun p hp => hp.2.1)
    (symbolAtInfinity φ P) (alphaSymbol φ P s) hI.2.2.2.2.1.continuousOn
    (hI.2.2.2.1 s hs).2.1.continuousOn (fun M j => (n M j)⁻¹) α
    (fun p hp j hj => by
      have hh := hI.1 p hp.1 j hj s hs
      exact ⟨hh.2.1, (hh.2.2 (fun M => A M (j M)) (fun M => Z M (j M))
        (fun M => G M (j M)) (fun M hM => hResp M hM (j M))).1⟩)
    (fun p hp => hSym p (hp.2.2.trans_lt hSmall))
    (fun p hp => by
      rw [← hInv]
      apply (hM m s hm p ?_).trans hgMob
      rw [← inv_pow]
      exact (ou_latticeSymbol_le_euclid_sq p).trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hp.2.2 2))
  obtain ⟨M₀, hAll⟩ := hAll T m
  have hCoupM := ((T.tendsto_coup m).abs).eventually_lt_const hgW
  filter_upwards [hVol, hCoupM, eventually_ge_atTop (max 1 M₀)] with M hVol hCoupM hM J c hJ hc
  have hM₁ : 1 ≤ M := (le_max_left _ _).trans hM
  have hM₀ : M₀ ≤ M := (le_max_right _ _).trans hM
  let p := fun j : TorusSite (D.side M) => euclidNorm (torusMomentumBZ j)
  have hh := ou_uniform_slow_drift_le (T.lam M) g J p (fun j => Z M j s)
    hRpos ha hη hν hκ hδ.le hδ.le hQ
    (fun x => by
      have he : torusShiftField x = fun (φ : TorusField (D.side M)) y => φ (y + -x) := by
        funext φ y
        change φ (y - x) = _
        rw [sub_eq_add_neg]
      rw [he]
      exact (measurePreserving_torusGibbs_shift (T.lam M) g (-x)).map_eq)
    (fun j _ => ⟨(hEx (D.side M) (T.lam M) g hg₀ j).1, (hResp M hM₁ j s hs).2.1.1⟩)
    (fun j _ => ⟨ou_wave_in_sector _ j, ou_response_in_sector hEx (T.lam M) g hg₀ j
      (A M j) (Z M j) (G M j) (hResp M hM₁ j) hs⟩)
    (fun j hj => by
      obtain ⟨hSym, hα⟩ := hVol j (hJ j hj)
      have hP₀ : 0 < p j := (div_pos ha hRpos).trans_le (hJ j hj).2.1
      have hB := mul_le_mul_of_nonneg_right (hJ j hj).2.2 hRpos.le
      have hEq : s⁻¹ * R = a⁻¹ := by dsimp [s]; field_simp [ha.ne', hRpos.ne']
      rw [hEq, mul_comm (p j)] at hB
      have hLow : κ * p j ^ 2 ≤ (n M j)⁻¹ := by
        have h₁ := (neg_le_abs ((n M j)⁻¹ - ν * p j ^ 2)).trans hSym
        have h₂ := mul_le_mul_of_nonneg_right (min_le_left κ (ε / (C * (Q + 1)))) (sq_nonneg (p j))
        dsimp only [κ] at h₂ ⊢
        linarith only [h₁, h₂]
      have hcomp := hComp T M hM₁ j (A M j) (Z M j) (G M j) (hResp M hM₁ j) s s hs le_rfl
      have hWall := hAll M hM₀ hM₁ j (A M j) (Z M j) (G M j) (hResp M hM₁ j) s hm
      have hrate : Cw * |T.coup M m| ≤ δ := by
        have := (le_div_iff₀ hCw).mp hCoupM.le
        simpa only [mul_comm] using this
      have hsq : (Cw * T.coup M m * s) ^ 2 ≤ (δ * s) ^ 2 := by
        apply sq_le_sq.mpr
        rw [abs_mul, abs_mul, abs_of_pos hCw, abs_of_pos hs, abs_of_pos (mul_pos hδ hs)]
        exact mul_le_mul_of_nonneg_right hrate hs.le
      exact ⟨hP₀, hB, hcomp.2.2.2.2.2.1, hLow, hSym, hα, hWall.trans (ENNReal.ofReal_le_ofReal hsq)⟩)
    c hc
  refine hh.trans ?_
  calc
    _ = δ * (C * Q) := by dsimp [C]; ring
    _ ≤ ε := hδε

end Phi44.Proofs
