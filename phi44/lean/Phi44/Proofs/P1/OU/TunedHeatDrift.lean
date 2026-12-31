module

public import Phi44.Proofs.P1.OU.SampledAnnulus
public import Phi44.Proofs.P1.OU.SmoothHeatDrift
public import Phi44.Proofs.P1.OU.TunedDriftLimit
public import Phi44.Proofs.P1.OU.TunedSlowApproximation
import Phi44.Proofs.S1314.Analytic.Momentum
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Uniform drift cancellation on the tuned tori

The two estimates from Step 2 apply to the backward heat profile and
its time derivative, uniformly over all observation intervals.
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Phi44.Proofs

private theorem ou_tuned_heat_drift_even : TunedSetup.Eventually (fun D => Even D.Q) := by
  refine Eventually.of_forall fun _ => Eventually.of_forall fun _ _ _ =>
    Eventually.of_forall fun _ _ _ h => Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
  exact h.2.2.1

/-- On every heat slab the rescaled generator and time derivative of
the smooth normalized response sum cancel in Gibbs L² in the
volume-then-scale limit. -/
public theorem ou_tuned_heat_drift_limit
    (hInf : InfiniteVolume.Stmt) (hMob : Mobility.Stmt) (hAll : ResponseAllMomenta.Stmt)
    (hComp : ResponseComparison.Stmt) (hFlow : CriticalFlow.Stmt)
    (hEx : ResponseFamily.ExistsUnique.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ (η ν : ℝ), 0 < η → 0 < ν → dynInverseMobility φ P = η⁻¹ →
        (∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ p, euclidNorm p < d →
          |symbolAtInfinity φ P p - ν * latticeSymbol p| ≤ ε * latticeSymbol p) →
      ∀ (a : ℝ), 0 < a → ∀ (K : ℕ) (t : ℕ → ℝ), Monotone t →
      ∀ (f : ℕ → SchwartzTestFn),
      (∀ j ∈ Finset.range K, ∀ q, ouAngularFourier (f j) q ≠ 0 → euclidNorm q ∈ Icc a a⁻¹) →
      ∀ (m : ℝ → ℕ), (∀ᶠ R in atTop, a * R ∈ Icc (D.ell (m R)) (D.ell (m R + 1))) →
      ∀ (A : ∀ M, TorusSite (D.side M) → ℝ → ℝ)
        (Z : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → ℂ)
        (G : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        (∀ M, 1 ≤ M → ∀ j, IsResponseFamily (T.gibbs M) (wave j) (waveCoeff j)
          (A M j) (Z M j) (G M j)) →
      ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ᶠ M in atTop,
        let μ := T.gibbs M
        let H := gibbsEnergy (D.side M) (T.lam M) g
        let α := fun j => responseCoeff μ (wave j) (Z M j (a * R))
        let n := fun j => (sqNorm μ (wave j)).toReal
        let W := fun j => nonlinearResponse μ (wave j) (Z M j (a * R))
        let d := fun j => η * ν * (R * euclidNorm (torusMomentumBZ j)) ^ 2
        let c := fun j => ouSampledCoeff (L := D.side M) (f j) R
        ∀ (F : TorusSite (D.side M) → TorusField (D.side M) → ℂ),
          (∀ j, ContDiff ℝ ∞ (F j)) →
          (∀ j, F j =ᵐ[μ] fun z => Z M j (a * R) z / (α j : ℂ)) →
          (∀ j, generator H (F j) =ᵐ[μ] fun z =>
            (-(n j)⁻¹ * wave j z + ((a * R) ^ 2)⁻¹ * W j z) / (α j : ℂ)) →
        ∀ k s, s ≤ t (k + 1) →
          let S := ouTorusHeatObservable Finset.univ K t d c F k
          let drift := fun z => deriv (fun u => S (u, z)) s +
            ((R ^ 2 : ℝ) : ℂ) * generator H (fun y => S (s, y)) z
          MemLp drift 2 μ ∧ lpNorm drift 2 μ ≤ ε := by
  have hDrift := ou_tuned_slow_drift_limit hInf hMob hAll hComp hFlow hEx
  have hResponse := ou_tuned_slow_response_limit hAll hComp hFlow hEx
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    MobilityAux.tunedEventually_three_le_b
      (MobilityAux.tunedEventually_and ou_tuned_heat_drift_even
        (MobilityAux.tunedEventually_and hDrift hResponse)))
  intro D ⟨hb, hEven, hDrift, hResponse⟩
  filter_upwards [hDrift, hResponse, self_mem_nhdsWithin] with g hDrift hResponse hg
  have hg₀ : 0 < g := hg
  intro T Ω _ P _ ξ φ hφ η ν hη hν hInv hStiff a ha K t ht f hSupport m hm A Z G hResp ε hε
  let Qsq := (K : ℝ) * ∑ j ∈ Finset.range K, ((∫ x, f j x ^ 2) + 1)
  have hQsq : 0 ≤ Qsq := mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun j _ => add_nonneg (integral_nonneg fun _ => sq_nonneg _) zero_le_one)
  let Q := Real.sqrt Qsq
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  let dmax := η * ν * (a⁻¹) ^ 2
  have hdmax : 0 ≤ dmax := by dsimp [dmax]; positivity
  have h₁ := hDrift T Ω P ξ φ hφ η ν hη hν hInv hStiff a Q ha hQ (ε / 2) (half_pos hε)
  have h₂ := hResponse T a (dmax * Q) ha (mul_nonneg hdmax hQ) (ε / 2) (half_pos hε)
  filter_upwards [h₁, h₂, hm, eventually_gt_atTop (max 0 (a⁻¹ / Real.pi))] with R h₁ h₂ hm hR
  have hR₀ := (le_max_left _ _).trans_lt hR
  have hBand : a⁻¹ < Real.pi * R := by
    exact ((div_lt_iff₀ Real.pi_pos).mp ((le_max_right _ _).trans_lt hR)).trans_eq (mul_comm _ _)
  have hs : 0 < a * R := mul_pos ha hR₀
  have hSide := tendsto_natCast_atTop_iff.mp (tendsto_tunedSide_atTop D (by omega))
  have hBd := ou_sampled_heat_budget f K hR₀ hBand
    (fun j hj q hq => (hSupport j hj q hq).2) hSide
    (fun M => by change Even (D.Q * D.b ^ (M - 0)); exact hEven.mul_right _) t ht
  filter_upwards [h₁ (m R) hm A Z G hResp, h₂ (m R) hm A Z G hResp, hBd,
    eventually_ge_atTop (1 : ℕ)] with M h₁ h₂ hBd hM
  intro μ H α n W d c F hF hFern hGen k s hTime S drift
  classical
  let J := (Finset.univ : Finset (TorusSite (D.side M))).filter fun j =>
    torusMomentumBZ j ∈ brillouinZone ∧ euclidNorm (torusMomentumBZ j) ∈ Icc (a / R) (a * R)⁻¹
  have hJ (j : TorusSite (D.side M)) (hj : j ∈ J) := (Finset.mem_filter.mp hj).2
  have hzero (i : TorusSite (D.side M)) (hi : i ∉ J) (j : ℕ) (hj : j ∈ Finset.range K) : c j i = 0 := by
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ou_sampled_annular_support (f j) hR₀ (hSupport j hj) hn⟩)
  have hEq : S = ouTorusHeatObservable J K t d c F k := by
    funext p
    unfold S ouTorusHeatObservable
    symm
    refine Finset.sum_subset (Finset.subset_univ J) fun i _ hi => ?_
    have he : ouHeatPiece t K (d i) (fun j => c j i) k p.1 = 0 :=
      Finset.sum_eq_zero fun j hj => by simp only [hzero i hi j (Finset.mem_filter.mp hj).1, smul_zero]
    rw [he, zero_mul]
  let e := fun i => ouHeatPiece t K (d i) (fun j => c j i) k s
  have hD (i : TorusSite (D.side M)) (hi : i ∈ J) : d i ∈ Icc 0 dmax := by
    have hh := (mul_le_mul_of_nonneg_left (hJ i hi).2.2 hR₀.le)
    rw [mul_inv, ← mul_assoc, mul_comm R a⁻¹, mul_assoc, mul_inv_cancel₀ hR₀.ne', mul_one] at hh
    exact ⟨by dsimp [d]; positivity,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold euclidNorm; positivity) hh 2)
        (mul_nonneg hη.le hν.le)⟩
  have hQ' : R ^ 2 * ∑ i ∈ J, ‖e i‖ ^ 2 ≤ Q ^ 2 :=
    (hBd J d (fun i hi => (hD i hi).1) k s hTime).trans_eq (Real.sq_sqrt hQsq).symm
  have hQ'' := ou_heat_derivative_budget J R d e hD hQ'
  let U := fun j z => Z M j (a * R) z / (α j : ℂ)
  let V := fun j z => (-(n j)⁻¹ * wave j z + ((a * R) ^ 2)⁻¹ * W j z) / (α j : ℂ)
  have hWave (j : TorusSite (D.side M)) : MemLp (wave j) 2 μ := (hEx _ (T.lam M) g hg₀ j).1
  have hZ (j : TorusSite (D.side M)) : MemLp (Z M j (a * R)) 2 μ := (hResp M hM j _ hs).2.1.1
  have hU (j : TorusSite (D.side M)) : MemLp (U j) 2 μ := by
    simpa only [U, div_eq_mul_inv] using (hZ j).mul_const (α j : ℂ)⁻¹
  have hV (j : TorusSite (D.side M)) : MemLp (V j) 2 μ := by
    have hW : MemLp (W j) 2 μ := (hZ j).sub ((hWave j).const_mul (α j : ℂ))
    have hW' := hW.const_mul (((((a * R) ^ 2)⁻¹ : ℝ) : ℂ))
    have hWave' := (hWave j).const_mul (((-(n j)⁻¹ : ℝ) : ℂ))
    exact ((hWave'.add hW').mul_const (α j : ℂ)⁻¹).ae_eq
      (Eventually.of_forall fun z => by simp only [V, Pi.add_apply, div_eq_mul_inv,
        Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_pow])
  have hh := ou_smooth_heat_drift_le μ H R J K t d c F U V (fun j _ => hF j)
    (fun j _ => hFern j) (fun j _ => hGen j) (fun j _ => hU j) (fun j _ => hV j) (fun j _ => hWave j) k s
  have hh₁ := h₁ J e hJ hQ'
  have hh₂ := h₂ J (fun j => (d j : ℂ) * e j) hQ''
  dsimp only at hh hh₁ hh₂
  have hE₁ :
      lpNorm (fun z => ∑ j ∈ J, e j * (((R ^ 2 : ℝ) : ℂ) * V j z + (d j : ℂ) * wave j z)) 2 μ ≤ ε / 2 := by
    simpa only [V, μ, W, α, n, d, div_eq_mul_inv, mul_assoc, Complex.ofReal_neg,
      Complex.ofReal_inv, Complex.ofReal_pow] using hh₁
  have hE₂ : lpNorm (fun z => (∑ j ∈ J, ((d j : ℂ) * e j) * U j z) -
      ∑ j ∈ J, ((d j : ℂ) * e j) * wave j z) 2 μ ≤ ε / 2 := by
    simpa only [U, μ, α, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh₂
  unfold drift
  rw [hEq]
  exact ⟨hh.1, hh.2.trans ((add_le_add hE₁ hE₂).trans_eq (add_halves ε))⟩

end Phi44.Proofs
