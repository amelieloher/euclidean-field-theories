module

public import Phi44.Statements.S1314.InfVol
public import Phi44.Statements.S12.ResponseComparison
public import Phi44.Statements.S12.ResponseIdentities
public import Phi44.Proofs.P1.OU.SampledFixedGradient
import Phi44.Proofs.P1.OU.ResponseRatio
import Phi44.Proofs.P1.OU.UniformMomentumLimit
import Phi44.Proofs.S1011.Cov.MomentumGeometry
import Phi44.Proofs.S1314.Analytic.Momentum
import Phi44.Proofs.S1314.Analytic.Periodic
import Phi44.Proofs.S1314.Mobility.Eventually

/-!
# Fixed-radius gradient replacement on tuned tori

Use the infinite-volume inverse variance at the supported momenta to
bound the response ratio in line 4971. The volume tolerance is chosen
after R, of order R⁻².
-/

open Filter MeasureTheory Set Topology

namespace Phi44.Proofs

private theorem ou_torus_symbol_lattice {L : ℕ} [NeZero L] (j : TorusSite L) :
    omegaSymbol (torusMomentum j) = latticeSymbol (torusMomentumBZ j) := by
  have hcos (k : Fin 4) :
      Real.cos (torusMomentumBZ j k) = Real.cos (torusMomentum j k) := by
    simpa only [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re] using
      congrArg Complex.re (exp_I_torusMomentumBZ_eq j k)
  simp only [omegaSymbol, latticeSymbol, hcos, Finset.mul_sum]

private theorem ou_lattice_symbol_nonneg (p : Fin 4 → ℝ) : 0 ≤ latticeSymbol p := by
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => sub_nonneg.mpr (Real.cos_le_one _))

/-- The selected fixed-radius gradient is arbitrarily close in rescaled
L² to the actual periodized Schwartz weights times the zero-mode
corrector. The estimate is uniform over bounded coefficient energies. -/
public theorem ou_tuned_sampled_fixed_gradient_limit
    (hInf : InfiniteVolume.Stmt) (hComp : ResponseComparison.Stmt)
    (hId : ResponseIdentities.Stmt) (hP : TorusPoissonSummation.Stmt)
    (hB : TorusSectorResponseBridge.Stmt) :
    TunedSetup.Eventually fun D => ∀ᶠ g in 𝓝[>] (0 : ℝ),
      ∀ (T : TunedFlow D g) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ξ : (ℝ × Site → ℝ) → Ω → ℝ) (φ : ℝ → Ω → Field), IsCriticalLangevin g ξ φ P →
      ∀ (ν : ℝ), 0 < ν →
        (∀ ε > (0 : ℝ), ∃ d > (0 : ℝ), ∀ p, euclidNorm p < d →
          |symbolAtInfinity φ P p - ν * latticeSymbol p| ≤ ε * latticeSymbol p) →
      ∀ (r B Q : ℝ), 0 < r → 0 < B → 0 ≤ Q → ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ (A : ∀ M, TorusSite (D.side M) → ℝ → ℝ)
        (Z : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → ℂ)
        (G : ∀ M, TorusSite (D.side M) → ℝ → TorusField (D.side M) → TorusSite (D.side M) → ℂ),
        (∀ M, 1 ≤ M → ∀ j, IsResponseFamily (T.gibbs M) (wave j) (waveCoeff j)
          (A M j) (Z M j) (G M j)) →
      ∀ᶠ M in atTop, ∀ (h : SchwartzTestFn)
        (u : TorusSite (D.side M) → TorusField (D.side M) → TorusSite (D.side M) → ℂ)
        (U : TorusSite (D.side M) → TorusSite (D.side M) → TorusField (D.side M) →
          TorusSite (D.side M) → ℂ),
      (∀ j, IsHResolvent (T.gibbs M) (T.lam M) g r
        (fun _ x => Complex.exp (wavePhase j x * Complex.I)) (u j) (U j)) →
      (∀ p, ouAngularFourier h p ≠ 0 → euclidNorm p ≤ B) →
      let μ := T.gibbs M
      let c := fun j : TorusSite (D.side M) => (((D.side M : ℂ) ^ 2)⁻¹ * (R : ℂ)) *
        ouAngularFourier h (R • torusMomentumBZ j)
      R ^ 2 * ∑ j, ‖c j‖ ^ 2 ≤ Q ^ 2 →
      let α := fun j => responseCoeff μ (wave j) (Z M j r)
      let w := fun z : Site => ((R⁻¹ ^ 2 * h (R⁻¹ • WithLp.toLp 2 (fun k => (z k : ℝ))) : ℝ) : ℂ)
      (∫ ψ, ∑ x, ‖(R : ℂ) * (∑ j, c j * (G M j r ψ x / (α j : ℂ))) -
        ouFold (toTorusSite (D.side M)) w x * torusShift (D.side M) x (fun y => u 0 y 0) ψ‖ ^ 2 ∂μ) ≤ ε := by
  refine MobilityAux.tunedEventually_mono ?_ (MobilityAux.tunedEventually_and
    MobilityAux.tunedEventually_three_le_b (MobilityAux.tunedEventually_and hInf.1 hComp))
  intro D ⟨hb, hInf, _, _, hComp⟩
  filter_upwards [hInf, hComp, self_mem_nhdsWithin] with g hInf hComp hg
  have hg₀ : 0 < g := hg
  intro T Ω _ P _ ξ φ hφ ν hν hStiff r B Q hr hBpos hQ ε hε
  obtain ⟨d, hd, hSt⟩ := hStiff 1 zero_lt_one
  let C := (ν + 1) * r ^ 2 * (B ^ 2 + 1)
  let E (R : ℝ) := C * R⁻¹ ^ 2
  let K (R : ℝ) := (1 + E R) * (8 * r ^ 2 * (B * R⁻¹)) + E R
  have hInv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa [E] using (hInv.pow 2).const_mul C
  have hK : Tendsto K atTop (𝓝 0) := by
    simpa [K] using (((hE.const_add 1).mul ((hInv.const_mul B).const_mul (8 * r ^ 2))).add hE)
  have hErr : ∀ᶠ R in atTop, K R ^ 2 * Q ^ 2 < ε := by
    have hh : Tendsto (fun R => K R ^ 2 * Q ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using (hK.pow 2).mul_const (Q ^ 2)
    exact hh.eventually_lt_const hε
  filter_upwards [hErr, eventually_gt_atTop (max 1 (max (B / Real.pi) (B / d)))] with R hErr hR A Z G hResp
  have hRp : 0 < R := zero_lt_one.trans ((le_max_left _ _).trans_lt hR)
  have hband : B < Real.pi * R := by
    rw [mul_comm]
    exact (div_lt_iff₀ Real.pi_pos).mp (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hR)
  have hsmall : B * R⁻¹ < d := by
    rw [← div_eq_mul_inv]
    apply (div_lt_iff₀ hRp).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hd).mp (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hR)
  let S := brillouinZone ∩ {p | euclidNorm p ≤ B * R⁻¹}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le (by unfold euclidNorm; fun_prop) continuous_const)
  let n (M : ℕ) (j : TorusSite (D.side M)) := ((sqNorm (T.gibbs M) (wave j)).toReal)⁻¹
  have hI := hInf T Ω P ξ φ hφ
  have hvol := ou_uniform_momentum_limit D.side (tendsto_tunedSide_atTop D (by omega)) hS inter_subset_left
    n (symbolAtInfinity φ P) hI.2.2.2.2.1.continuousOn
    (fun p hp j hj => (hI.1 p hp.1 j hj r hr).2.1) (show 0 < R⁻¹ ^ 2 by positivity)
  filter_upwards [hvol, eventually_ge_atTop (1 : ℕ)] with M hvol hM h u U hu hSupport
  let c := fun j : TorusSite (D.side M) => (((D.side M : ℂ) ^ 2)⁻¹ * (R : ℂ)) *
    ouAngularFourier h (R • torusMomentumBZ j)
  let J := Finset.univ.filter fun j => c j ≠ 0
  have hzero (j : TorusSite (D.side M)) (hj : j ∉ J) : c j = 0 := by simpa [J] using hj
  have hjS (j : TorusSite (D.side M)) (hj : j ∈ J) : torusMomentumBZ j ∈ S := by
    have hc : c j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hb' := hSupport _ (right_ne_zero_of_mul hc)
    rw [covariance_euclidNorm_smul, abs_of_pos hRp] at hb'
    change torusMomentumBZ j ∈ brillouinZone ∧ euclidNorm (torusMomentumBZ j) ≤ B * R⁻¹
    rw [← div_eq_mul_inv]
    exact ⟨by
      constructor <;> intro k <;>
      have hh := (j k).valMinAbs_mem_Ioc
      · exact by
          have hl : -(D.side M : ℝ) ≤ ((j k).valMinAbs : ℝ) * 2 := by exact_mod_cast hh.1.le
          rw [torusMomentumBZ, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))]
          nlinarith only [mul_le_mul_of_nonneg_right hl Real.pi_pos.le]
      · exact by
          have hl : ((j k).valMinAbs : ℝ) * 2 ≤ (D.side M : ℝ) := by exact_mod_cast hh.2
          rw [torusMomentumBZ, div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _))]
          nlinarith only [mul_le_mul_of_nonneg_right hl Real.pi_pos.le],
      (le_div_iff₀ hRp).mpr (by simpa only [mul_comm] using hb')⟩
  intro _ _ hc
  change R ^ 2 * ∑ j, ‖c j‖ ^ 2 ≤ Q ^ 2 at hc
  have hratio (j : TorusSite (D.side M)) (hj : j ∈ J) :
      |r ^ 2 * A M j r / responseCoeff (T.gibbs M) (wave j) (Z M j r) - 1| ≤ E R := by
    let p := torusMomentumBZ j
    have hp := hjS j hj
    have hω := ou_lattice_symbol_nonneg p
    have ha := ((hComp T M hM j (A M j) (Z M j) (G M j) (hResp M hM j) r r hr le_rfl)).2.2.2.2.2.1
    have hsym := hSt p (hp.2.trans_lt hsmall)
    have hV := (hvol j hp).le
    have hs4 : n M j ≤ (ν + 1) * (omegaSymbol (torusMomentum j) + R⁻¹ ^ 2) := by
      rw [ou_torus_symbol_lattice]
      change _ ≤ (ν + 1) * (latticeSymbol p + R⁻¹ ^ 2)
      linarith only [(le_abs_self _).trans hsym, (le_abs_self _).trans hV,
        mul_nonneg hν.le (sq_nonneg R⁻¹)]
    refine (ou_response_ratio_sub_one_le hId (T.lam M) g hg₀ j (A M j) (Z M j) (G M j)
      (hResp M hM j) hr ha hs4 (by positivity)).trans ?_
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hjS j hj).2 2
    change momNorm j ^ 2 ≤ (B * R⁻¹) ^ 2 at hsq
    calc
      _ ≤ (ν + 1) * r ^ 2 * ((B * R⁻¹) ^ 2 + R⁻¹ ^ 2) := by gcongr
      _ = E R := by simp only [E, C]; ring
  have hBound := ou_sampled_fixed_gradient_error hP hB h hRp hband hSupport (T.lam M) g r hg₀ hr
    (fun j => A M j r) (fun j => Z M j r) (fun j => G M j r) u U
    (fun j => hResp M hM j r hr) hu J (fun _ => E R) hratio hzero
  have hJsum : ∑ j ∈ J, ‖c j‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 :=
    Finset.sum_subset (Finset.subset_univ J) fun j _ hj => by simp [hzero j hj]
  have hJgrad (ψ : TorusField (D.side M)) (x : TorusSite (D.side M)) :
      (∑ j ∈ J, c j * (G M j r ψ x / (responseCoeff (T.gibbs M) (wave j) (Z M j r) : ℂ))) =
        ∑ j, c j * (G M j r ψ x / (responseCoeff (T.gibbs M) (wave j) (Z M j r) : ℂ)) :=
    Finset.sum_subset (Finset.subset_univ J) fun j _ hj => by simp [hzero j hj]
  let w := fun z : Site => ((R⁻¹ ^ 2 * h (R⁻¹ • WithLp.toLp 2 (fun k => (z k : ℝ))) : ℝ) : ℂ)
  change (∫ ψ, ∑ x, ‖(R : ℂ) * (∑ j ∈ J,
    c j * (G M j r ψ x / (responseCoeff (T.gibbs M) (wave j) (Z M j r) : ℂ))) -
      ouFold (toTorusSite (D.side M)) w x * torusShift (D.side M) x (fun y => u 0 y 0) ψ‖ ^ 2 ∂T.gibbs M) ≤
    R ^ 2 * ∑ j ∈ J, ‖c j‖ ^ 2 * ((1 + E R) * (8 * r ^ 2 * momNorm j) + E R) ^ 2 at hBound
  simp_rw [hJgrad] at hBound
  have hLe (j : TorusSite (D.side M)) (hj : j ∈ J) :
      ‖c j‖ ^ 2 * ((1 + E R) * (8 * r ^ 2 * momNorm j) + E R) ^ 2 ≤ ‖c j‖ ^ 2 * K R ^ 2 := by
    have hE₀ : 0 ≤ E R := by dsimp [E, C]; positivity
    have hnorm : momNorm j ≤ B * R⁻¹ := (hjS j hj).2
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply pow_le_pow_left₀ (by dsimp [momNorm]; positivity) _ 2
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hnorm (by positivity)) (by positivity)) le_rfl
  refine hBound.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum hLe) (sq_nonneg R)).trans ?_)
  rw [← Finset.sum_mul, hJsum, show ∀ y : ℝ, R ^ 2 * (y * K R ^ 2) = K R ^ 2 * (R ^ 2 * y) by intros; ring]
  exact (mul_le_mul_of_nonneg_left hc (sq_nonneg (K R))).trans hErr.le

end Phi44.Proofs
