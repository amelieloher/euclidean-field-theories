module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Statements.S18A.BlockStatements
import Phi44Eps.Proofs.S18A.Frozen.Main
import Phi44Eps.Proofs.S18A.Stationary.Setting

/-!
# The static correlation becomes stationary

Paper `paper/phi44eps.tex`, Proposition 18.2 (`p.exist.limit`, line 7728) and its proof (lines 7737–7820), from the uniqueness of the fixed point (Theorem 10.3).

* `frozenCorrStationary_of`: Steps 2 to 4. The numbers `r^{3-α} 𝔼[f(h^{(0)}) f(h^{(j)})]` converge along `crit ε`, that is, for all couplings to the same limit, and the limit for `j = 0` is positive.
* `staticCorrStationary_of`: the end of the proof (line 7814). By Step 1 the static correlation is close to a combination of finitely many quotients of these numbers, with an error that is uniform along `crit ε`.
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal Topology Matrix

namespace Phi44Eps.Proofs

namespace FrozenLimit

open FrozenDrift

/-- The recursion is linear in the observable. -/
private theorem step_iterate_mul {X : Type} [Fintype X] [DecidableEq X] (M : (X → ℝ) → X → ℝ) (S : Matrix X X ℝ) (σ c : ℝ) (F : (X → ℝ) → ℝ) (j : ℕ) :
    (step M S σ)^[j] (fun h => c * F h) = fun h => c * (step M S σ)^[j] F h := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext h
    simp only [step]
    exact integral_const_mul _ _

/-- The correlation of the observable in natural units. -/
private theorem corr_eq (ε K σ : ℝ) (i : Data) (hr : 0 < i.2.1) (j : ℕ) :
    ∫ h, obs ε (Real.exp K) i h * (step (drift ε (Real.exp K) i) (win ε (Real.exp K) i) σ)^[j] (obs ε (Real.exp K) i) h ∂obsLaw ε (Real.exp K) i =
      i.2.1 ^ (3 - alphaExp ε) * frozenCorr i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * Real.exp K) σ j := by
  have hρ := rho_pos ε hr
  have ha : 0 < i.2.1 ^ alphaExp ε := Real.rpow_pos_of_pos hr _
  have e1 : i.2.1 ^ 3 / rho ε i.2.1 * (i.2.1 ^ 3 / rho ε i.2.1) = i.2.1 ^ (3 - alphaExp ε) := by
    rw [div_mul_div_comm, rho_mul_self ε hr, Real.rpow_sub hr, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have e2 : obs ε (Real.exp K) i = fun h => i.2.1 ^ 3 / rho ε i.2.1 * farPrediction i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * Real.exp K) h := rfl
  rw [e2, step_iterate_mul, ← e1, frozenCorr, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  have e3 : frozenStep i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * Real.exp K) σ = step (drift ε (Real.exp K) i) (win ε (Real.exp K) i) σ := rfl
  dsimp only
  rw [e3]
  ring

/-- **The correlations converge along `crit ε`.** -/
private theorem exists_tendsto_frozenCorr (h : FixedPointUniqueness.partFunctional.Stmt) : ∃ Kmin εstar : ℝ, 0 < Kmin ∧ 0 < εstar ∧ ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ K σ : ℝ, Kmin ≤ K → 0 < σ → σ ≤ 1 →
    ∃ ρ : ℕ → ℝ, 0 < ρ 0 ∧ ∀ j, Tendsto (fun i : Data => i.2.1 ^ (3 - alphaExp ε) * frozenCorr i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * Real.exp K) σ j) (crit ε) (𝓝 (ρ j)) := by
  obtain ⟨K₀, hset⟩ := exists_setting
  obtain ⟨Cc, hCc, hcorr⟩ := exists_corr K₀
  obtain ⟨C₁, hC₁, gb₀, hgb₀, hlow⟩ := exists_lower K₀
  obtain ⟨ε₀, hε₀, hW⟩ := tendsto_logLaplace h
  have hgb : 0 < min gb₀ 1 := lt_min hgb₀ one_pos
  obtain ⟨Rs, hset, ⟨ε₁, hε₁, hcorr⟩, e, he, hlow⟩ := ((hset (min gb₀ 1) hgb (min_le_right _ _)).and (hcorr.and hlow)).exists
  obtain ⟨ε₂, hε₂, hset⟩ := hset e he
  refine ⟨2 * C₁, min (min ε₀ ε₁) (min ε₂ (1 / 5)), by positivity, by positivity, fun ε hε hεle K σ hK hσ _ => ?_⟩
  simp only [lt_min_iff] at hεle
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hεle
  have hεI : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε.le, h3.le⟩
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hℓ : 1 ≤ Real.exp K := Real.one_le_exp hK0.le
  have hD : 1 ≤ max (Real.exp K) (C₁ * Real.exp K) := hℓ.trans (le_max_left _ _)
  obtain ⟨s₀, hs⟩ := hset ε hε h2 _ hD
  have hg : ∀ᶠ i in crit ε, 0 < i.1 := eventually_crit.2 fun g hg => Eventually.of_forall fun _ => Eventually.of_forall fun _ => hg
  have hc : ∀ᶠ i in crit ε, Corr ε (Real.exp K) (Cc ε (Real.exp K)) i := by
    filter_upwards [hs, hg, eventually_crit_of_length (eventually_ge_atTop (max 1 Rs))] with i hi hg hr
    exact hcorr ε hε h1 _ _ i hℓ (le_max_left _ _) hg hr hi.2.good
  have key (j : ℕ) := exists_tendsto_block hεI hℓ (hCc ε _ (zero_le_one.trans hℓ)) hc (hW ε hε h0 1 le_rfl) (hW ε hε h0 _ hℓ) hσ.le j
  choose ρ hρ using key
  have hρ' (j : ℕ) : Tendsto (fun i : Data => i.2.1 ^ (3 - alphaExp ε) * frozenCorr i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * Real.exp K) σ j) (crit ε) (𝓝 (ρ j)) :=
    (hρ j).congr' ((eventually_crit_of_length (eventually_gt_atTop 0)).mono fun i hr => corr_eq ε K σ i hr j)
  refine ⟨ρ, ?_, hρ'⟩
  refine lt_of_lt_of_le (show 0 < (2 * C₁)⁻¹ * Real.exp K ^ (alphaExp ε - 3) by positivity) (ge_of_tendsto (hρ' 0) ?_)
  filter_upwards [hs, eventually_crit_of_length (eventually_gt_atTop 0)] with i hi hr
  rw [frozenCorr_zero]
  exact hlow ε s₀ (min gb₀ 1) _ K i hK (le_max_right _ _) (min_le_left _ _) hr hi.1 hi.2

/-- A number of steps for a given accuracy. -/
private theorem exists_steps {ω η : ℝ} (hω : 0 < ω) (hη : 0 < η) (C : ℝ) : ∃ (J : ℕ) (σ : ℝ), 1 ≤ J ∧ 0 < σ ∧ σ ≤ 1 ∧ Real.exp (-ω * (J * σ)) + C * √σ * Real.exp (2 * (J * σ)) ≤ η := by
  obtain ⟨T, hT, hT'⟩ : ∃ T : ℝ, 0 < T ∧ Real.exp (-ω * T) < η / 2 := by
    have h1 : Tendsto (fun T : ℝ => Real.exp (-ω * T)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hω))
    exact ((eventually_gt_atTop 0).and (h1.eventually_lt_const (half_pos hη))).exists
  have h2 : Tendsto (fun J : ℕ => T / (J : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun J : ℕ => C * √(T / (J : ℝ)) * Real.exp (2 * T)) atTop (𝓝 (C * √0 * Real.exp (2 * T))) := (((Real.continuous_sqrt.tendsto _).comp h2).const_mul C).mul_const _
  rw [Real.sqrt_zero, mul_zero, zero_mul] at h3
  obtain ⟨J, h4, h5, h6⟩ := ((eventually_ge_atTop 1).and ((h2.eventually_lt_const one_pos).and (h3.eventually_lt_const (half_pos hη)))).exists
  have hJ : (0 : ℝ) < J := by exact_mod_cast h4
  refine ⟨J, T / J, h4, div_pos hT hJ, h5.le, ?_⟩
  rw [mul_div_cancel₀ _ hJ.ne']
  linarith only [hT', h6]

/-- **The static correlation converges along `crit ε`.** -/
private theorem exists_tendsto_staticCorr (h : FixedPointUniqueness.partFunctional.Stmt) : ∃ Kmin εstar : ℝ, 0 < Kmin ∧ 0 < εstar ∧ ∀ ε : ℝ, 0 < ε → ε < εstar → ∀ K : ℝ, Kmin ≤ K → ∀ ω : ℝ, 0 < ω →
    ∃ S : ℝ, Tendsto (fun i : Data => staticCorr i.2.2.2 ε i.1 i.2.2.1 i.2.1 K ω) (crit ε) (𝓝 S) := by
  obtain ⟨K₀, hset⟩ := exists_setting
  obtain ⟨K₁, C, hC, gb₀, hgb₀, happ⟩ := frozenDriftApproximation K₀
  obtain ⟨K₂, ε₀, hK₂, hε₀, hF⟩ := exists_tendsto_frozenCorr h
  have hgb : 0 < min gb₀ 1 := lt_min hgb₀ one_pos
  obtain ⟨Rs, hset, e, he, happ⟩ := ((hset (min gb₀ 1) hgb (min_le_right _ _)).and happ).exists
  obtain ⟨ε₁, hε₁, hset⟩ := hset e he
  refine ⟨max K₁ K₂, min ε₀ ε₁, hK₂.trans_le (le_max_right _ _), lt_min hε₀ hε₁, fun ε hε hεle K hK ω hω => ?_⟩
  refine exists_tendsto_of_approx fun η hη => ?_
  obtain ⟨J, σ, hJ, hσ, hσ1, hJσ⟩ := exists_steps hω hη (C K)
  obtain ⟨ρ, hρ0, hρ⟩ := hF ε hε (hεle.trans_le (min_le_left _ _)) K σ ((le_max_right _ _).trans hK) hσ hσ1
  obtain ⟨s₀, hs⟩ := hset ε hε (hεle.trans_le (min_le_right _ _)) (max 1 (C K * Real.exp K)) (le_max_left _ _)
  refine ⟨fun i => ∑ j ∈ range J, (Real.exp (-ω * (j * σ)) - Real.exp (-ω * ((j + 1) * σ))) * (frozenCorr i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * Real.exp K) σ j / frozenCorr i.2.2.2 ε i.1 i.2.2.1 i.2.1 (i.2.1 * Real.exp K) σ 0),
    ⟨∑ j ∈ range J, (Real.exp (-ω * (j * σ)) - Real.exp (-ω * ((j + 1) * σ))) * (ρ j / ρ 0), tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_⟩, ?_⟩
  · refine ((hρ j).div (hρ 0) hρ0.ne').congr' ((eventually_crit_of_length (eventually_gt_atTop 0)).mono fun i hr => ?_)
    exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hr _).ne'
  · filter_upwards [hs, eventually_crit_of_length (eventually_gt_atTop 0)] with i hi hr
    have hm : C K * (i.2.1 * Real.exp K) ≤ max 1 (C K * Real.exp K) * i.2.1 := by
      have h1 := mul_le_mul_of_nonneg_right (le_max_right 1 (C K * Real.exp K)) hr.le
      linarith only [h1]
    exact (happ (model ε s₀ i) (min gb₀ 1) _ (min_le_left _ _) hi.2 K i.2.1 ω σ ((le_max_left _ _).trans hK) hi.1 hm hω hσ hσ1 J hJ).trans hJσ

/-- Convergence along `crit ε`, written for every coupling. -/
private theorem close_of_tendsto {ε a : ℝ} {f : Data → ℝ} (h : Tendsto f (crit ε) (𝓝 a)) (g : ℝ≥0∞) (hg : 0 < g) {η : ℝ} (hη : 0 < η) : ∀ᶠ r : ℝ in atTop, CloseToCriticality ε g fun lam n => |f (g, r, lam, n) - a| ≤ η :=
  eventually_crit.1 ((Metric.tendsto_nhds.1 h η hη).mono fun _ hi => (Real.dist_eq _ _).symm.trans_le hi.le) g hg

end FrozenLimit

open FrozenLimit

/-- **The frozen correlations converge** (Steps 2 to 4 of the proof of Proposition 18.2), from the uniqueness of the fixed point. -/
theorem frozenCorrStationary_of (h : Phi44Eps.FixedPointUniqueness.partFunctional.Stmt) : Phi44Eps.FrozenCorrStationary.Stmt := by
  obtain ⟨Kmin, εstar, hK, hε, H⟩ := exists_tendsto_frozenCorr h
  refine ⟨Kmin, εstar, hK, hε, fun ε h1 h2 K σ h3 h4 h5 => ?_⟩
  obtain ⟨ρ, hρ0, hρ⟩ := H ε h1 h2 K σ h3 h4 h5
  exact ⟨ρ, hρ0, fun g hg j η hη => close_of_tendsto (hρ j) g hg hη⟩

/-- **Proposition 18.2, The static correlation becomes stationary** (`p.exist.limit`, line 7728), from the uniqueness of the fixed point. -/
theorem staticCorrStationary_of (h : Phi44Eps.FixedPointUniqueness.partFunctional.Stmt) : Phi44Eps.StaticCorrStationary.Stmt := by
  obtain ⟨Kmin, εstar, hK, hε, H⟩ := exists_tendsto_staticCorr h
  refine ⟨Kmin, εstar, hK, hε, fun ε h1 h2 K h3 ω h4 => ?_⟩
  obtain ⟨S, hS⟩ := H ε h1 h2 K h3 ω h4
  exact ⟨S, fun g hg η hη => close_of_tendsto hS g hg hη⟩

end Phi44Eps.Proofs
