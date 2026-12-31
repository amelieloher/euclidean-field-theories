module

public import Phi44Eps.Defs.S20.Trial
public import Phi44Eps.Statements.S9.ChainStatements
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Law
import Phi44Eps.Proofs.S15.Fluctuations.Size
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S20.Chain.Functional
import Phi44Eps.Proofs.S20.Identity.Flow
import Phi44Eps.Proofs.S20.Identity.Path
import Phi44Eps.Proofs.S20.Tangent.Driver
import Phi44Eps.Proofs.S9.ChainEquation.Unique
import Phi44Eps.Proofs.S9.ChainExists.Existence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Means along the chain as functions of the base point

Paper `paper/phi44eps.tex`, lines 8660 and 8901. Let `f` be locally Lipschitz with a constant of polynomial growth. The mean of `f(h_r)` for the base `(R,k)` is a function of `k` in the same class, with one constant for all `r ∈ [r₁,R]`
(`exists_mean_bounds`), because `h_r` is a function of `k` and of the path of the Brownian motion that is Lipschitz in `k`. By the same formula the mean is measurable in `(r,k)` (`measurable_mean`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace Phi44Eps.Proofs.LowerIdentity

open LowerTangent Reversible.Wiener

variable {N : ℕ} [NeZero N] {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The moments of `h_r` are bounded for `r ∈ [r₁,R]`. -/
theorem exists_moment_bound (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 R) (k : TorusField N) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r ∈ Icc r₁ R, Integrable (fun x : TorusField N => (1 + ‖x‖) ^ m) (torusObsLaw N ε g lam r (.ofReal R) k) ∧
      ∫ x, (1 + ‖x‖) ^ m ∂torusObsLaw N ε g lam r (.ofReal R) k ≤ A := by
  have hb : IsChainBase (ENNReal.ofReal R) k := ⟨ENNReal.ofReal_pos.2 hR, fun h => absurd h ENNReal.ofReal_ne_top⟩
  obtain ⟨Ω, _, P, φ, H, hch⟩ := observationChainExists.1 N ε g lam _ k hε hε1 hg hb
  have hP := hch.isProbabilityMeasure
  have hS : Icc r₁ R ⊆ chainLengths (ENNReal.ofReal R) := fun r hr => ⟨hr₁.1.trans_le hr.1, ENNReal.ofReal_le_ofReal hr.2⟩
  obtain ⟨Q, hQ, hQe, hQm⟩ := exists_obsPath hε hε1 hg.1 hch hr₁.2 hS
  have hi : Integrable (fun ω => (1 + ‖Q ω‖) ^ m) P := LowerChainPath.integrable_add_pow (fun ω => norm_nonneg _) hQ.norm.aestronglyMeasurable hQm zero_le_one m
  refine ⟨∫ ω, (1 + ‖Q ω‖) ^ m ∂P, integral_nonneg fun ω => by positivity, fun r hr => ?_⟩
  have hm := hch.measurable_obs r (hS hr)
  have hc : Continuous fun x : TorusField N => (1 + ‖x‖) ^ m := by fun_prop
  -- `h_r` is a value of the path
  have hle : ∀ᵐ ω ∂P, (1 + ‖H r ω‖) ^ m ≤ (1 + ‖Q ω‖) ^ m := by
    obtain ⟨t, ht⟩ : ∃ t : unitInterval, LowerChainPath.seg r₁ R t = r := by
      rcases hr₁.2.eq_or_lt with h | h
      · refine ⟨0, ?_⟩
        rw [LowerChainPath.seg, Icc.coe_zero, zero_mul, add_zero]
        exact le_antisymm hr.1 (h ▸ hr.2)
      · have h1 : 0 < R - r₁ := sub_pos.2 h
        refine ⟨⟨(r - r₁) / (R - r₁), div_nonneg (sub_nonneg.2 hr.1) h1.le, (div_le_one h1).2 (by linarith [hr.2])⟩, ?_⟩
        rw [LowerChainPath.seg, div_mul_cancel₀ _ h1.ne', add_sub_cancel]
    filter_upwards [hQe] with ω hω
    have h1 := (Q ω).norm_coe_le_norm t
    rw [hω t, ht] at h1
    gcongr
  have hi' : Integrable (fun ω => (1 + ‖H r ω‖) ^ m) P := hi.mono' (hc.measurable.comp hm).aestronglyMeasurable (hle.mono fun ω h => by rwa [Real.norm_of_nonneg (by positivity)])
  rw [← Fluctuations.chain_map_obs hε hε1 hg hb hch (hS hr)]
  exact ⟨(integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable).2 hi', by
    rw [integral_map hm.aemeasurable hc.aestronglyMeasurable]
    exact integral_mono_ae hi' hi hle⟩

/-- The solutions of the equation of the chain, for all initial values and all paths. -/
private theorem exists_solutions (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) :
    ∃ F : TorusField N → WienerPath (TorusSite N) → ℝ → TorusField N, ∀ k z, IsChainPath N ε g lam R (pathOf z) k (F k z) := by
  choose F hF _ using fun (k : TorusField N) (z : WienerPath (TorusSite N)) => observationChainUnique N ε g lam R hε hε1 hg hR (pathOf z) (continuous_pathOf z) k
  exact ⟨F, hF⟩

/-- **The mean of `f(h_r)` as a function of the base point.** The number `A` depends only on the exponent `m` and on the interval `[r₁,R]`. -/
theorem exists_mean_bounds (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 R) (m : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : TorusField N → ℝ) (C : ℝ), Continuous f → 0 ≤ C → (∀ x, |f x| ≤ C * (1 + ‖x‖) ^ m) → ∀ r ∈ Icc r₁ R,
      (∀ k, Integrable f (torusObsLaw N ε g lam r (.ofReal R) k) ∧ |∫ x, f x ∂torusObsLaw N ε g lam r (.ofReal R) k| ≤ C * A * (1 + ‖k‖) ^ m) ∧
      ((∀ x y, |f x - f y| ≤ C * (1 + ‖x‖ + ‖y‖) ^ m * ‖x - y‖) → ∀ k k', |∫ x, f x ∂torusObsLaw N ε g lam r (.ofReal R) k - ∫ x, f x ∂torusObsLaw N ε g lam r (.ofReal R) k'| ≤
        C * A * (1 + ‖k‖ + ‖k'‖) ^ m * ‖k - k'‖) := by
  obtain ⟨F, hF⟩ := exists_solutions (N := N) hε hε1 hg hR
  obtain ⟨Λ, hΛ, hL⟩ := exists_lipschitz_flow (N := N) hε hε1 hg hR hr₁
  obtain ⟨A, hA, hM⟩ := exists_moment_bound (N := N) hε hε1 hg hR hr₁ 0 m
  have hΛ' : ((1 : ℝ) + Λ) ^ m ≤ (1 + Λ) * (2 + Λ) ^ m := by
    have h1 : ((1 : ℝ) + Λ) ^ m ≤ (2 + Λ) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2 + Λ) m]
  refine ⟨(1 + Λ) * (2 + Λ) ^ m * A, by positivity, fun f C hf hC hb r hr => ?_⟩
  have hr0 : r ∈ Ioc 0 R := ⟨hr₁.1.trans_le hr.1, hr.2⟩
  have hz (k : TorusField N) : Continuous fun z => F k z r := continuous_solution hε hε1 hg hR (hF k) hr0
  have hlaw (k : TorusField N) := map_solution hε hε1 hg hR (hF k) hr0
  have hlip (z : WienerPath (TorusSite N)) (k k' : TorusField N) : ‖F k z r - F k' z r‖ ≤ Λ * ‖k - k'‖ := hL _ _ _ _ _ (hF k z) (hF k' z) r hr
  have hgr (z : WienerPath (TorusSite N)) (k : TorusField N) : ‖F k z r‖ ≤ ‖F 0 z r‖ + Λ * ‖k‖ := by
    have h1 := hlip z k 0
    rw [sub_zero] at h1
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl h1)
  have hme (k : TorusField N) : ∫ x, f x ∂torusObsLaw N ε g lam r (.ofReal R) k = ∫ z, f (F k z r) ∂wienerMeasure (TorusSite N) := by
    rw [← hlaw k, integral_map (hz k).aemeasurable hf.aestronglyMeasurable]
  have hc : Continuous fun x : TorusField N => (1 + ‖x‖) ^ m := by fun_prop
  have hi0 : Integrable (fun z => (1 + ‖F 0 z r‖) ^ m) (wienerMeasure (TorusSite N)) := by
    have h1 := (hM r hr).1
    rw [← hlaw 0] at h1
    exact (integrable_map_measure hc.aestronglyMeasurable (hz 0).aemeasurable).1 h1
  have hA0 : ∫ z, (1 + ‖F 0 z r‖) ^ m ∂wienerMeasure (TorusSite N) ≤ A := by
    have h1 := (hM r hr).2
    rwa [← hlaw 0, integral_map (hz 0).aemeasurable hc.aestronglyMeasurable] at h1
  have hbd (k : TorusField N) (z : WienerPath (TorusSite N)) : ‖f (F k z r)‖ ≤ C * (1 + Λ) ^ m * (1 + ‖k‖) ^ m * (1 + ‖F 0 z r‖) ^ m := by
    have h1 : 1 + ‖F k z r‖ ≤ (1 + Λ) * (1 + ‖k‖) * (1 + ‖F 0 z r‖) := by
      have h2 := hgr z k
      have a := norm_nonneg k
      have b := norm_nonneg (F 0 z r)
      have : 0 ≤ Λ * ‖k‖ := by positivity
      have : 0 ≤ (Λ + ‖k‖ + Λ * ‖k‖) * ‖F 0 z r‖ := by positivity
      linarith
    calc ‖f (F k z r)‖ ≤ C * (1 + ‖F k z r‖) ^ m := hb _
      _ ≤ C * ((1 + Λ) * (1 + ‖k‖) * (1 + ‖F 0 z r‖)) ^ m := by gcongr
      _ = _ := by rw [mul_pow, mul_pow]; ring
  have hint (k : TorusField N) : Integrable (fun z => f (F k z r)) (wienerMeasure (TorusSite N)) :=
    (hi0.const_mul _).mono' (hf.comp (hz k)).aestronglyMeasurable (.of_forall (hbd k))
  refine ⟨fun k => ⟨?_, ?_⟩, fun hl k k' => ?_⟩
  · rw [← hlaw k]
    exact (integrable_map_measure hf.aestronglyMeasurable (hz k).aemeasurable).2 (hint k)
  · rw [hme k, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi0.const_mul _) (.of_forall (hbd k))).trans ?_
    rw [integral_const_mul]
    calc _ ≤ C * ((1 + Λ) * (2 + Λ) ^ m) * (1 + ‖k‖) ^ m * A := by gcongr
      _ = _ := by ring
  · rw [hme k, hme k', ← integral_sub (hint k) (hint k'), ← Real.norm_eq_abs]
    have h1 (z : WienerPath (TorusSite N)) : ‖f (F k z r) - f (F k' z r)‖ ≤ C * (2 + Λ) ^ m * Λ * (1 + ‖k‖ + ‖k'‖) ^ m * ‖k - k'‖ * (1 + ‖F 0 z r‖) ^ m := by
      have h2 : 1 + ‖F k z r‖ + ‖F k' z r‖ ≤ (2 + Λ) * (1 + ‖k‖ + ‖k'‖) * (1 + ‖F 0 z r‖) := by
        have h3 := hgr z k
        have h4 := hgr z k'
        have a : 0 ≤ ‖k‖ + ‖k'‖ := by positivity
        have b := norm_nonneg (F 0 z r)
        have : 0 ≤ Λ * (‖k‖ + ‖k'‖) := by positivity
        have : 0 ≤ (Λ + 2 * (‖k‖ + ‖k'‖) + Λ * (‖k‖ + ‖k'‖)) * ‖F 0 z r‖ := by positivity
        linarith
      calc ‖f (F k z r) - f (F k' z r)‖ ≤ C * (1 + ‖F k z r‖ + ‖F k' z r‖) ^ m * ‖F k z r - F k' z r‖ := hl _ _
        _ ≤ C * ((2 + Λ) * (1 + ‖k‖ + ‖k'‖) * (1 + ‖F 0 z r‖)) ^ m * (Λ * ‖k - k'‖) := by gcongr; exact hlip z k k'
        _ = _ := by rw [mul_pow, mul_pow]; ring
    refine (norm_integral_le_of_norm_le (hi0.const_mul _) (.of_forall h1)).trans ?_
    rw [integral_const_mul]
    calc _ ≤ C * (2 + Λ) ^ m * (1 + Λ) * (1 + ‖k‖ + ‖k'‖) ^ m * ‖k - k'‖ * A := by gcongr; linarith
      _ = _ := by ring

/-- The mean of `f(r, h_r)` is measurable in the length and the base point. The length is projected to `[r₁,R]`. -/
theorem measurable_mean (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 5) (hg : IsFerroParam g (-lam)) (hR : 0 < R) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 R) {f : ℝ → TorusField N → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable fun p : ℝ × TorusField N => ∫ x, f (projIcc r₁ R hr₁.2 p.1) x ∂torusObsLaw N ε g lam (projIcc r₁ R hr₁.2 p.1) (.ofReal R) p.2 := by
  obtain ⟨F, hF⟩ := exists_solutions (N := N) hε hε1 hg hR
  obtain ⟨Λ, hΛ, hL⟩ := exists_lipschitz_flow (N := N) hε hε1 hg hR hr₁
  have hmem (r : ℝ) : (projIcc r₁ R hr₁.2 r : ℝ) ∈ Ioc 0 R := ⟨hr₁.1.trans_le (projIcc r₁ R hr₁.2 r).2.1, (projIcc r₁ R hr₁.2 r).2.2⟩
  have hproj : Continuous fun r : ℝ => (projIcc r₁ R hr₁.2 r : ℝ) := continuous_subtype_val.comp continuous_projIcc
  let U : ℝ → WienerPath (TorusSite N) × TorusField N → TorusField N := fun r p => F p.2 p.1 (projIcc r₁ R hr₁.2 r)
  have hU : Measurable (Function.uncurry U) := by
    refine measurable_uncurry_of_continuous_of_measurable (u := U) (fun p => ?_) fun r => ?_
    · exact (hF p.2 p.1).continuousOn |> continuousOn_pi.2 |>.comp_continuous hproj hmem
    · refine Continuous.measurable (continuous_prod_of_continuous_lipschitzWith' _ ⟨Λ, hΛ⟩ (fun z => LipschitzWith.of_dist_le_mul fun k k' => ?_) fun k => ?_)
      · rw [dist_eq_norm, dist_eq_norm]
        exact hL _ _ _ _ _ (hF k z) (hF k' z) _ (projIcc r₁ R hr₁.2 r).2
      · exact continuous_solution hε hε1 hg hR (hF k) (hmem r)
  have h1 : Measurable fun q : (ℝ × TorusField N) × WienerPath (TorusSite N) => f (projIcc r₁ R hr₁.2 q.1.1) (U q.1.1 (q.2, q.1.2)) :=
    hf.comp ((hproj.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
      (hU.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))))
  have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := wienerMeasure (TorusSite N))).measurable
  have e : (fun p : ℝ × TorusField N => ∫ x, f (projIcc r₁ R hr₁.2 p.1) x ∂torusObsLaw N ε g lam (projIcc r₁ R hr₁.2 p.1) (.ofReal R) p.2) =
      fun p => ∫ z, f (projIcc r₁ R hr₁.2 p.1) (U p.1 (z, p.2)) ∂wienerMeasure (TorusSite N) := by
    funext p
    have hfm : Measurable (f (projIcc r₁ R hr₁.2 p.1)) := hf.comp measurable_prodMk_left
    rw [← map_solution hε hε1 hg hR (hF p.2) (hmem p.1), integral_map (continuous_solution hε hε1 hg hR (hF p.2) (hmem p.1)).aemeasurable hfm.aestronglyMeasurable]
  rw [e]
  exact h2

/-! ### Functions of polynomial growth -/

/-- A function of the class of line 8660 has a common constant for its growth and its Lipschitz bound. -/
theorem exists_growth {f : TorusField N → ℝ} (hf : PolyLipschitz f) : ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ Continuous f ∧ (∀ x, |f x| ≤ C * (1 + ‖x‖) ^ m) ∧
    ∀ x y, |f x - f y| ≤ C * (1 + ‖x‖ + ‖y‖) ^ m * ‖x - y‖ := by
  obtain ⟨C, m, h⟩ := hf
  have hp : LowerChainPath.PolyLip |C| m f := ⟨abs_nonneg C, fun x y => (h x y).trans (by gcongr; exact le_abs_self C)⟩
  refine ⟨|f 0| + |C|, m + 1, by positivity, hp.locallyLipschitz.continuous, hp.growth, fun x y => (hp.2 x y).trans ?_⟩
  gcongr
  · exact le_add_of_nonneg_left (abs_nonneg _)
  · linarith [norm_nonneg x, norm_nonneg y]
  · exact Nat.le_succ m

/-- A measurable function of polynomial growth is integrable for the law of an observation. -/
theorem integrable_obsLaw (hg : 0 < g) (r : ℝ) (R : ℝ≥0∞) (k : TorusField N) {f : TorusField N → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ} (hb : ∀ x, |f x| ≤ C * (1 + ‖x‖) ^ m) :
    Integrable f (torusObsLaw N ε g lam r R k) := by
  have hP := ObsLaws.isProbabilityMeasure_obsLaw (N := N) (ε := ε) (lam := lam) hg r R k
  exact ((LowerChainPath.integrable_add_pow (fun x => norm_nonneg x) continuous_norm.aestronglyMeasurable (ObsEnergy.integrable_norm_pow_torusObsLaw hg ε lam r R k) zero_le_one m).const_mul C).mono'
    hf.aestronglyMeasurable (.of_forall hb)

end Phi44Eps.Proofs.LowerIdentity
