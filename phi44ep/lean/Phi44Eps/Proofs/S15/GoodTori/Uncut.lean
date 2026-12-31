module

public import Phi44Eps.Defs.S15.Good
public import Phi44Eps.Defs.S15.CriticalLimit
import Phi44Eps.Proofs.S15.GoodBounds.Sums
import Phi44Eps.Proofs.S15.LocalLimits.Moments
import Phi44Eps.Proofs.S15.LocalLimits.Source
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeLaws.Coupling
import Phi44Eps.Proofs.S5.Infrared.Main
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S5.Threshold.Cutoff
import Phi44Eps.Proofs.S5.Threshold.Divergence
import Phi44Eps.Proofs.S7.Running.Proof

/-!
# Good tori without cutoff, and the smallest coupling on an interval

Paper `paper/phi44eps.tex`, lines 5534–5536 (the lower bound of `g_r`, and Step 1 of the proof of Theorem 15.3).

* `exists_infrared`: part (iii) of Definition 15.2 (Step 1). At a fixed mass `λ > λ_c` the susceptibility is finite, so the two-point function of the torus converges in `ℓ¹` to that of the free state. The sums over
  all balls converge at once, and the case `ℓ ≥ ℓ_λ` of the paper is not separate.
* `exists_coupling_ge`: `g_r` is continuous and positive, so it is bounded below on a compact interval of lengths.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.GoodTori

private theorem sum_ball_le {N : ℕ} [NeZero N] {F G : Site → ℝ} {l A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (h1 : ∑' x : Site, ENNReal.ofReal |F x - G x| ≤ ENNReal.ofReal A)
    (h2 : ∑' x : {x : Site // siteNorm x ≤ l}, ENNReal.ofReal (G x.1) ≤ ENNReal.ofReal B) : ∑ v : TorusSite N with torusNorm v ≤ l, F (torusRep v) ≤ A + B := by
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg hA hB), ENNReal.ofReal_add hA hB]
  let e : {v : TorusSite N // torusNorm v ≤ l} → {x : Site // siteNorm x ≤ l} := fun v => ⟨torusRep v.1, v.2⟩
  have he : Function.Injective e := fun v w h => Subtype.ext (FiniteSet.torusRep_injective (congrArg Subtype.val h))
  calc ENNReal.ofReal (∑ v : TorusSite N with torusNorm v ≤ l, F (torusRep v))
      ≤ ∑ v : TorusSite N with torusNorm v ≤ l, ENNReal.ofReal (F (torusRep v)) :=
        le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) _ _
    _ ≤ ∑ v : TorusSite N with torusNorm v ≤ l, (ENNReal.ofReal |F (torusRep v) - G (torusRep v)| + ENNReal.ofReal (G (torusRep v))) := by
        refine sum_le_sum fun v _ => ?_
        rw [← sub_add_cancel (F (torusRep v)) (G (torusRep v))]
        refine ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _)) le_rfl) |>.trans (le_of_eq ?_)
        rw [sub_add_cancel]
    _ = _ + _ := sum_add_distrib
    _ ≤ _ := add_le_add ?_ ?_
  · refine le_trans ?_ h1
    refine (sum_le_univ_sum_of_nonneg fun _ => zero_le).trans ?_
    rw [← tsum_fintype (L := .unconditional _)]
    exact ENNReal.tsum_comp_le_tsum_of_injective FiniteSet.torusRep_injective fun x => ENNReal.ofReal |F x - G x|
  · refine le_trans ?_ h2
    rw [sum_subtype (p := fun v : TorusSite N => torusNorm v ≤ l) (univ.filter fun v : TorusSite N => torusNorm v ≤ l) (fun v => by simp) fun v => ENNReal.ofReal (G (torusRep v))]
    rw [← tsum_fintype (L := .unconditional _)]
    exact ENNReal.tsum_comp_le_tsum_of_injective he fun x => ENNReal.ofReal (G x.1)

/-- **Part (iii) of Definition 15.2**, with an absolute constant. -/
theorem exists_infrared : ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ g : ℝ≥0∞, 0 < g → CloseToCriticality ε g fun lam n =>
    ∀ l : ℝ, 1 ≤ l → ∑ x : TorusSite n with torusNorm x ≤ l, twoPoint (torusLaw n ε g lam 0 0) x ≤ C * l ^ alphaExp ε := by
  obtain ⟨C, hC⟩ := infraredBoundLattice
  refine ⟨1 + |C|, by positivity, fun ε hε g hg => ?_⟩
  obtain ⟨hgc, hfin, -⟩ := susceptibilityThresholdDivergence ε hε g hg
  have hα : 0 ≤ alphaExp ε := by unfold alphaExp; linarith [hε.1]
  rw [CloseToCriticality, criticalLimit, eventually_curry_iff]
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Threshold.eventually_isFerroParam hgc)] with lam h1 h2
  have hχ : chiTop ε g lam ⊤ < ⊤ := by
    rw [chiTop_top]
    exact hfin lam h2 h1
  have hp : ParamsConverge (atTop : Filter ℕ+) (fun _ => ε) (fun _ => g) (fun _ => lam) (fun _ => ⊤) ε g lam ⊤ :=
    LocalLimits.paramsConverge_of_tendsto hε h2 ENNReal.zero_lt_top tendsto_const_nhds tendsto_const_nhds
  obtain ⟨-, -, -, H⟩ := (freeLawLimitsParameters ε g lam ⊤ hχ).1 _ _ _ _ _ _ hp
  have h3 := (H (fun n : ℕ+ => (n : ℕ)) tendsto_PNat_val_atTop_atTop).2.2
  filter_upwards [h3.eventually_le_const (ENNReal.ofReal_pos.2 one_pos)] with n hn l hl
  have h4 := ((hC ε hε g lam h2 (Or.inl (le_of_lt h1))).2.2 ⊤ l ENNReal.zero_lt_top hl).2
  have hl1 : 1 ≤ l ^ alphaExp ε := Real.one_le_rpow hl hα
  have h5 := sum_ball_le (N := n) zero_le_one (by positivity : 0 ≤ |C| * l ^ alphaExp ε) hn
    (h4.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans hl1))))
  simp only [GoodBounds.twoPoint_rep, LocalLimits.torusCutLawTop_top] at h5
  refine h5.trans ?_
  rw [add_mul, one_mul]
  exact add_le_add hl1 le_rfl

/-- The coupling of the critical field is bounded below on a compact interval of lengths. -/
theorem exists_coupling_ge {ε : ℝ} {g : ℝ≥0∞} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) (hg : 0 < g) {a b : ℝ} (ha : 0 < a) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ r ∈ Set.Icc a b, γ ≤ runningCoupling ε g (criticalMass ε g) r := by
  have hε5 : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε, hε1.trans (by norm_num)⟩
  have hgc := Threshold.isFerroParam_criticalMass hε5 hg
  have hχ (r : ℝ) (hr : 0 < r) := (susceptibilityThresholdCutoff ε hε5 g hg r hr).1
  have hcont : ContinuousOn (runningCoupling ε g (criticalMass ε g)) (Set.Icc a b) := fun r hr =>
    (runningEquations ε g _ r ⟨hε, hε1, hgc⟩ (ha.trans_le hr.1) (hχ r (ha.trans_le hr.1))).2.2.2.2.2.2.continuousAt.continuousWithinAt
  rcases (Set.Icc a b).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun r hr => absurd hr (by simp [h])⟩
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn h hcont
  exact ⟨_, (runningCouplingPositive ε hε5 g _ r₀ hgc (ha.trans_le hr₀.1) (hχ r₀ (ha.trans_le hr₀.1))).2.2, fun r hr => hmin hr⟩

end Phi44Eps.Proofs.GoodTori
