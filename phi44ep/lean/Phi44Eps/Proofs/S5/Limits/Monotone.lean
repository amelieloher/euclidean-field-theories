module

public import Phi44Eps.Statements.S5.LimitStatements
import Phi44Eps.Proofs.S5.FreeInequalities.Passage
import Phi44Eps.Proofs.S5.FreeLaws.Increase
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Limits.Box
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Limits.Sums

/-!
# Lemma 5.8(i): increasing limits

Paper `paper/phi44eps.tex`, lines 1031 and 1041: "In a fixed finite set `Λ` the moments are continuous in the parameters, and by Lemma 5.1 they increase in each of the limits in (i). So all limits are suprema,
and suprema commute." For a number `a` below the limit there is a finite set `Λ₀` whose moment at `(λ₀, R₀)` is above `a`; so it is above `a` at `(λ, R)` near `(λ₀, R₀)`, and the moments in `Λ ⊇ Λ₀` are larger.

* `freeLawLimitsMonotone`: the target.
-/

public section

open Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Limits

variable {ε : ℝ} {g : ℝ≥0∞} {lam₀ : ℝ} {R₀ : ℝ≥0∞}

private theorem cutInteraction_mono (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {R : ℝ≥0∞} {lam : ℝ} (hR : 0 < R) (hRR : R ≤ R₀) (hl : lam₀ ≤ lam) (x : Site) :
    cutInteraction ε lam R x ≤ cutInteraction ε lam₀ R₀ x := by
  have h1 : cutInteraction ε 0 R x ≤ cutInteraction ε 0 R₀ x := by
    rcases hRR.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (Interaction.cutInteraction_lt hε 0 hR h x).le
  rw [cutInteraction_add ε lam, cutInteraction_add ε lam₀]
  refine sub_le_sub h1 ?_
  split_ifs
  · exact hl
  · exact le_rfl

private theorem eventually_params (hgb : IsFerroParam g (-lam₀)) (hR₀ : 0 < R₀) :
    ∀ᶠ q : ℝ≥0∞ × ℝ in 𝓝[≤] R₀ ×ˢ 𝓝[≥] lam₀, (0 < q.1 ∧ q.1 ≤ R₀) ∧ lam₀ ≤ q.2 ∧ IsFerroParam g (-q.2) := by
  refine Eventually.prod_mk (pa := fun R : ℝ≥0∞ => 0 < R ∧ R ≤ R₀) (pb := fun lam : ℝ => lam₀ ≤ lam ∧ IsFerroParam g (-lam)) ?_ ?_
  · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hR₀)).and self_mem_nhdsWithin
  · refine Eventually.and self_mem_nhdsWithin ?_
    by_cases hg : g = ⊤
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (neg_pos.1 (hgb.2 hg)))).mono fun lam h => ⟨hgb.1, fun _ => neg_pos.2 h⟩
    · exact .of_forall fun lam => ⟨hgb.1, fun h => absurd h hg⟩

private theorem paramsConverge_monotone (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam₀)) (hR₀ : 0 < R₀) :
    ParamsConverge (𝓝[≤] R₀ ×ˢ 𝓝[≥] lam₀) (fun _ => ε) (fun _ => g) (fun q : ℝ≥0∞ × ℝ => q.2) (fun q => q.1) ε g lam₀ R₀ := by
  have h2 : Tendsto (fun q : ℝ≥0∞ × ℝ => q.2) (𝓝[≤] R₀ ×ˢ 𝓝[≥] lam₀) (𝓝 lam₀) := tendsto_snd.mono_right nhdsWithin_le_nhds
  refine ⟨(eventually_params hgb hR₀).mono fun q hq => ⟨hε, hq.2.2, hq.1.1⟩, ⟨hε, hgb, hR₀⟩, tendsto_const_nhds, tendsto_const_nhds,
    tendsto_fst.mono_right nhdsWithin_le_nhds, fun _ => h2, fun hg => ?_⟩
  simpa only [hg, ite_true] using h2

/-- The comparisons that `FreeLawsIncrease` gives for `R ≤ R₀` and `λ ≥ λ₀`. -/
private theorem compare (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {R : ℝ≥0∞} {lam : ℝ} (hR : 0 < R) (hRR : R ≤ R₀) (hl : lam₀ ≤ lam) (hgb : IsFerroParam g (-lam))
    {m : ℕ} (x : Fin m → Site) :
    (∀ Λ Λ' : Finset Site, Λ ⊆ Λ' → spinMoment (cutBoxLaw ε g lam R Λ) univ x ≤ spinMoment (cutBoxLaw ε g lam₀ R₀ Λ') univ x) ∧
      (∀ Λ : Finset Site, spinMoment (cutBoxLaw ε g lam R Λ) univ x ≤ spinMoment (cutLawTop ε g lam₀ R₀ 0) univ x) ∧
      spinMoment (cutLawTop ε g lam R 0) univ x ≤ spinMoment (cutLawTop ε g lam₀ R₀ 0) univ x :=
  (freeLawsIncrease g (-lam) (-lam₀) _ _ hgb (isInteractionKernel_cutInteraction hε lam hR)
    (isInteractionKernel_cutInteraction hε lam₀ (hR.trans_le hRR)) (neg_le_neg hl) (cutInteraction_mono hε hR hRR hl)).1 m x

end Limits

open Limits

/-- **Lemma 5.8(i)** (`l.ferro.limit`, line 1028). -/
theorem freeLawLimitsMonotone : Phi44Eps.FreeLawLimits.partMonotone.Stmt := by
  intro ε hε g lam₀ R₀ hgb hR₀
  have hJ := isInteractionKernel_cutInteraction hε lam₀ hR₀
  have hP := paramsConverge_monotone hε hgb hR₀
  have hev := eventually_params hgb hR₀
  have hev' : ∀ᶠ q : Finset Site × ℝ≥0∞ × ℝ in atTop ×ˢ 𝓝[≤] R₀ ×ˢ 𝓝[≥] lam₀, (0 < q.2.1 ∧ q.2.1 ≤ R₀) ∧ lam₀ ≤ q.2.2 ∧ IsFerroParam g (-q.2.2) :=
    tendsto_snd.eventually hev
  -- a finite set that is good at the limit is good near the limit
  have hlow (m : ℕ) (x : Fin m → Site) (a : ℝ) (ha : a < spinMoment (cutLawTop ε g lam₀ R₀ 0) univ x) :
      ∃ Λ₀ : Finset Site, ∀ᶠ q : ℝ≥0∞ × ℝ in 𝓝[≤] R₀ ×ˢ 𝓝[≥] lam₀, a < spinMoment (cutBoxLaw ε g q.2 q.1 Λ₀) univ x := by
    obtain ⟨Λ₀, hΛ₀⟩ := ((FreeInequalities.tendsto_spinMoment hgb hJ univ x).eventually_const_lt ha).exists
    exact ⟨Λ₀, (tendsto_spinMoment_box hP Λ₀ x).eventually_const_lt hΛ₀⟩
  have hbox (m : ℕ) (x : Fin m → Site) : Tendsto (fun q : Finset Site × ℝ≥0∞ × ℝ => spinMoment (cutBoxLaw ε g q.2.2 q.2.1 q.1) univ x)
      (atTop ×ˢ 𝓝[≤] R₀ ×ˢ 𝓝[≥] lam₀) (𝓝 (spinMoment (cutLawTop ε g lam₀ R₀ 0) univ x)) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨Λ₀, h1⟩ := hlow m x a ha
      filter_upwards [hev', (eventually_ge_atTop Λ₀).prod_mk h1] with q hq h2
      exact h2.2.trans_le ((compare hε hq.1.1 le_rfl le_rfl hq.2.2 x).1 Λ₀ q.1 h2.1)
    · filter_upwards [hev'] with q hq
      exact ((compare hε hq.1.1 hq.1.2 hq.2.1 hq.2.2 x).2.1 q.1).trans_lt ha
  have hfree (m : ℕ) (x : Fin m → Site) : Tendsto (fun q : ℝ≥0∞ × ℝ => spinMoment (cutLawTop ε g q.2 q.1 0) univ x)
      (𝓝[≤] R₀ ×ˢ 𝓝[≥] lam₀) (𝓝 (spinMoment (cutLawTop ε g lam₀ R₀ 0) univ x)) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨Λ₀, h1⟩ := hlow m x a ha
      filter_upwards [hev, h1] with q hq h2
      exact h2.trans_le ((compare hε hq.1.1 le_rfl le_rfl hq.2.2 x).2.1 Λ₀)
    · filter_upwards [hev] with q hq
      exact ((compare hε hq.1.1 hq.1.2 hq.2.1 hq.2.2 x).2.2).trans_lt ha
  have hpair (μ : Measure Field) (x : Site) : twoPoint μ x = spinMoment μ univ ![0, x] := by
    rw [spinMoment_pair]
    rfl
  have hmono (R : ℝ≥0∞) (lam : ℝ) (h1 : 0 < R) (h2 : R ≤ R₀) (h3 : lam₀ ≤ lam) (h4 : IsFerroParam g (-lam)) :
      chiTop ε g lam R ≤ chiTop ε g lam₀ R₀ ∧ ∀ Λ : Finset Site, lawSusceptibility (cutBoxLaw ε g lam R Λ) ≤ chiTop ε g lam R := by
    refine ⟨ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal ?_, fun Λ => ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal ?_⟩
    · have h := (compare hε h1 h2 h3 h4 ![0, x]).2.2
      rwa [← hpair, ← hpair] at h
    · have h := (compare hε h1 le_rfl le_rfl h4 ![0, x]).2.1 Λ
      rwa [← hpair, ← hpair] at h
  refine ⟨(freeStateLimit g (-lam₀) _ hgb hJ).1, fun m x => ⟨hbox m x, hfree m x⟩, ?_, ?_, hmono⟩
  · refine tendsto_tsum_of_le (fun x => ?_) (hev'.mono fun q hq => ((hmono _ _ hq.1.1 hq.1.2 hq.2.1 hq.2.2).2 q.1).trans (hmono _ _ hq.1.1 hq.1.2 hq.2.1 hq.2.2).1)
    simp only [hpair]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hbox 2 _)
  · refine tendsto_tsum_of_le (fun x => ?_) (hev.mono fun q hq => (hmono _ _ hq.1.1 hq.1.2 hq.2.1 hq.2.2).1)
    simp only [hpair]
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hfree 2 _)

end Phi44Eps.Proofs
