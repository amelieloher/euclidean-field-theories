module

public import Phi44Eps.Statements.S15.GoodStatements
import Phi44Eps.Proofs.S15.LocalLimits.Uniform
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S5.Limits.Torus
import Phi44Eps.Proofs.S5.SourceLimit.Main
import Phi44Eps.Proofs.S5.Sources.Box
import Phi44Eps.Proofs.S5.Threshold.Cutoff
import Phi44Eps.Proofs.S5.Threshold.Divergence

/-!
# Lemma 15.1: local limits with a source

Paper `paper/phi44eps.tex`, lines 5470–5488. The target is `localLimitsWithSource`.

At a fixed length `r > 0` the susceptibility `χ_r` is finite at the critical point (Proposition 5.10(iii)), so `SourcedLawsConverge` applies along the filter of the critical limit times the
neighbourhoods of `r`, on `ℤ³` and on the tori, uniformly in the source. The means of `e^{X_h}` without source converge by Lemma 5.8(ii), uniformly in `h` by `eventually_exp_uniform`. The interval of
lengths is compact, so finitely many of these neighbourhoods suffice.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace LocalLimits

variable {ε : ℝ} {g : ℝ≥0∞}

theorem tendsto_criticalLimit_fst : Tendsto (fun q : ℝ × ℕ+ => q.1) (criticalLimit ε g) (𝓝[>] criticalMass ε g) := tendsto_fst.mono_left curry_le_prod

theorem tendsto_criticalLimit_snd : Tendsto (fun q : ℝ × ℕ+ => (q.2 : ℕ)) (criticalLimit ε g) atTop :=
  tendsto_PNat_val_atTop_atTop.comp (tendsto_snd.mono_left curry_le_prod)

/-- Parameters with fixed `ε` and `g`. -/
theorem paramsConverge_of_tendsto {ι : Type*} {l : Filter ι} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) {lams : ι → ℝ} {Rs : ι → ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞}
    (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (h1 : Tendsto lams l (𝓝 lam)) (h2 : Tendsto Rs l (𝓝 R)) :
    ParamsConverge l (fun _ => ε) (fun _ => g) lams Rs ε g lam R := by
  refine ⟨?_, ⟨hε, hgb, hR⟩, tendsto_const_nhds, tendsto_const_nhds, h2, fun _ => h1, fun ht => ?_⟩
  · filter_upwards [h1.eventually (Threshold.eventually_isFerroParam hgb), h2.eventually (lt_mem_nhds hR)] with i hi hi'
    exact ⟨hε, hi, hi'⟩
  · simpa only [ht, ite_true] using h1

private theorem latticeLawExists_of_cut {lam r : ℝ} (hr : 0 < r) {h : Field} (H : CutLawTopExists ε g lam (ENNReal.ofReal r) h) : LatticeLawExists ε g lam (cutKernel ε r) h := by
  simpa [CutLawTopExists, cutKernelTop, ENNReal.toReal_ofReal hr.le] using H

private theorem fieldPairing_eq {Q : Finset Site} {h : Field} (hh : ∀ x, x ∉ Q → h x = 0) (φ : Field) : fieldPairing h φ = ∑ x : Q, h x * restrictTo Q φ x := by
  rw [fieldPairing, tsum_eq_sum (s := Q) fun x hx => by rw [hh x hx, zero_mul], ← sum_coe_sort Q]
  rfl

/-- The statement of Lemma 15.1 for the lengths near one length `r`. -/
private theorem near (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hg : 0 < g) (Q : Finset Site) (f : MvPolynomial Q ℝ) (M : ℝ) {r : ℝ} (hr : 0 < r) :
    let S : Set Field := {h | (∀ x, |h x| ≤ M) ∧ ∀ x, x ∉ Q → h x = 0}
    let F : Field → ℝ := fun φ => MvPolynomial.eval (restrictTo Q φ) f
    (∀ h ∈ S, LatticeLawExists ε g (criticalMass ε g) (cutKernel ε r) h ∧ Integrable F (criticalCutLaw ε g r h) ∧ Integrable (fun φ => Real.exp (fieldPairing h φ)) (criticalCutLaw ε g r 0)) ∧
    ∀ η > (0 : ℝ), ∀ᶠ p : ℝ × ℝ × ℕ+ in 𝓝 r ×ˢ criticalLimit ε g, ∀ h ∈ S,
      Integrable F (torusFieldLaw p.2.2 ε g p.2.1 (ENNReal.ofReal p.1) h) ∧
      |∫ φ, F φ ∂torusFieldLaw p.2.2 ε g p.2.1 (ENNReal.ofReal p.1) h - ∫ φ, F φ ∂criticalCutLaw ε g p.1 h| ≤ η ∧
      Integrable (fun φ => Real.exp (fieldPairing h φ)) (torusFieldLaw p.2.2 ε g p.2.1 (ENNReal.ofReal p.1) 0) ∧
      |∫ φ, Real.exp (fieldPairing h φ) ∂torusFieldLaw p.2.2 ε g p.2.1 (ENNReal.ofReal p.1) 0 - ∫ φ, Real.exp (fieldPairing h φ) ∂criticalCutLaw ε g p.1 0| ≤ η := by
  intro S F
  have hR : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.2 hr
  have hgb := Threshold.isFerroParam_criticalMass hε hg
  have hχ : chiTop ε g (criticalMass ε g) (ENNReal.ofReal r) < ⊤ := by
    rw [chiTop_ofReal ε g _ hr]
    exact (susceptibilityThresholdCutoff ε hε g hg r hr).1
  have h1 : Tendsto (fun p : ℝ × ℝ × ℕ+ => ENNReal.ofReal p.1) (𝓝 r ×ˢ criticalLimit ε g) (𝓝 (ENNReal.ofReal r)) := (ENNReal.continuous_ofReal.tendsto r).comp tendsto_fst
  have hlam : Tendsto (fun p : ℝ × ℝ × ℕ+ => p.2.1) (𝓝 r ×ˢ criticalLimit ε g) (𝓝 (criticalMass ε g)) :=
    (tendsto_criticalLimit_fst.mono_right nhdsWithin_le_nhds).comp tendsto_snd
  have hN : Tendsto (fun p : ℝ × ℝ × ℕ+ => (p.2.2 : ℕ)) (𝓝 r ×ˢ criticalLimit ε g) atTop := tendsto_criticalLimit_snd.comp tendsto_snd
  have hp := paramsConverge_of_tendsto hε hgb hR hlam h1
  have hp' := paramsConverge_of_tendsto hε hgb hR (tendsto_const_nhds (x := criticalMass ε g)) h1
  obtain ⟨hFc, hFb⟩ := expBounded_eval f
  have hS (h : Field) (hh : h ∈ S) : HasGrowth M 0 h := fun x => by simpa using hh.1 x
  have a1 := sourcedLawsConverge ε g _ _ ENNReal.ofReal_lt_top hχ _ _ _ _ _ _ hp M 0 Q _ hFc hFb
  have a2 := sourcedLawsConverge ε g _ _ ENNReal.ofReal_lt_top hχ _ _ _ _ _ _ hp' M 0 Q _ hFc hFb
  obtain ⟨-, -, -, b1⟩ := (freeLawLimitsParameters ε g _ _ hχ).1 _ _ _ _ _ _ hp
  obtain ⟨-, -, b2, -⟩ := (freeLawLimitsParameters ε g _ _ hχ).1 _ _ _ _ _ _ hp'
  have b1' := (b1 _ hN).1
  have b2' := b2.1
  have hrestr (h : Field) (hh : h ∈ S) (φ : Field) : fieldPairing h φ = ∑ x : Q, h x * restrictTo Q φ x := fieldPairing_eq hh.2 φ
  refine ⟨fun h hh => ?_, fun η hη => ?_⟩
  · obtain ⟨c1, c2⟩ := a1.1 h (hS h hh)
    rw [cutLawTop_ofReal ε g _ hr] at c2
    refine ⟨latticeLawExists_of_cut hr c1, c2, ?_⟩
    have c3 := (b1' Q _ (by fun_prop) (Sources.expBounded_exp_linear fun x : Q => h x)).1
    rw [cutLawTop_ofReal ε g _ hr] at c3
    simpa only [hrestr h hh] using c3
  · filter_upwards [(a1.2 (η / 2) (half_pos hη)).2 _ hN, (a2.2 (η / 2) (half_pos hη)).1, eventually_exp_uniform b1' Q M (half_pos hη), eventually_exp_uniform b2' Q M (half_pos hη),
      tendsto_fst.eventually (lt_mem_nhds hr)] with p d1 d2 d3 d4 hpr h hh
    have e1 := d1 h (hS h hh)
    have e2 := (d2 h (hS h hh)).2
    have e3 := d3 (fun x => h x) fun x => hh.1 x
    have e4 := (d4 (fun x => h x) fun x => hh.1 x).2
    rw [cutLawTop_ofReal ε g _ hpr] at e2 e4
    simp only [hrestr h hh]
    refine ⟨e1.1, ?_, e3.1, ?_⟩
    · have := (abs_sub_le_iff.1 e1.2)
      have := (abs_sub_le_iff.1 e2)
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    · have := (abs_sub_le_iff.1 e3.2)
      have := (abs_sub_le_iff.1 e4)
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end LocalLimits

open LocalLimits

/-- **Lemma 15.1, Local limits with a source** (`l.vol.local`, line 5470). -/
theorem localLimitsWithSource : Phi44Eps.LocalLimitsWithSource.Stmt := by
  intro ε hε g hg r₀ r₁ Q f M hr₀ _ S F
  have hε' : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε.1.le, hε.2⟩
  have hpos : ∀ r ∈ Set.Icc r₀ r₁, 0 < r := fun r hr => hr₀.trans_le hr.1
  refine ⟨fun r hr h hh => (near hε' hg Q f M (hpos r hr)).1 h hh, fun η hη => ?_⟩
  have hK := isCompact_Icc.mem_nhdsSet_prod_of_forall fun r hr => (near hε' hg Q f M (hpos r hr)).2 η hη
  obtain ⟨t, ht, u, hu, htu⟩ := mem_prod_iff.1 hK
  have hcube := Limits.eventually_cube (tendsto_criticalLimit_snd (ε := ε) (g := g)) Q
  filter_upwards [hu, hcube] with q hq hq'
  exact ⟨hq', fun r hr h hh => htu (Set.mk_mem_prod (subset_of_mem_nhdsSet ht hr) hq) h hh⟩

end Phi44Eps.Proofs
