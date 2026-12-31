module

public import Phi44Eps.Statements.S5.LimitStatements
import Phi44Eps.Proofs.S5.CumulantSigns.Proof
import Phi44Eps.Proofs.S5.FiniteSet.Decay
import Phi44Eps.Proofs.S5.FiniteSet.Groups
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeInequalities.Inequalities
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Limits.Family
import Phi44Eps.Proofs.S5.Limits.Lattice
import Phi44Eps.Proofs.S5.Limits.Rows
import Phi44Eps.Proofs.S5.Limits.Sums
import Phi44Eps.Proofs.S5.Limits.Torus

/-!
# Lemma 5.8(ii): convergent parameters

Paper `paper/phi44eps.tex`, lines 1032–1036 and 1043–1054. The convergence of the moments, of the susceptibility and of the covariances is `LimitFamily.converges`, for free states and for tori. "If `R < ∞`, then
(e.ferro.decay) holds uniformly in `k`, and dominated convergence gives (e.ferro.limit)": Lemma 5.7(ii) with `R₁ = R + 1` and `C_χ = χ_R + 1` has constants `c`, `C` that do not depend on the family, and
(e.ferro.limit) holds with `c/2`.

* `freeLawLimitsParameters`: the target.
-/

public section

open Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Limits

/-- One term of a sum with an exponential weight. -/
private theorem abs_le_of_weight {V C t : ℝ} (hV : 0 ≤ V) (h : ENNReal.ofReal V * ENNReal.ofReal (Real.exp t) ≤ ENNReal.ofReal C) :
    |V| ≤ |C| * Real.exp (-t) := by
  rw [← ENNReal.ofReal_mul hV] at h
  have h1 := (ENNReal.ofReal_le_ofReal_iff (abs_nonneg C)).1 (h.trans (ENNReal.ofReal_le_ofReal (le_abs_self C)))
  rwa [abs_of_nonneg hV, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]

/-- The conclusion of Lemma 5.7(ii) with the constants `c`, `C`, for the parameters with `R ≤ R₁` and `χ_R ≤ C_χ`. -/
@[expose] def DecayWith (R₁ Cchi : ℝ) (n : ℕ) (c C : ℝ) : Prop :=
  ∀ ε ∈ Set.Icc (0 : ℝ) (1 / 5), ∀ (g : ℝ≥0∞) (lam R : ℝ), IsFerroParam g (-lam) → 0 < R → R ≤ R₁ → cutSusceptibility ε g lam R ≤ ENNReal.ofReal Cchi →
    LatticeLawExists ε g lam (cutKernel ε R) 0 ∧
    cumulantDecaySum (cutLaw ε g lam R 0) n c ≤ ENNReal.ofReal C ∧
    ∀ (N : ℕ) [NeZero N], C ≤ N → torusCumulantDecaySum (torusCutLaw N ε g lam R 0) n c ≤ ENNReal.ofReal C

section Decay

variable {R₁ Cchi c C : ℝ} {n : ℕ} (H : DecayWith R₁ Cchi n c C) (hn : 1 ≤ n) {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5))
  (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hRt : R < ⊤) (hR₁ : R.toReal ≤ R₁) (hχ : chiTop ε g lam R ≤ ENNReal.ofReal Cchi)
include H hn hε hgb hR hRt hR₁ hχ

private theorem abs_cumulant_lattice_le (x : PinnedFamily Site (2 * n)) :
    |signedCumulant (cutLawTop ε g lam R 0) x.1| ≤ |C| * Real.exp (-(c * familyNorm x.1)) := by
  have hR' : 0 < R.toReal := ENNReal.toReal_pos hR.ne' hRt.ne
  have hV := (freeStateCumulantSigns g (-lam) _ hgb (isInteractionKernel_cutInteraction hε lam hR)).2.2 (Fin (2 * n)) x.1 (by simp) (by simp; omega)
  have e1 := cutLawTop_ofReal ε g lam hR' 0
  have e2 := chiTop_ofReal ε g lam hR'
  rw [ENNReal.ofReal_toReal hRt.ne] at e1 e2
  have h1 := (H ε hε g lam R.toReal hgb hR' hR₁ (e2 ▸ hχ)).2.1
  rw [← e1] at h1
  exact abs_le_of_weight hV ((ENNReal.le_tsum (f := fun x : PinnedFamily Site (2 * n) =>
    ENNReal.ofReal (signedCumulant (cutLawTop ε g lam R 0) x.1) * ENNReal.ofReal (Real.exp (c * familyNorm x.1))) x).trans h1)

private theorem abs_cumulant_torus_le {N : ℕ} [NeZero N] (hN : C ≤ N) (x : PinnedFamily Site (2 * n)) :
    |signedCumulant (torusFieldLaw N ε g lam R 0) x.1| ≤ |C| * Real.exp (-(c * familyNorm x.1)) := by
  by_cases hx : ∀ j, InTorusCube N (x.1 j)
  swap
  · obtain ⟨j, hj⟩ := not_forall.1 hx
    rw [signedCumulant_torusFieldLaw_of_notMem hj, abs_zero]
    positivity
  have hR' : 0 < R.toReal := ENNReal.toReal_pos hR.ne' hRt.ne
  let y : PinnedFamily (TorusSite N) (2 * n) := ⟨fun j => torusProj N (x.1 j), fun j hj => by simp only [x.2 j hj, FiniteSet.torusProj_zero]⟩
  have hV : 0 ≤ signedCumulant (torusCutLawTop N ε g lam R 0) y.1 :=
    ((cumulantSigns (TorusSite N) g (Fin (2 * n)) y.1 (by simp) (by simp; omega)).1 (-lam) _ hgb (((interactionIncreases ε hε lam).2.2 N).1 R hR)).2
  have e1 : torusCutLawTop N ε g lam R 0 = torusCutLaw N ε g lam R.toReal 0 := by simp only [torusCutLawTop, torusCutKernelTop, hRt.ne, ite_false]
  have e2 := chiTop_ofReal ε g lam hR'
  rw [ENNReal.ofReal_toReal hRt.ne] at e2
  have h1 := (H ε hε g lam R.toReal hgb hR' hR₁ (e2 ▸ hχ)).2.2 N hN
  rw [← e1] at h1
  have e3 : torusFamilyNorm y.1 = familyNorm x.1 := iSup_congr fun j => FiniteSet.torusNorm_of_cube (hx j)
  rw [signedCumulant_torusFieldLaw hx, ← e3]
  exact abs_le_of_weight hV ((ENNReal.le_tsum (f := fun x : PinnedFamily (TorusSite N) (2 * n) =>
    ENNReal.ofReal (signedCumulant (torusCutLawTop N ε g lam R 0) x.1) * ENNReal.ofReal (Real.exp (c * torusFamilyNorm x.1))) y).trans h1)

end Decay

private theorem tsum_exp_familyNorm_lt_top {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    ∑' x : PinnedFamily Site (2 * n), ENNReal.ofReal (Real.exp (-(c * familyNorm x.1))) < ⊤ := by
  have hm : 0 < 2 * n := by omega
  have hm' : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast hm
  exact (FiniteSet.tsum_pinned_exp_le siteNorm hm hc.le).trans_lt (ENNReal.pow_lt_top (FiniteSet.tsum_exp_siteNorm_lt_top (div_pos hc hm')))

end Limits

open Limits

/-- **Lemma 5.8(ii)** (`l.ferro.limit`, line 1028). -/
theorem freeLawLimitsParameters : Phi44Eps.FreeLawLimits.partParameters.Stmt := by
  intro ε g lam R hχ
  refine ⟨fun ι l εs gs lams Rs h => ?_, fun hRt n hn => ?_⟩
  · have hex {ε : ℝ} {g : ℝ≥0∞} {lam : ℝ} {R : ℝ≥0∞} (hp : ε ∈ Set.Icc (0 : ℝ) (1 / 5) ∧ IsFerroParam g (-lam) ∧ 0 < R) : CutLawTopExists ε g lam R 0 :=
      (freeStateLimit g (-lam) _ hp.2.1 (isInteractionKernel_cutInteraction hp.1 lam hp.2.2)).1
    exact ⟨hex h.2.1, h.1.mono fun i hi => hex hi, (limitFamily_lattice h).converges h hχ, fun Ns _ hN => (limitFamily_torus h hN).converges h hχ⟩
  · obtain ⟨c, hc, C, H⟩ := finiteSetTestDecay (R.toReal + 1) ((chiTop ε g lam R).toReal + 1) n hn
    have hχC : chiTop ε g lam R < ENNReal.ofReal ((chiTop ε g lam R).toReal + 1) :=
      (ENNReal.lt_ofReal_iff_toReal_lt hχ.ne).2 (lt_add_one _)
    refine ⟨c / 2, half_pos hc, fun ι l εs gs lams Rs h => ?_⟩
    obtain ⟨hε, hgb, hR⟩ := h.2.1
    have hsum := tsum_exp_familyNorm_lt_top hn (half_pos hc)
    have hW := abs_cumulant_lattice_le H hn hε hgb hR hRt (lt_add_one _).le hχC.le
    have hRs := h.2.2.2.2.1
    -- the parameters are eventually in the range of the constants
    have hev : ∀ᶠ i in l, Rs i < ⊤ ∧ (Rs i).toReal ≤ R.toReal + 1 ∧
        chiTop (εs i) (gs i) (lams i) (Rs i) ≤ ENNReal.ofReal ((chiTop ε g lam R).toReal + 1) := by
      filter_upwards [hRs.eventually_lt_const hRt, ((ENNReal.tendsto_toReal hRt.ne).comp hRs).eventually_le_const (lt_add_one _),
        ((limitFamily_lattice h).tendsto_susceptibility h hχ).eventually_le_const hχC] with i h1 h2 h3
      exact ⟨h1, h2, h3⟩
    refine ⟨?_, fun Ns _ hN => ?_⟩
    · exact tendsto_tsum_weighted hsum ((h.1.and hev).mono fun i hi =>
        abs_cumulant_lattice_le H hn hi.1.1 hi.1.2.1 hi.1.2.2 hi.2.1 hi.2.2.1 hi.2.2.2) hW fun x => (limitFamily_lattice h).tendsto_signedCumulant h hχ x.1
    · exact tendsto_tsum_weighted hsum (((h.1.and hev).and ((tendsto_natCast_atTop_atTop.comp hN).eventually_ge_atTop C)).mono fun i hi =>
        abs_cumulant_torus_le H hn hi.1.1.1 hi.1.1.2.1 hi.1.1.2.2 hi.1.2.1 hi.1.2.2.1 hi.1.2.2.2 hi.2) hW
        fun x => (limitFamily_torus h hN).tendsto_signedCumulant h hχ x.1

end Phi44Eps.Proofs
