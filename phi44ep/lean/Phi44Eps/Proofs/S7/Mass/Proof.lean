module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FiniteSet.Torus
import Phi44Eps.Proofs.S5.Interaction.Monotone
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S5.Limits.Torus
import Phi44Eps.Proofs.S7.Mass.Torus

/-!
# The mass and the susceptibility

Paper `paper/phi44eps.tex`, lines 1902–1911 (e.flow.mass). The paper integrates by parts on `ℤ³`. Here this is done on the torus of side `N` (`torus_massComparison`), where all sums are finite, and `N → ∞`: by
Lemma 5.8(ii) the susceptibility and `G_N(0)` converge to `χ_R` and `G_R(0)` if `χ_R < ∞`. The lower bound `1 ≤ (λ + d_R + 3g G_R(0)) χ_R` in the limit gives `χ_R > 0`.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace Mass

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem cube_zero {N : ℕ} [NeZero N] : InTorusCube N 0 := FiniteSet.inTorusCube_of_lt fun k => by
  have := NeZero.pos N
  simp only [Pi.zero_apply, abs_zero, mul_zero]
  exact_mod_cast this

private theorem twoPoint_field {N : ℕ} [NeZero N] (ε : ℝ) (g : ℝ≥0∞) (lam : ℝ) (R : ℝ≥0∞) :
    twoPoint (torusFieldLaw N ε g lam R 0) 0 = twoPoint (torusCutLawTop N ε g lam R 0) 0 := by
  have h := Limits.spinMoment_torusFieldLaw (N := N) (ε := ε) (g := g) (lam := lam) (R := R) univ (x := fun _ : Fin 2 => 0) fun _ _ => cube_zero
  simpa only [twoPoint, spinMoment, Fin.prod_univ_two, FiniteSet.torusProj_zero] using h

private theorem chi_field {N : ℕ} [NeZero N] {R : ℝ≥0∞} (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) :
    (lawSusceptibility (torusFieldLaw N ε g lam R 0)).toReal = ∑ x, twoPoint (torusCutLawTop N ε g lam R 0) x := by
  have h (x : TorusSite N) : 0 ≤ twoPoint (torusCutLawTop N ε g lam R 0) x := FiniteSet.torus_pairMoment_nonneg hε hgb hR 0 x
  rw [Limits.lawSusceptibility_torusFieldLaw, ← ENNReal.ofReal_sum_of_nonneg fun x _ => h x, ENNReal.toReal_ofReal (sum_nonneg fun x _ => h x)]

/-- The susceptibility and `G(0)` on the tori of side `m + 1` converge to those on `ℤ³`. -/
private theorem limits (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    Tendsto (fun m : ℕ => ∑ x, twoPoint (torusCutLawTop (m + 1) ε g lam (ENNReal.ofReal R) 0) x) atTop (𝓝 (cutChi ε g lam R)) ∧
    Tendsto (fun m : ℕ => twoPoint (torusCutLawTop (m + 1) ε g lam (ENNReal.ofReal R) 0) 0) atTop (𝓝 (twoPoint (cutLaw ε g lam R 0) 0)) := by
  have hR' := ENNReal.ofReal_pos.2 hR
  have hp : ParamsConverge atTop (fun _ : ℕ => ε) (fun _ => g) (fun _ => lam) (fun _ => ENNReal.ofReal R) ε g lam (ENNReal.ofReal R) :=
    ⟨.of_forall fun _ => ⟨hε, hgb, hR'⟩, ⟨hε, hgb, hR'⟩, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, fun _ => tendsto_const_nhds,
      fun hg => by simpa only [hg, ite_true] using tendsto_const_nhds⟩
  rw [← chiTop_ofReal ε g lam hR] at hχ
  obtain ⟨-, h1, h2⟩ := ((freeLawLimitsParameters ε g lam _ hχ).1 _ _ _ _ _ _ hp).2.2.2 (fun m => m + 1) (tendsto_add_atTop_nat 1)
  rw [← chiTop_eq_lawSusceptibility] at h1
  constructor
  · have h := (ENNReal.tendsto_toReal hχ.ne).comp h1
    rw [chiTop_ofReal ε g lam hR] at h
    exact h.congr fun m => chi_field hε hgb hR'
  · rw [cutLawTop_ofReal ε g lam hR] at h2
    have h3 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun m => ENNReal.le_tsum (0 : Site)
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
    simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero, twoPoint_field] at h4
    exact tendsto_iff_norm_sub_tendsto_zero.2 (by simpa only [Real.norm_eq_abs] using h4)

end Mass

/-- **The mass and the susceptibility** (e.flow.mass, line 1909). -/
theorem massComparison : Phi44Eps.MassComparison.Stmt := by
  rintro ε g lam R ⟨h0, h1, hgb⟩ ht hR hχ
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨h0, h1.trans (by norm_num)⟩
  obtain ⟨hl1, hl2⟩ := Mass.limits hε hgb hR hχ
  have hle : (lam + cutMass ε R + g.toReal * twoPoint (cutLaw ε g lam R 0) 0) * cutChi ε g lam R ≤ 1 :=
    le_of_tendsto (((hl2.const_mul _).const_add _).mul hl1) (.of_forall fun m => (Mass.torus_massComparison (N := m + 1) hε hgb ht hR).1)
  have hge : 1 ≤ (lam + cutMass ε R + 3 * g.toReal * twoPoint (cutLaw ε g lam R 0) 0) * cutChi ε g lam R :=
    ge_of_tendsto (((hl2.const_mul _).const_add _).mul hl1) (.of_forall fun m => (Mass.torus_massComparison (N := m + 1) hε hgb ht hR).2)
  have hpos : 0 < cutChi ε g lam R := by
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun h => ?_
    rw [← h, mul_zero] at hge
    exact absurd hge (by norm_num)
  refine ⟨?_, hpos, (le_div_iff₀ hpos).2 hle, (div_le_iff₀ hpos).2 hge⟩
  have hJ := ((interactionIncreases ε hε lam).1 _ (ENNReal.ofReal_pos.2 hR)).1
  have h := (freeStateLimit g (-lam) _ hgb hJ).1
  simpa only [LatticeLawExists, cutInteraction, cutKernelTop, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hR.le] using h

end Phi44Eps.Proofs
