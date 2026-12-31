module

public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S5.FiniteSet.Decay
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S5.FreeLaws.Coupling
import Phi44Eps.Proofs.S7.Flow.Signs
import Phi44Eps.Proofs.S7.Series.Decay
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S7.Series.Proof
import Phi44Eps.Proofs.S7.Series.Trees

/-!
# All series of Section 7 converge

Paper `paper/phi44eps.tex`, Section 7 (used without a remark in Lemmas 7.3 to 7.11). The contacts and the joins are the sums of Proposition 7.1 with `Q = 0`, the sums of the cumulants converge by Lemma 5.7(ii), and
`χ_R, g_R > 0` by line 861. The weights of `P_R` have an exponential moment by Lemma 5.7(ii) for `n = 1`; those of `η_R` have one, since the contact `𝒞μ_{2,R}` has one. So the sums over the trees converge
(`Trees.lean`).

* `shapeSeries`: the target.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs

namespace FlowSeries

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem window_zero (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) : IsFlowWindow ε g lam (fun _ => 0) R 0 :=
  ⟨hp, ⟨fun _ => le_rfl, fun _ => rfl, summable_zero⟩, hR, hχ, le_rfl, by simp⟩

/-- The sums of Proposition 7.1 for the law `E_R` and the kernel `K_R`. -/
private theorem exists_sums (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {n : ℕ} (hn : 1 ≤ n) : ∃ c > 0,
    (Summable fun p : PinnedFamily Site (2 * n) × Site × Site =>
      smoothingKernel R (p.2.1 - p.2.2) * signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite p.1.1 p.2.1) p.2.2) * Real.exp (c * familyNorm p.1.1)) ∧
    Summable fun p : PinnedFamily Site (2 * n) × Site × Site =>
      smoothingKernel R (p.2.1 - p.2.2) * insertionPairs (cutLaw ε g lam R 0) p.1.1 p.2.1 p.2.2 * Real.exp (c * familyNorm p.1.1) := by
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, by linarith [hp.2.1]⟩
  obtain ⟨c, -, hc, M, hM, h⟩ := flowEquationSeries ε g lam (fun _ => 0) R 0 (window_zero hp hR hχ) R ⟨hR, le_rfl⟩ n hn
  have h1 (x : PinnedFamily Site (2 * n)) (a b : Site) := h R ⟨le_rfl, le_rfl⟩ 0 ⟨le_rfl, le_rfl⟩ _ (Or.inr rfl) x a b
  simp only [insertedLaw_zero] at h1
  have hF := flowFactor_pos hε hR
  set F := alphaExp ε * cutMass ε R
  have key {u : PinnedFamily Site (2 * n) × Site × Site → ℝ} (hu : ∀ p, |flowKernel ε R (p.2.1 - p.2.2)| * |u p| * Real.exp (c * familyNorm p.1.1) ≤ M p) :
      Summable fun p => smoothingKernel R (p.2.1 - p.2.2) * u p * Real.exp (c * familyNorm p.1.1) := by
    refine (Summable.of_norm_bounded (f := fun p => flowKernel ε R (p.2.1 - p.2.2) * u p * Real.exp (c * familyNorm p.1.1)) hM fun p => ?_).mul_left F⁻¹ |>.congr
      fun p => ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp]
      exact hu p
    · have e : flowKernel ε R (p.2.1 - p.2.2) = F * smoothingKernel R (p.2.1 - p.2.2) := rfl
      rw [e, mul_assoc F, mul_assoc F, inv_mul_cancel_left₀ hF.ne']
  refine ⟨c, hc ⟨1, one_pos, by simp⟩, key fun p => ?_, key fun p => ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (Real.exp_pos _).le) (h1 p.1 p.2.1 p.2.2)
    exact le_add_of_nonneg_left (abs_nonneg _)
  · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (Real.exp_pos _).le) (h1 p.1 p.2.1 p.2.2)
    exact le_add_of_nonneg_right (abs_nonneg _)

private theorem summable_rate_mono {f : Site → ℝ} {c c' : ℝ} (hc : c' ≤ c) (h : Summable fun z => f z * Real.exp (c * siteNorm z)) :
    Summable fun z => f z * Real.exp (c' * siteNorm z) := by
  refine Summable.of_norm_bounded h.abs fun z => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, Real.abs_exp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (FiniteSet.siteNorm_nonneg z))) (abs_nonneg _)

/-- The weights of the contact `𝒞μ_{2,R}` have an exponential moment. -/
private theorem summable_contact {c : ℝ} (h : Summable fun p : PinnedFamily Site (2 * 1) × Site × Site =>
      smoothingKernel R (p.2.1 - p.2.2) * signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite p.1.1 p.2.1) p.2.2) * Real.exp (c * familyNorm p.1.1)) :
    Summable fun z : Site => contactShape R (shapeWeight ε g lam R) (![0, z] : Fin 2 → Site) * Real.exp (c * siteNorm z) := by
  have hinj : Function.Injective fun p : Site × Site × Site => (pinnedPair p.1, p.2) := by
    rintro ⟨z, p⟩ ⟨z', p'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (pinnedPair_injective h1) h2
  have h1 := (h.comp_injective hinj).prod
  simp only [Function.comp_apply, familyNorm_pinnedPair, tsum_mul_right] at h1
  let A : ℝ := R ^ (((Fintype.card (Option (Option (Fin 2))) / 2 : ℕ) : ℝ) * alphaExp ε - 3 * (((Fintype.card (Option (Option (Fin 2))) / 2 : ℕ) : ℝ) - 1)) /
    cutChi ε g lam R ^ (2 * (Fintype.card (Option (Option (Fin 2))) / 2))
  refine (h1.mul_left (R ^ 3 * A)).congr fun z => ?_
  have h2 : contactShape R (shapeWeight ε g lam R) (![0, z] : Fin 2 → Site) = R ^ 3 * A * ∑' p : Site × Site, smoothingKernel R (p.1 - p.2) *
      signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite (![0, z] : Fin 2 → Site) p.1) p.2) := by
    rw [contactShape, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    simp only [shapeWeight, A]
    ring
  rw [h2]
  exact (mul_assoc _ _ _).symm

end FlowSeries

open FlowSeries

/-- **All series of Section 7 converge.** -/
theorem shapeSeries : Phi44Eps.ShapeSeries.Stmt := by
  intro ε g lam R hp hR hχ
  have hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, by linarith [hp.2.1]⟩
  have hgb := hp.2.2
  have hJ := isInteractionKernel_cutKernel hε lam hR
  obtain ⟨hχ0, -, hg0⟩ := runningCouplingPositive ε hε g lam R hgb hR hχ
  have hdec (n : ℕ) (hn : 1 ≤ n) : ∃ c > 0, LatticeLawExists ε g lam (cutKernel ε R) 0 ∧ cumulantDecaySum (cutLaw ε g lam R 0) n c ≠ ⊤ := by
    obtain ⟨c, hc, C, h⟩ := finiteSetTestDecay R (cutSusceptibility ε g lam R).toReal n hn
    have h1 := h ε hε g lam R hgb hR le_rfl (ENNReal.ofReal_toReal hχ.ne).ge
    exact ⟨c, hc, h1.1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1.2.1⟩
  -- the profile
  have hG0 (z : Site) : 0 ≤ twoPoint (cutLaw ε g lam R 0) z := by
    have h := FlowEquations.free_nonneg (ι := Fin 2) hgb hJ (by simp) (by simp) ![0, z]
    rwa [FlowEquations.free_pair hgb hJ] at h
  have hG : HasSum (twoPoint (cutLaw ε g lam R 0)) (cutChi ε g lam R) := by
    have h := ENNReal.hasSum_toReal (f := fun z => ENNReal.ofReal (twoPoint (cutLaw ε g lam R 0) z)) hχ.ne
    rw [← ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top] at h
    simp only [ENNReal.toReal_ofReal (hG0 _)] at h
    exact h
  have hprof : (∀ x, 0 ≤ profileWeight ε g lam R x) ∧ HasSum (profileWeight ε g lam R) 1 := by
    refine ⟨fun x => div_nonneg (hG0 x) hχ0.le, ?_⟩
    have h := hG.div_const (cutChi ε g lam R)
    rwa [div_self hχ0.ne'] at h
  -- one rate for `P_R` and `η_R`
  obtain ⟨c₁, hc₁, hex, h₁⟩ := hdec 1 le_rfl
  have hP : Summable fun z => profileWeight ε g lam R z * Real.exp (c₁ * siteNorm z) := by
    have h := tsum_twoPoint_ne_top hgb hJ h₁
    simp only [ofReal_mul_expWeight] at h
    refine (((ENNReal.summable_toReal h).congr fun z => ENNReal.toReal_ofReal (mul_nonneg (hG0 z) (Real.exp_pos _).le)).div_const (cutChi ε g lam R)).congr fun z => ?_
    rw [profileWeight]
    exact mul_div_right_comm _ _ _
  obtain ⟨c₂, hc₂, h₂, -⟩ := exists_sums hp hR hχ le_rfl
  set c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  have hP' := summable_rate_mono (min_le_left c₁ c₂) hP
  have hη : Summable fun z => profileDefect ε g lam R z * Real.exp (c * siteNorm z) := by
    refine ((hP'.mul_left (massLoop ε g lam R)).sub ((summable_rate_mono (min_le_right c₁ c₂) (summable_contact h₂)).mul_left
      (alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 / 2))).congr fun z => ?_
    rw [profileDefect]
    ring
  have hq {q : Site → ℝ} (h : q = profileWeight ε g lam R ∨ q = profileDefect ε g lam R) : Summable fun z => q z * Real.exp (c * siteNorm z) := by
    rcases h with rfl | rfl
    · exact hP'
    · exact hη
  refine ⟨hex, hχ, hχ0, hg0, hprof, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun m q hm h => ?_, fun m B q₀ q hm _ _ h0 h => ?_⟩
  · have hV (x : Fin (2 * n) → Site) : 0 ≤ signedCumulant (cutLaw ε g lam R 0) x := FlowEquations.free_nonneg hgb hJ (by simp) (by simp; omega) x
    obtain ⟨c, hc, -, h⟩ := hdec n hn
    refine ⟨hV, c, hc, (ENNReal.summable_toReal h).congr fun x => ?_⟩
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hV _), ENNReal.toReal_ofReal (Real.exp_pos _).le]
  · obtain ⟨c, hc, h, -⟩ := exists_sums hp hR hχ hn
    exact ⟨c, hc, h⟩
  · obtain ⟨c, hc, -, h⟩ := exists_sums hp hR hχ hn
    exact ⟨c, hc, h⟩
  · exact ⟨c / 2, half_pos hc, summable_star hm hc.le fun i => hq (h i)⟩
  · exact ⟨c / 2, half_pos hc, summable_pair hm hc.le B (hq h0) fun i => hq (h i)⟩

end Phi44Eps.Proofs
