module

public import Phi44Eps.Proofs.S7.Norms.Family
public import Phi44Eps.Proofs.S7.Norms.Jump
public import Phi44Eps.Statements.S7.FlowStatements
import Phi44Eps.Proofs.S5.Limits.Parameters
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Running.Sums
import Phi44Eps.Proofs.S7.Scaled.Reindex
import Phi44Eps.Proofs.S7.Scaled.Weights
import Phi44Eps.Proofs.S7.Series.Decay
import Phi44Eps.Proofs.S7.Smooth.Proof
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The cumulants and the profile near a length

Paper `paper/phi44eps.tex`, lines 2131–2133. By Proposition 7.1, `FlowEquation.partSmooth` with `Q = 0` and the orders `0` and `1`, the cumulants and their derivatives in the length have a common
convergent series as a bound, with an exponential weight. The mean value theorem bounds the difference quotients.
-/

@[expose] public section

open Filter
open scoped ENNReal Topology ContDiff

namespace Phi44Eps.Proofs.NormFlow

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

/-- The susceptibility is finite near a length at which it is finite (line 1056). -/
theorem eventually_finite (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∀ᶠ r in 𝓝 R, cutSusceptibility ε g lam r < ⊤ := by
  have he : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hp.1, hp.2.1.trans (by norm_num)⟩
  have hpos : ∀ᶠ r in 𝓝 R, 0 < r := lt_mem_nhds hR
  have hEq {r : ℝ} (hr : 0 < r) : chiTop ε g lam (ENNReal.ofReal r) = cutSusceptibility ε g lam r := by
    simp only [chiTop, cutKernelTop, ENNReal.ofReal_ne_top, ite_false, ENNReal.toReal_ofReal hr.le]
  have hparam : ParamsConverge (𝓝 R) (fun _ => ε) (fun _ => g) (fun _ => lam) ENNReal.ofReal ε g lam (ENNReal.ofReal R) := by
    refine ⟨hpos.mono fun r hr => ⟨he, hp.2.2, ENNReal.ofReal_pos.2 hr⟩, ⟨he, hp.2.2, ENNReal.ofReal_pos.2 hR⟩,
      tendsto_const_nhds, tendsto_const_nhds, ENNReal.continuous_ofReal.tendsto R, fun _ => tendsto_const_nhds, fun hg => ?_⟩
    simp only [hg, ite_true]
    exact tendsto_const_nhds
  have hfinite := (hEq hR).trans_lt hχ
  have hlim : Tendsto (fun r => chiTop ε g lam (ENNReal.ofReal r)) (𝓝 R) (𝓝 (chiTop ε g lam (ENNReal.ofReal R))) :=
    ((freeLawLimitsParameters ε g lam (ENNReal.ofReal R) hfinite).1 ℝ (𝓝 R) _ _ _ _ hparam).2.2.1.2.1
  filter_upwards [hlim.eventually (gt_mem_nhds hfinite), hpos] with r h1 h2
  exact (hEq h2).symm.trans_lt h1

private theorem exists_larger (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∃ R₁ > R, cutSusceptibility ε g lam R₁ < ⊤ := by
  obtain ⟨R₁, h1, h2⟩ := (((eventually_finite hp hR hχ).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi R ∈ 𝓝[>] R)).exists
  exact ⟨R₁, h2, h1⟩

/-- The weight `e^{c max_i |x_i|}`. -/
noncomputable def expSize {m : ℕ} (c : ℝ) (x : PinnedFamily Site m) : ℝ := Real.exp (c * familyNorm x.1)

/-- The cumulants near the length `R`, with an exponential weight. -/
theorem cumulant_lipFamily (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {n : ℕ} (hn : 1 ≤ n) :
    ∃ c > 0, LipFamily R (expSize c) fun r (x : PinnedFamily Site (2 * n)) => signedCumulant (cutLaw ε g lam r 0) x.1 := by
  obtain ⟨R₁, hR₁, hχ₁⟩ := exists_larger hp hR hχ
  have h0 : 0 < R₁ := hR.trans hR₁
  have hw : IsFlowWindow ε g lam (fun _ => 0) R₁ 1 :=
    ⟨hp, ⟨fun _ => le_rfl, fun _ => rfl, summable_zero⟩, h0, hχ₁, zero_le_one, by simp⟩
  have hdec : DecaysExponentially fun _ => 0 := ⟨1, one_pos, by simp⟩
  obtain ⟨hs, hb⟩ := flowEquationSmooth ε g lam _ R₁ 1 hw one_pos n hn
  have hl : R / 2 ∈ Set.Ioc 0 R₁ := ⟨half_pos hR, (half_lt_self hR).le.trans hR₁.le⟩
  obtain ⟨c₀, -, hc₀, M₀, hM₀, h₀⟩ := hb 0 _ hl
  obtain ⟨c₁, -, hc₁, M₁, hM₁, h₁⟩ := hb 1 _ hl
  refine ⟨min c₀ c₁, lt_min (hc₀ hdec) (hc₁ hdec), fun x => M₀ x + M₁ x, hM₀.add hM₁, ?_⟩
  have hexp (x : PinnedFamily Site (2 * n)) {c : ℝ} (hc : min c₀ c₁ ≤ c) : expSize (min c₀ c₁) x ≤ Real.exp (c * familyNorm x.1) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hc (familyNorm_nonneg _))
  have hmem {r : ℝ} (hr : r ∈ Set.Ioo (R / 2) R₁) : (r, (0 : ℝ)) ∈ Set.Icc (R / 2) R₁ ×ˢ Set.Icc (0 : ℝ) 1 :=
    ⟨⟨hr.1.le, hr.2.le⟩, le_rfl, zero_le_one⟩
  have hb0 (x : PinnedFamily Site (2 * n)) {r : ℝ} (hr : r ∈ Set.Ioo (R / 2) R₁) :
      |signedCumulant (cutLaw ε g lam r 0) x.1| * expSize (min c₀ c₁) x ≤ M₀ x := by
    have h := h₀ _ (hmem hr) x
    rw [norm_iteratedFDerivWithin_zero] at h
    simp only [insertedLaw_zero] at h
    exact (mul_le_mul_of_nonneg_left (hexp x (min_le_left _ _)) (abs_nonneg _)).trans h
  have hM1 (x : PinnedFamily Site (2 * n)) : 0 ≤ M₁ x :=
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (h₁ _ (hmem ⟨half_lt_self hR, hR₁⟩) x)
  have hM0 (x : PinnedFamily Site (2 * n)) : 0 ≤ M₀ x :=
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (h₀ _ (hmem ⟨half_lt_self hR, hR₁⟩) x)
  have hb1 (x : PinnedFamily Site (2 * n)) {r : ℝ} (hr : r ∈ Set.Ioo (R / 2) R₁) :
      |signedCumulant (cutLaw ε g lam r 0) x.1 - signedCumulant (cutLaw ε g lam R 0) x.1| * expSize (min c₀ c₁) x ≤ |r - R| * M₁ x := by
    have he : 0 < Real.exp (c₁ * familyNorm x.1) := Real.exp_pos _
    set V : ℝ × ℝ → ℝ := fun p => signedCumulant (insertedLaw ε g lam p.1 p.2 fun _ => 0) x.1
    set W : Set (ℝ × ℝ) := Set.Ioc 0 R₁ ×ˢ Set.Icc 0 1
    have hsub {t : ℝ} (ht : t ∈ Set.Ioo (R / 2) R₁) : (t, (0 : ℝ)) ∈ W := ⟨⟨(half_pos hR).trans ht.1, ht.2.le⟩, le_rfl, zero_le_one⟩
    have hd (t : ℝ) (ht : t ∈ Set.Ioo (R / 2) R₁) :
        HasDerivWithinAt (fun t => V (t, 0)) (fderivWithin ℝ V W (t, 0) (1, 0)) (Set.Ioo (R / 2) R₁) t := by
      have h1 : HasFDerivWithinAt V (fderivWithin ℝ V W (t, 0)) W (t, 0) :=
        (((hs x.1).differentiableOn (by simp)) _ (hsub ht)).hasFDerivWithinAt
      have h2 : HasDerivWithinAt (fun t : ℝ => (t, (0 : ℝ))) (1, 0) (Set.Ioo (R / 2) R₁) t :=
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt
      exact h1.comp_hasDerivWithinAt t h2 fun s hs => hsub hs
    have hn1 (t : ℝ) (ht : t ∈ Set.Ioo (R / 2) R₁) : ‖fderivWithin ℝ V W (t, 0) (1, 0)‖ ≤ M₁ x / Real.exp (c₁ * familyNorm x.1) := by
      rw [le_div_iff₀ he]
      have h := h₁ _ (hmem ht) x
      have hu : UniqueDiffWithinAt ℝ W (t, 0) := (UniqueDiffOn.prod (uniqueDiffOn_Ioc 0 R₁) (uniqueDiffOn_Icc one_pos)) _ (hsub ht)
      rw [norm_iteratedFDerivWithin_one _ hu] at h
      refine (mul_le_mul_of_nonneg_right ?_ he.le).trans h
      refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
      rw [show ‖((1 : ℝ), (0 : ℝ))‖ = 1 by simp [Prod.norm_def], mul_one]
    have hm := (convex_Ioo (R / 2) R₁).norm_image_sub_le_of_norm_hasDerivWithin_le hd hn1 ⟨half_lt_self hR, hR₁⟩ hr
    simp only [V, insertedLaw_zero, Real.norm_eq_abs] at hm
    calc _ ≤ (M₁ x / Real.exp (c₁ * familyNorm x.1) * |r - R|) * Real.exp (c₁ * familyNorm x.1) :=
          mul_le_mul hm (hexp x (min_le_right _ _)) (Real.exp_pos _).le (by positivity [hM1 x])
      _ = _ := by field_simp
  filter_upwards [Ioo_mem_nhds (half_lt_self hR) hR₁] with r hr x
  exact ⟨(hb0 x hr).trans (le_add_of_nonneg_right (hM1 x)),
    (hb1 x hr).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hM0 x)) (abs_nonneg _))⟩

/-- An exponential weight controls the weight `1 + max_i |x_i|`. -/
theorem size_le_expSize {m : ℕ} {c : ℝ} (hc : 0 < c) (x : PinnedFamily Site m) : size x.1 ≤ (1 + c⁻¹) * expSize c x := by
  have h1 := Real.add_one_le_exp (c * familyNorm x.1)
  have h2 := familyNorm_nonneg x.1
  have h3 : 0 < c⁻¹ := inv_pos.2 hc
  have h4 : c⁻¹ * (c * familyNorm x.1) = familyNorm x.1 := inv_mul_cancel_left₀ hc.ne' _
  have h5 := mul_le_mul_of_nonneg_left h1 h3.le
  have h6 : 0 ≤ c * familyNorm x.1 := by positivity
  unfold size expSize
  linarith

/-- The weights of `μ_{n,R}`. -/
theorem shapeWeight_momentLip (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) {n : ℕ} (hn : 1 ≤ n) :
    MomentLip R fun r => (shapeWeight ε g lam r : (Fin (2 * n) → Site) → ℝ) := by
  obtain ⟨c, hc, h⟩ := cumulant_lipFamily hp hR hχ hn
  obtain ⟨hs, _, _, _, hC, _, _⟩ := runningEquations ε g lam R hp hR hχ
  have h1 := (h.weight (by positivity) (size_le_expSize hc)).smul (fun x => (size_pos x.1).le)
    (Scaled.hasDerivAt_prefactor hR hs.chi_pos hC n).differentiableAt
  have he : (fun r (x : PinnedFamily Site (2 * n)) => shapeWeight ε g lam r x.1) =
      fun r x => Scaled.prefactor ε g lam n r * signedCumulant (cutLaw ε g lam r 0) x.1 := by
    funext r x
    exact Scaled.weight_fin x.1
  unfold MomentLip
  rw [he]
  exact h1

/-- The profile near the length `R`, with an exponential weight. -/
theorem profile_lipFamily (hp : IsFlowParam ε g lam) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) :
    ∃ c > 0, LipFamily R (fun z => Real.exp (c * siteNorm z)) fun r z => profileWeight ε g lam r z := by
  obtain ⟨c, hc, M, hM, h⟩ := cumulant_lipFamily hp hR hχ le_rfl
  obtain ⟨hs, _, _, _, hC, _, _⟩ := runningEquations ε g lam R hp hR hχ
  have hG : LipFamily R (fun z => Real.exp (c * siteNorm z)) fun r z => twoPoint (cutLaw ε g lam r 0) z := by
    refine ⟨fun z => M (FlowSeries.pinnedPair z), hM.comp_injective FlowSeries.pinnedPair_injective, ?_⟩
    have he {r : ℝ} (hr : 0 < r) (z : Site) : signedCumulant (cutLaw ε g lam r 0) (FlowSeries.pinnedPair z).1 = twoPoint (cutLaw ε g lam r 0) z := by
      have h' := (FlowRunning.cumulant_pair hp hr (FlowSeries.pinnedPair z).1).trans
        (FlowRunning.pairMoment_cut hp hr ((FlowSeries.pinnedPair z).1 0) ((FlowSeries.pinnedPair z).1 1))
      change _ = twoPoint _ (z - 0) at h'
      rwa [sub_zero] at h'
    filter_upwards [h, lt_mem_nhds hR] with r h hr z
    have h1 := h (FlowSeries.pinnedPair z)
    simpa only [he hr, he hR, expSize, FlowSeries.familyNorm_pinnedPair] using h1
  refine ⟨c, hc, ?_⟩
  have h1 := hG.smul (fun z => (Real.exp_pos _).le) (hC.differentiableAt.inv hs.chi_pos.ne')
  have he : (fun r z => profileWeight ε g lam r z) = fun r z => (cutChi ε g lam)⁻¹ r * twoPoint (cutLaw ε g lam r 0) z := by
    funext r z
    rw [profileWeight, div_eq_inv_mul, Pi.inv_apply]
  rw [he]
  exact h1

end Phi44Eps.Proofs.NormFlow
