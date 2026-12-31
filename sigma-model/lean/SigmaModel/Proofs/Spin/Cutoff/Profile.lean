module

public import SigmaModel.Defs.Spin.Harmonic
public import Mathlib.Analysis.Calculus.MeanValue

/-! The smooth chord product for `SpinCutoff.Stmt`, L3406–L3411. -/

public section

namespace SigmaModel.SpinCutoffBounds

open Set Filter
open scoped Topology NNReal

private noncomputable def bondFactor {S : Finset Lattice} {n : ℕ}
    (χ : ℝ → ℝ) (d : ℝ) (e : S × S) (p : S → Amb n) : ℝ :=
  χ (‖p e.2 - p e.1‖ / d)

private theorem bondFactor_smooth {S : Finset Lattice} {n : ℕ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hone : ∀ x ≤ 1, χ x = 1) (d : ℝ) (e : S × S) :
    ContDiff ℝ 1 (bondFactor (n := n) χ d e) := by
  let w : (S → Amb n) → Amb n := fun p => p e.2 - p e.1
  have hw : ContDiff ℝ 1 w := (contDiff_apply ℝ _ e.2).sub (contDiff_apply ℝ _ e.1)
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : w p = 0
  · have hc : Continuous (fun z => ‖w z‖ / d) := hw.continuous.norm.div_const d
    have he : ∀ᶠ z in 𝓝 p, ‖w z‖ / d < 1 :=
      hc.continuousAt.eventually_lt continuousAt_const (by simp [hp])
    exact contDiffAt_const.congr_of_eventuallyEq (he.mono fun z hz => hone _ hz.le)
  · exact hχ.contDiffAt.comp p ((hw.contDiffAt.norm ℝ hp).div_const d)

theorem cutoff_smooth {S : Finset Lattice} {n : ℕ} {χ : ℝ → ℝ} {b : ℝ}
    (hχ : ContDiff ℝ 1 χ) (hone : ∀ x ≤ 1, χ x = 1) :
    ContDiff ℝ 1 (spinChordCutoff (n := n) (S := S) χ b) :=
  contDiff_prod fun e _ => bondFactor_smooth hχ hone _ e

theorem profile_lipschitz {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hone : ∀ x ≤ 1, χ x = 1) (hzero : ∀ x ≥ 2, χ x = 0) :
    ∃ M : ℝ≥0, LipschitzWith M χ := by
  have hc : Continuous (fun x => ‖deriv χ x‖) :=
    (hχ.continuous_deriv (by simp)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (f := fun x => ‖deriv χ x‖) (K := Icc (1 : ℝ) 2) hc.continuousOn
  refine ⟨⟨max M 0, le_max_right _ _⟩,
    lipschitzWith_of_nnnorm_deriv_le (hχ.differentiable (by simp)) ?_⟩
  intro x
  change ‖deriv χ x‖ ≤ max M 0
  by_cases h : x ∈ Icc (1 : ℝ) 2
  · exact (hM ⟨x, h, rfl⟩).trans (le_max_left _ _)
  have hz : deriv χ x = 0 := by
    by_cases hx : x < 1
    · have he : ∀ᶠ y in 𝓝 x, y < 1 := gt_mem_nhds hx
      exact ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
        (he.mono fun y hy => hone y hy.le)).deriv
    · have hx' : 2 < x := lt_of_not_ge fun hx' => h ⟨le_of_not_gt hx, hx'⟩
      have he : ∀ᶠ y in 𝓝 x, 2 < y := lt_mem_nhds hx'
      exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (he.mono fun y hy => hzero y hy.le)).deriv
  simp [hz]

theorem cutoff_range {S : Finset Lattice} {n : ℕ} {χ : ℝ → ℝ} {b : ℝ}
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (p : S → Amb n) :
    0 ≤ spinChordCutoff χ b p ∧ spinChordCutoff χ b p ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (hχ _).1,
    Finset.prod_le_one₀ (fun _ _ => (hχ _).1) fun _ _ => (hχ _).2⟩

theorem cutoff_eventually_zero {S : Finset Lattice} {n : ℕ} {χ : ℝ → ℝ} {b : ℝ}
    (hzero : ∀ x ≥ 2, χ x = 0) (hd : 0 < spinNoise b * Real.log b ^ 2)
    {p : S → Amb n} {e : S × S} (he : e ∈ spinBonds S)
    (hp : 2 * (spinNoise b * Real.log b ^ 2) < ‖p e.2 - p e.1‖) :
    spinChordCutoff χ b =ᶠ[𝓝 p] 0 := by
  have hc : Continuous (fun z : S → Amb n => ‖z e.2 - z e.1‖) :=
    ((continuous_apply e.2).sub (continuous_apply e.1)).norm
  have hh := continuousAt_const.eventually_lt hc.continuousAt hp
  filter_upwards [hh] with z hz
  exact Finset.prod_eq_zero he (hzero _ ((le_div_iff₀ hd).2 hz.le))

theorem cutoff_test_smooth {S : Finset Lattice} {n l : ℕ} {χ : ℝ → ℝ} {b : ℝ}
    (hcut : ContDiff ℝ 1 (spinChordCutoff (n := n) (S := S) χ b))
    (hzero : ∀ x ≥ 2, χ x = 0) (hd : 0 < spinNoise b * Real.log b ^ 2)
    {F : (S → Amb n) → Tensor n l} (hF : SpinTestNear b F) :
    ∃ U : Set (S → Amb n), IsOpen U ∧
      ContDiffOn ℝ 1 (fun p => spinChordCutoff χ b p • F p) U ∧
      ∀ q : Config S n, Bg.ambientConfig q ∈ U := by
  obtain ⟨V, hV, hFV, hmem⟩ := hF
  let W : Set (S → Amb n) :=
    ⋃ e ∈ spinBonds S, {p | 2 * (spinNoise b * Real.log b ^ 2) < ‖p e.2 - p e.1‖}
  have hW : IsOpen W := isOpen_iUnion fun e => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const ((continuous_apply e.2).sub (continuous_apply e.1)).norm
  have outside (p : S → Amb n) (hp : p ∈ W) :
      (fun p => spinChordCutoff χ b p • F p) =ᶠ[𝓝 p] 0 := by
    simp only [W, mem_iUnion, mem_ofPred_eq] at hp
    obtain ⟨e, he, hl⟩ := hp
    exact (cutoff_eventually_zero hzero hd he hl).mono fun p hp => by
      change spinChordCutoff χ b p • F p = 0
      rw [show spinChordCutoff χ b p = 0 from hp, zero_smul]
  refine ⟨V ∪ W, hV.union hW, (hV.union hW).contDiffOn_iff.mpr ?_, ?_⟩
  · rintro p (hp | hp)
    · exact hcut.contDiffAt.smul (hFV.contDiffAt (hV.mem_nhds hp))
    · exact contDiffAt_const.congr_of_eventuallyEq (outside p hp)
  · intro q
    by_cases hq : spinGood b 3 q
    · exact Or.inl (hmem q hq)
    · right
      simp only [spinGood, not_forall, not_le] at hq
      obtain ⟨e, he, hl⟩ := hq
      simp only [W, mem_iUnion, mem_ofPred_eq]
      exact ⟨e, he, lt_trans (by nlinarith only [hd]) hl⟩

private theorem bond_line_lipschitz {S : Finset Lattice} {n : ℕ} {χ : ℝ → ℝ}
    {M : ℝ≥0} (hM : LipschitzWith M χ) {d : ℝ} (hd : 0 < d)
    (p v : S → Amb n) (e : S × S) :
    LipschitzWith ⟨2 * (M : ℝ) * ‖v‖ / d, by positivity⟩
      (fun t : ℝ => bondFactor χ d e (p + t • v)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  let w (t : ℝ) : Amb n := p e.2 - p e.1 + t • (v e.2 - v e.1)
  have hw (t : ℝ) : (p + t • v) e.2 - (p + t • v) e.1 = w t := by
    simp only [Pi.add_apply, Pi.smul_apply, w, smul_sub]
    abel
  have hdiff : w x - w y = (x - y) • (v e.2 - v e.1) := by simp [w, sub_smul]
  have hv : ‖v e.2 - v e.1‖ ≤ 2 * ‖v‖ := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))
  change dist (χ (‖(p + x • v) e.2 - (p + x • v) e.1‖ / d))
    (χ (‖(p + y • v) e.2 - (p + y • v) e.1‖ / d)) ≤ _
  rw [hw, hw]
  calc
    _ ≤ (M : ℝ) * dist (‖w x‖ / d) (‖w y‖ / d) := hM.dist_le_mul _ _
    _ = (M : ℝ) * (|‖w x‖ - ‖w y‖| / d) := by
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hd]
    _ ≤ (M : ℝ) * (‖w x - w y‖ / d) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hd.le) M.coe_nonneg
    _ ≤ _ := by
      rw [hdiff, norm_smul, Real.dist_eq, Real.norm_eq_abs]
      calc
        _ ≤ (M : ℝ) * (|x - y| * (2 * ‖v‖) / d) := by gcongr
        _ = _ := by change _ = (2 * (M : ℝ) * ‖v‖ / d) * |x - y|; ring

theorem cutoff_differential_le {S : Finset Lattice} {n : ℕ}
    {χ : ℝ → ℝ} {b : ℝ} {M : ℝ≥0} (hM : LipschitzWith M χ)
    (hχ : ContDiff ℝ 1 χ) (hone : ∀ x ≤ 1, χ x = 1)
    (hr : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1) (hd : 0 < spinNoise b * Real.log b ^ 2)
    (p v : S → Amb n) :
    ‖fderiv ℝ (spinChordCutoff χ b) p v‖ ≤
      (spinBonds S).card * (2 * (M : ℝ) * ‖v‖ / (spinNoise b * Real.log b ^ 2)) := by
  classical
  let d := spinNoise b * Real.log b ^ 2
  have line : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa only [id_eq, one_smul, zero_add, Pi.add_def] using
      (hasDerivAt_const 0 p).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have hl {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (G : (S → Amb n) → E) (hG : DifferentiableAt ℝ G p) :
      HasDerivAt (fun t : ℝ => G (p + t • v)) (fderiv ℝ G p v) 0 := by
    simpa only [zero_smul, add_zero, Function.comp_def] using
      (show HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • v) by
        simpa only [zero_smul, add_zero] using hG.hasFDerivAt).comp_hasDerivAt 0 line
  have factor (e : S × S) :=
    hl (bondFactor χ d e) ((bondFactor_smooth hχ hone d e).differentiable (by simp) p)
  have hf (e : S × S) :
      ‖fderiv ℝ (bondFactor χ d e) p v‖ ≤ 2 * (M : ℝ) * ‖v‖ / d := by
    rw [← (factor e).deriv]
    exact norm_deriv_le_of_lipschitz (bond_line_lipschitz hM hd p v e)
  have hp := HasDerivAt.fun_finsetProd (u := spinBonds S) (fun e _ => factor e)
  have hc := hl (spinChordCutoff χ b) ((cutoff_smooth hχ hone).differentiable (by simp) p)
  rw [← hc.deriv, show deriv (fun t : ℝ => spinChordCutoff χ b (p + t • v)) 0 = _
    from hp.deriv]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ spinBonds S, (2 * (M : ℝ) * ‖v‖ / d) := by
      apply Finset.sum_le_sum
      intro e _
      rw [norm_smul, norm_prod]
      have hprod : ∏ k ∈ (spinBonds S).erase e, ‖bondFactor χ d k (p + (0 : ℝ) • v)‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => by
          rw [bondFactor, Real.norm_of_nonneg (hr _).1]
          exact (hr _).2
      exact (mul_le_mul hprod (hf e) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp [d, nsmul_eq_mul]

end SigmaModel.SpinCutoffBounds
