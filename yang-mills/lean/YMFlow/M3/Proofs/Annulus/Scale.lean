module

public import YMFlow.M3.Proofs.Annulus.Integ
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor19

/-!
# l.annulus, helper: the continuum lines scale, and the bounds of their derivatives on annuli

Every continuum line `L` satisfies `L_R(t, Rw) = R^a L_1(R²t, w)` (`a = -2` for the lines on the fields,
`a = -3` for the ghost lines, B:976-978), so `[tʲ]L_R(y) = R^{a+2j} ℓ_j(y/R)` with `ℓ_j` smooth off `0`. The
derivatives of order `q` of `[tʲ]L_R` are therefore at most `C_q R^{a+2j-q}` on the annuli `cR ≤ |y| ≤ c'R`
(B:976: "near `z` each line is a smooth function whose coefficient of `tʲ` has derivatives of order `q` bounded by
`C_qR^{a+2j-q}`"). This file has the generic part: coefficients of smooth families, the scaling of `[tʲ]`, and the
bound of the derivatives of `y ↦ ℓ(R⁻¹y)` on an annulus.
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Filter Topology

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ}

/-! ## The coefficients of a smooth family -/

section Coeff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

/-- The `t`-derivatives `∂_tʲΦ(t, w)` of a function smooth in `(t, w)` are smooth in `(t, w)`. -/
lemma iterDeriv_cda {Φ : ℝ × E → ℝ} (hΦ : ∀ t, ∀ w ∈ U, ContDiffAt ℝ ∞ Φ (t, w)) (j : ℕ) :
    ∀ t, ∀ w ∈ U, ContDiffAt ℝ ∞ (fun q : ℝ × E => iteratedDeriv j (fun s => Φ (s, q.2)) q.1) (t, w) := by
  induction j with
  | zero => intro t w hw; simpa using hΦ t w hw
  | succ j ih =>
    intro t w hw
    simp only [iteratedDeriv_succ]
    set Φj : ℝ × E → ℝ := fun q => iteratedDeriv j (fun s => Φ (s, q.2)) q.1
    have hf : ContDiffAt ℝ ∞ (Function.uncurry fun (q : ℝ × E) (s : ℝ) => Φj (s, q.2)) ((t, w), t) :=
      ContDiffAt.comp (g := Φj) (f := fun z : (ℝ × E) × ℝ => (z.2, z.1.2)) ((t, w), t) (ih t w hw)
        (by fun_prop)
    exact (hf.fderiv (g := fun q : ℝ × E => q.1) contDiffAt_fst (m := ∞) le_rfl).clm_apply contDiffAt_const

/-- **`[tʲ]` of a function smooth in `(t, w)` is smooth in `w`.** -/
lemma tc_cda {Φ : ℝ × E → ℝ} (hΦ : ∀ t, ∀ w ∈ U, ContDiffAt ℝ ∞ Φ (t, w)) (j : ℕ) {w : E} (hw : w ∈ U) :
    ContDiffAt ℝ ∞ (fun w => taylorCoeff j (fun t => Φ (t, w))) w := by
  have h := (iterDeriv_cda hΦ j 0 w hw).comp w (f := fun w : E => ((0 : ℝ), w)) (by fun_prop)
  exact h.div_const _

end Coeff

/-! ## The Euclidean norm under dilations -/

lemma enorm4_smul (c : ℝ) (w : Dir → ℝ) : enorm4 (c • w) = |c| * enorm4 w := by
  rw [enorm4, enorm4, YMFlow.Lib.Misc.esq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma ne_zero_of_enorm4 {w : Dir → ℝ} (hw : 0 < enorm4 w) : w ≠ 0 := by
  rintro rfl; rw [YMFlow.Lib.Misc.enorm4_zero] at hw; exact lt_irrefl _ hw

/-- The closed annulus `a ≤ |w| ≤ b` is compact. -/
lemma isCompact_annulus (a b : ℝ) : IsCompact {w : Dir → ℝ | a ≤ enorm4 w ∧ enorm4 w ≤ b} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const YMFlow.Lib.Misc.continuous_enorm4).inter
      (isClosed_le YMFlow.Lib.Misc.continuous_enorm4 continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : Dir → ℝ)) (r := b)).subset fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (YMFlow.Lib.Poly.norm_le_enorm4 w).trans hw.2

/-! ## Dilations -/

/-- **The derivatives of `y ↦ ℓ(R⁻¹y)` on the annulus `aR ≤ |y| ≤ bR`** are at most `C R^{-q}`, for `ℓ` smooth
off `0`. -/
lemma scale_bound {ℓ : (Dir → ℝ) → ℝ} (hℓ : ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ ℓ w) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ y : Dir → ℝ, a * R ≤ enorm4 y → enorm4 y ≤ b * R →
      ‖iteratedFDeriv ℝ q (fun y => ℓ (R⁻¹ • y)) y‖ ≤ C * R⁻¹ ^ q := by
  set U : Set (Dir → ℝ) := {w | w ≠ 0}
  have hUo : IsOpen U := isOpen_ne
  have hU : ContDiffOn ℝ ∞ ℓ U := fun w hw => (hℓ w hw).contDiffWithinAt
  set K : Set (Dir → ℝ) := {w | a ≤ enorm4 w ∧ enorm4 w ≤ b}
  have hKU : K ⊆ U := fun w hw => ne_zero_of_enorm4 (ha.trans_le hw.1)
  have hc : ContinuousOn (iteratedFDerivWithin ℝ q ℓ U) U :=
    hU.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hUo.uniqueDiffOn
  obtain ⟨M, hM⟩ := (isCompact_annulus a b).exists_bound_of_continuousOn (hc.mono hKU)
  refine ⟨max M 0, le_max_right _ _, fun R hR y hy1 hy2 => ?_⟩
  set g : (Dir → ℝ) →L[ℝ] (Dir → ℝ) := R⁻¹ • ContinuousLinearMap.id ℝ (Dir → ℝ)
  have hg : ∀ v, g v = R⁻¹ • v := fun v => rfl
  have hgU : g ⁻¹' U = U := by
    ext v; simp only [Set.mem_preimage, hg, U, Set.mem_setOf_eq, smul_ne_zero_iff, ne_eq, inv_eq_zero,
      hR.ne', not_false_eq_true, true_and]
  have hgy : g y ∈ K := by
    simp only [K, Set.mem_setOf_eq, hg, enorm4_smul, abs_inv, abs_of_pos hR]
    constructor
    · rw [le_inv_mul_iff₀ hR]; linarith
    · rw [inv_mul_le_iff₀ hR]; linarith
  have hyU : y ∈ U := by
    have : y ∈ g ⁻¹' U := hKU hgy
    rwa [hgU] at this
  have e1 : iteratedFDeriv ℝ q (fun y => ℓ (R⁻¹ • y)) y = iteratedFDeriv ℝ q (ℓ ∘ g) y := rfl
  have e2 : iteratedFDeriv ℝ q (ℓ ∘ g) y = iteratedFDerivWithin ℝ q (ℓ ∘ g) (g ⁻¹' U) y := by
    rw [hgU]; exact (iteratedFDerivWithin_of_isOpen q hUo hyU).symm
  have e3 := g.iteratedFDerivWithin_comp_right hU hUo.uniqueDiffOn (by rw [hgU]; exact hUo.uniqueDiffOn)
    (hKU hgy) (i := q) (by exact_mod_cast le_top)
  rw [e1, e2, e3]
  have hgn : ‖g‖ ≤ R⁻¹ := by
    show ‖R⁻¹ • ContinuousLinearMap.id ℝ (Dir → ℝ)‖ ≤ R⁻¹
    refine (norm_smul_le (R⁻¹) (ContinuousLinearMap.id ℝ (Dir → ℝ))).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
    exact mul_le_of_le_one_right (inv_pos.2 hR).le ContinuousLinearMap.norm_id_le
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul ((hM _ hgy).trans (le_max_left _ _)) (pow_le_pow_left₀ (norm_nonneg _) hgn q)
    (by positivity) (le_max_right _ _)

end YMFlow.M3.Proofs.Annulus
