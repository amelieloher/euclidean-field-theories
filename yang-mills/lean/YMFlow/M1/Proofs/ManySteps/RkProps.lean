module

public import YMFlow.M1.Proofs.ManySteps.Expand
public import YMFlow.M1.Proofs.ManySteps.Vanish
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Laplace.Laplace01

/-!
# Properties of the forms `R^k`: symmetry, vanishing, vanishing on gradients
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory YMFlow
open scoped ENNReal

namespace YMFlow.M1.ManySteps

variable {N : ℕ} {Ω₀ : Type} [MeasurableSpace Ω₀] {d : ℕ}

/-- The pattern of the first `k` arguments `W_j(e_j)` and the last `r` arguments `Z̃(e_s)`. -/
def canonPt {k r : ℕ} (W : Fin k → Field ℤ (Lie N)) (Z : Field ℤ (Lie N))
    (es : Fin (k + r) → Link ℤ) : Fin (k + r) → Lie N :=
  Fin.append (fun j => W j (es (Fin.castAdd r j))) (fun j => Z (es (Fin.natAdd k j)))

theorem pat_bound_gen {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Zt : Ω₀ → Field ℤ (Lie N)}
    (hZm : Measurable Zt) {M : ℕ → ℝ} (hM : MomBound μ Zt M) {l : ℕ}
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) (es : Fin l → Link ℤ)
    (pt : Ω₀ → Fin l → Lie N) (hpm : Measurable pt) {a : ℝ} (ha : 0 ≤ a)
    (hpb : ∀ ω s, ‖pt ω s‖ ≤ a + ‖Zt ω (es s)‖) :
    Integrable (fun ω => F (pt ω)) μ ∧
      ∫ ω, |F (pt ω)| ∂μ ≤ ‖F‖ * (1 + l * 2 ^ l * (a ^ l + M l)) := by
  obtain ⟨hpi, hpb'⟩ := prod_moment hZm hM ha es
  have hpt : ∀ ω, |F (pt ω)| ≤ ‖F‖ * ∏ s, (a + ‖Zt ω (es s)‖) := by
    intro ω
    rw [← Real.norm_eq_abs]
    refine (F.le_opNorm _).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun s _ => norm_nonneg _) fun s _ => hpb ω s)
      (ContinuousMultilinearMap.opNorm_nonneg _)
  have hmeas : Measurable fun ω => F (pt ω) := F.cont.measurable.comp hpm
  have hint : Integrable (fun ω => F (pt ω)) μ := by
    refine (hpi.const_mul ‖F‖).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact hpt ω
  refine ⟨hint, ?_⟩
  calc ∫ ω, |F (pt ω)| ∂μ ≤ ∫ ω, ‖F‖ * ∏ s, (a + ‖Zt ω (es s)‖) ∂μ :=
        integral_mono hint.abs (hpi.const_mul _) hpt
    _ = ‖F‖ * ∫ ω, ∏ s, (a + ‖Zt ω (es s)‖) ∂μ := integral_const_mul _ _
    _ ≤ ‖F‖ * (1 + l * 2 ^ l * (a ^ l + M l)) :=
        mul_le_mul_of_nonneg_left hpb' (ContinuousMultilinearMap.opNorm_nonneg _)

section Canon

variable {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Zt : Ω₀ → Field ℤ (Lie N)} {M : ℕ → ℝ}
  {ν : ℝ} {P : Poly N d} {CA : ℝ} {q : ℕ} {k r : ℕ} {W : Fin k → Field ℤ (Lie N)}

theorem canon_bound (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hCA : 0 ≤ CA)
    (hW : ∀ j e, ‖W j e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin (k + r) => Lie N) ℝ) (es : Fin (k + r) → Link ℤ) :
    Integrable (fun ω => F (canonPt W (Zt ω) es)) μ ∧
      ∫ ω, |F (canonPt W (Zt ω) es)| ∂μ ≤
        ‖F‖ * (1 + (k + r : ℕ) * 2 ^ (k + r) *
          ((CA * (1 + (tupleRadius es : ℝ)) ^ q) ^ (k + r) + M (k + r))) := by
  set a : ℝ := CA * (1 + (tupleRadius es : ℝ)) ^ q with ha
  have ha0 : 0 ≤ a := by positivity
  refine pat_bound_gen hZm hM F es (fun ω => canonPt W (Zt ω) es) ?_ ha0 ?_
  · refine measurable_pi_lambda _ fun s => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) s
    · simp only [canonPt, Fin.append_left]
      exact measurable_const
    · simp only [canonPt, Fin.append_right]
      exact measurable_Y_apply hZm _
  · intro ω s
    refine Fin.addCases (fun j => ?_) (fun j => ?_) s
    · simp only [canonPt, Fin.append_left]
      have h1 : ‖W j (es (Fin.castAdd r j))‖ ≤ a := by
        refine (hW _ _).trans ?_
        rw [ha]
        gcongr
        exact_mod_cast Lib.Laplace.tupleRadius_ge es _
      have := norm_nonneg (Zt ω (es (Fin.castAdd r j)))
      linarith
    · simp only [canonPt, Fin.append_right]
      linarith

theorem summable_canon_W (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) (hCA : 0 ≤ CA) (hW : ∀ j e, ‖W j e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q) :
    Summable fun es : Fin (k + r) → Link ℤ =>
      ∫ ω, P.coef (k + r) es (canonPt W (Zt ω) es) ∂μ := by
  refine summable_abs_iff.1 (summable_of_bound (q := q) hM hν hP hCA (k + r)
    (fun _ => abs_nonneg _) fun es => ?_)
  exact (abs_integral_le_integral_abs).trans (canon_bound hZm hM hCA hW (P.coef (k + r) es) es).2

theorem tsum_canon_W (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) (hCA : 0 ≤ CA) (hW : ∀ j e, ‖W j e‖ ≤ CA * (1 + (pdist e.1 0 : ℝ)) ^ q) :
    Summable (fun es1 : Fin k → Link ℤ => ∑' es2 : Fin r → Link ℤ,
      ∫ ω, P.coef (k + r) (Fin.append es1 es2)
        (Fin.append (fun j => W j (es1 j)) (fun j => Zt ω (es2 j))) ∂μ) ∧
    ∑' es1 : Fin k → Link ℤ, ∑' es2 : Fin r → Link ℤ,
      ∫ ω, P.coef (k + r) (Fin.append es1 es2)
        (Fin.append (fun j => W j (es1 j)) (fun j => Zt ω (es2 j))) ∂μ =
      ∑' es : Fin (k + r) → Link ℤ, ∫ ω, P.coef (k + r) es (canonPt W (Zt ω) es) ∂μ := by
  have h := (Fin.appendEquiv k r).summable_iff.2 (summable_canon_W (r := r) hZm hM hν hP hCA hW)
  have h2 : Summable fun p : (Fin k → Link ℤ) × (Fin r → Link ℤ) =>
      ∫ ω, P.coef (k + r) (Fin.append p.1 p.2)
        (Fin.append (fun j => W j (p.1 j)) (fun j => Zt ω (p.2 j))) ∂μ :=
    h.congr fun p => by simp [Fin.appendEquiv, canonPt, Fin.append_left, Fin.append_right]
  refine ⟨h2.prod, ?_⟩
  rw [← h2.tsum_prod]
  rw [← (Fin.appendEquiv k r).tsum_eq]
  refine tsum_congr fun p => ?_
  simp [Fin.appendEquiv, canonPt, Fin.append_left, Fin.append_right]

omit [IsProbabilityMeasure μ] in
theorem onorm_coef_ne_top (hP : P.wnorm ν ≠ ⊤) (l : ℕ) : (P.coef l).onorm ν ≠ ⊤ := by
  by_cases hl : l ≤ d
  · refine ne_top_of_le_ne_top hP ?_
    unfold Poly.wnorm Form.onorm
    exact Finset.single_le_sum (f := fun l => ∑' es : Fin l → Link ℤ,
      ENNReal.ofReal (Real.exp (ν * tupleRadius es)) * (‖P.coef l es‖₊ : ℝ≥0∞))
      (fun _ _ => zero_le) (Finset.mem_range.2 (by omega))
  · have h0 : P.coef l = 0 := P.coef_eq_zero _ (by omega)
    simp [Form.onorm, h0]

theorem Rk_vanish_tsum (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) (hPv : P.VanishesOnGrad) (hZg : ∀ᵐ ω ∂μ, GrowsPoly (Zt ω))
    (W : Fin k → Field ℤ (Lie N)) (hW : ∀ j, GrowsPoly (W j)) (i : Fin k) (ψ : Pt ℤ → Lie N)
    (hψ : GrowsPolyPt ψ) (hi : W i = grad ψ) :
    ∑' es1 : Fin k → Link ℤ, Rk μ Zt P k es1 (fun j => W j (es1 j)) = 0 := by
  obtain ⟨CA, q, hCA0, hWb⟩ := growsPoly_uniform W hW
  rw [tsum_congr fun es1 => Rk_apply hZm hM hν.le hP k es1 (fun j => W j (es1 j))]
  rw [Summable.tsum_finsetSum fun r _ => (tsum_canon_W (r := r) hZm hM hν hP hCA0 hWb).1.mul_left _]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [tsum_mul_left, (tsum_canon_W (r := r) hZm hM hν hP hCA0 hWb).2]
  have hint : ∀ es : Fin (k + r) → Link ℤ,
      Integrable (fun ω => P.coef (k + r) es (canonPt W (Zt ω) es)) μ :=
    fun es => (canon_bound hZm hM hCA0 hWb (P.coef (k + r) es) es).1
  have hsum : Summable fun es : Fin (k + r) → Link ℤ =>
      ∫ ω, ‖P.coef (k + r) es (canonPt W (Zt ω) es)‖ ∂μ := by
    refine (summable_of_bound (q := q) hM hν hP hCA0 (k + r)
      (g := fun es => ∫ ω, |P.coef (k + r) es (canonPt W (Zt ω) es)| ∂μ)
      (fun es => integral_nonneg fun _ => abs_nonneg _) fun es => ?_).congr fun es => ?_
    · exact (canon_bound hZm hM hCA0 hWb (P.coef (k + r) es) es).2
    · simp only [Real.norm_eq_abs]
  rw [integral_tsum_of_summable_integral_norm hint hsum, mul_eq_zero]
  right
  rw [integral_eq_zero_of_ae]
  filter_upwards [hZg] with ω hω
  set W' : Fin (k + r) → Field ℤ (Lie N) := Fin.append W (fun _ => Zt ω) with hW'
  have hfun : ∀ es : Fin (k + r) → Link ℤ, canonPt W (Zt ω) es = fun s => W' s (es s) := by
    intro es
    funext s
    refine Fin.addCases (fun j => ?_) (fun j => ?_) s
    · simp [canonPt, hW', Fin.append_left]
    · simp [canonPt, hW', Fin.append_right]
  simp only [hfun, Pi.zero_apply]
  refine vanish_tsum hν (P.coef (k + r)) (onorm_coef_ne_top hP _) (hPv _) W' ?_ (Fin.castAdd r i) ψ hψ ?_
  · intro s
    refine Fin.addCases (fun j => ?_) (fun j => ?_) s
    · rw [hW', Fin.append_left]; exact hW j
    · rw [hW', Fin.append_right]; exact hω
  · rw [hW', Fin.append_left]; exact hi

end Canon

theorem growsPoly_finsupp {α M : Type} [NormedAddCommGroup M] (f : α →₀ M)
    (pd : α → ℕ) : ∃ (C : ℝ) (q : ℕ), ∀ a, ‖f a‖ ≤ C * (1 + (pd a : ℝ)) ^ q := by
  classical
  refine ⟨∑ a ∈ f.support, ‖f a‖, 0, fun a => ?_⟩
  rw [pow_zero, mul_one]
  by_cases ha : a ∈ f.support
  · exact Finset.single_le_sum (f := fun a => ‖f a‖) (fun _ _ => norm_nonneg _) ha
  · rw [Finsupp.notMem_support_iff.1 ha, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem growsPoly_of_finsupp (f : Link ℤ →₀ Lie N) : GrowsPoly (⇑f) :=
  growsPoly_finsupp f fun e => pdist e.1 0

theorem growsPolyPt_of_finsupp (f : Pt ℤ →₀ Lie N) : GrowsPolyPt (⇑f) :=
  growsPoly_finsupp f fun x => pdist x 0

/-- The permutation of `Fin (k + r)` which permutes the first `k` indices. -/
def permAppend {k : ℕ} (σ : Equiv.Perm (Fin k)) (r : ℕ) : Equiv.Perm (Fin (k + r)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin r))).trans finSumFinEquiv)

theorem append_comp_permAppend {α : Type} {k r : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin k → α)
    (y : Fin r → α) : Fin.append x y ∘ permAppend σ r = Fin.append (x ∘ σ) y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [permAppend, Fin.append_left]
  · simp [permAppend, Fin.append_right]

section Props

variable {μ : Measure Ω₀} [IsProbabilityMeasure μ] {Zt : Ω₀ → Field ℤ (Lie N)} {M : ℕ → ℝ}
  {ν : ℝ} {P : Poly N d}

theorem Rk_symm (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 ≤ ν) (hP : P.wnorm ν ≠ ⊤)
    (k : ℕ) : (Rk μ Zt P k).IsSymm := by
  intro σ es X
  rw [Rk_apply hZm hM hν hP, Rk_apply hZm hM hν hP]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  refine tsum_congr fun es2 => integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  have h := P.symm (k + r) (permAppend σ r) (Fin.append es es2)
    (Fin.append X (fun s => Zt ω (es2 s)))
  rw [append_comp_permAppend, append_comp_permAppend] at h
  exact h

omit [IsProbabilityMeasure μ] in
theorem Rk_eq_zero (k : ℕ) (hk : d < k) : Rk μ Zt P k = 0 := by
  funext es1
  unfold Rk
  refine Finset.sum_eq_zero fun r _ => ?_
  have h0 : P.coef (k + r) = 0 := P.coef_eq_zero _ (by omega)
  simp [h0, Rterm, partR_zero]

theorem Rk_vanishesOnGrad (hZm : Measurable Zt) (hM : MomBound μ Zt M) (hν : 0 < ν)
    (hP : P.wnorm ν ≠ ⊤) (hPv : P.VanishesOnGrad) (hZg : ∀ᵐ ω ∂μ, GrowsPoly (Zt ω)) (k : ℕ) :
    (Rk μ Zt P k).VanishesOnGrad := by
  intro A i φ
  rw [Lib.Gaussian.evalFin_eq_tsum]
  refine Rk_vanish_tsum hZm hM hν hP hPv hZg
    (fun j e => (Function.update A i (gradFin φ)) j e) (fun j => growsPoly_of_finsupp _) i φ
    (growsPolyPt_of_finsupp φ) ?_
  funext e
  simp [gradFin_apply]

end Props

end YMFlow.M1.ManySteps
