module

public import YMFlow.M3.Statements.Joint
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Taylor.Taylor25
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Laplace.Laplace05
public import YMFlow.Lib.Torus.Torus11
public import YMFlow.Lib.OneStep.OneStep03

/-!
# l.ends, Step 4 (B:614): the Taylor coefficient of `W°(U^{(t)})`

`taylorCoeff_Wcirc`: for a local action `W` and `‖X‖ ≤ 1`, `[t²] W°(U^{(t)})` is the coefficient `densityCoeff` of the
density of the derivatives of `W°` at the flat field (11:49-56). The terms `a_S(U^{(t)})` are differentiated along the
commuting one-parameter family `U^{(t)} = exp(tA^{(1)})`; on the links of `S` the field `A^{(1)}` is at most `d(S)`, so
the derivatives of order `k ≤ 2` are at most `d(S)^k‖a_S‖_{C²}`, uniformly in `t`, and summable.
-/

public section

noncomputable section

open Filter Topology

namespace YMFlow.M3.Proofs.Ends

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- `A^{(1)}` on the links of `S`. -/
private def vS (X : Lie N) (S : Finset (Link ℤ)) : S → Lie N := fun l => magA1 X l.1

private theorem norm_magA1_le {X : Lie N} (hX : ‖X‖ ≤ 1) {S : Finset (Link ℤ)} {l : Link ℤ} (hl : l ∈ S) :
    ‖magA1 X l‖ ≤ 1 + (dOrigin S : ℝ) := by
  have hd : (0 : ℝ) ≤ dOrigin S := Nat.cast_nonneg _
  unfold magA1
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs]
    have h1 := YMFlow.Lib.Series.natAbs_le_pdist_Scaling l.1 0
    have h2 := YMFlow.Lib.Taylor.pdist_le_dOrigin hl
    have h3 : |((l.1 0 : ℤ) : ℝ)| ≤ dOrigin S := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast h1.trans h2
    nlinarith [abs_nonneg ((l.1 0 : ℤ) : ℝ), norm_nonneg X]
  · rw [norm_zero]; linarith

private theorem norm_vS_le {X : Lie N} (hX : ‖X‖ ≤ 1) (S : Finset (Link ℤ)) : ‖vS X S‖ ≤ 1 + (dOrigin S : ℝ) :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => norm_magA1_le hX l.2

/-- A term along `U^{(t)}` is a line in the chart at `U^{(t₀)}`. -/
private theorem term_line (W : LocalTerms N c Cj) (X : Lie N) (S : Finset (Link ℤ)) (t₀ : ℝ) :
    (fun t => W.a S (magField X t)) = fun t => chart (W.a S) S (magField X t₀) ((t - t₀) • vS X S) := by
  funext t
  refine W.dep S _ _ fun l hl => ?_
  have hl' : l ∈ S := hl
  simp only [expMul, extendZero, dif_pos hl', Pi.smul_apply, vS, YMFlow.Lib.Taylor.magField_eq_expMul]
  rw [YMFlow.Lib.SUChart.expSU_mul_smul, sub_add_cancel]

private theorem chart_smooth (W : LocalTerms N c Cj) (S : Finset (Link ℤ)) (U : Field ℤ (SU N)) :
    ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) (chart (W.a S) S U) 0 :=
  (W.smooth S U).of_le (WithTop.coe_le_coe.2 (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))

private theorem term_smooth (W : LocalTerms N c Cj) (X : Lie N) (S : Finset (Link ℤ)) :
    ContDiff ℝ 2 fun t => W.a S (magField X t) := by
  refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
  rw [term_line W X S t₀]
  exact_mod_cast YMFlow.Lib.Taylor.contDiffAt_line (chart_smooth W S (magField X t₀)) _ t₀

private theorem term_bound (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (S : Finset (Link ℤ)) {k : ℕ}
    (hk : k ≤ 2) (t₀ : ℝ) : ‖iteratedFDeriv ℝ k (fun t => W.a S (magField X t)) t₀‖ ≤
      (1 + (dOrigin S : ℝ)) ^ k * (cNorm (W.a S) S 2).toReal := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, term_line W X S t₀]
  refine (YMFlow.Lib.Taylor.abs_iteratedDeriv_line_le (chart_smooth W S (magField X t₀)) _ t₀ hk).trans ?_
  rw [mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_vS_le hX S) k)
    (YMFlow.Lib.Taylor.norm_derivX_le_cNorm _ _ (YMFlow.Lib.OneStep.cNorm_ne_top W S 2) _ hk) (norm_nonneg _)
    (by positivity)

/-- `A^{(1)}` cut off to the links of `S`. -/
private def cutA (X : Lie N) (S : Finset (Link ℤ)) : Link ℤ →₀ Lie N :=
  Finsupp.onFinset S (fun l => if l ∈ S then magA1 X l else 0) fun l h => by
    by_contra hl; exact h (if_neg hl)

private theorem cutA_apply (X : Lie N) {S : Finset (Link ℤ)} {l : Link ℤ} (hl : l ∈ S) :
    cutA X S l = magA1 X l := by
  unfold cutA
  rw [Finsupp.onFinset_apply, if_pos hl]

/-- The summand of the double sum. -/
private def gS (W : LocalTerms N c Cj) (X : Lie N) (p : Finset (Link ℤ) × (Fin 2 → Link ℤ)) : ℝ :=
  derivForm (W.a p.1) p.1 2 p.2 fun i => magA1 X (p.2 i)

private theorem gS_off (W : LocalTerms N c Cj) (X : Lie N) (S : Finset (Link ℤ)) {es : Fin 2 → Link ℤ}
    (h : ¬ ∀ i, es i ∈ S) : gS W X (S, es) = 0 := by
  show derivForm (W.a S) S 2 es _ = 0
  rw [YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]; rfl

private theorem tsum_gS (W : LocalTerms N c Cj) (X : Lie N) (S : Finset (Link ℤ)) :
    ∑' es, gS W X (S, es) = derivX (W.a S) S 1 2 fun _ => vS X S := by
  classical
  have hBY : YMFlow.Lib.Series.BY (cutA X S) S = vS X S := by
    funext l; exact cutA_apply X l.2
  rw [← hBY, ← YMFlow.Lib.Series.sum_derivForm_eq]
  have hval : ∀ es : Fin 2 → Link ℤ, gS W X (S, es) = derivForm (W.a S) S 2 es fun i => cutA X S (es i) := by
    intro es
    by_cases h : ∀ i, es i ∈ S
    · show derivForm (W.a S) S 2 es _ = _
      congr 1; funext i; exact (cutA_apply X (h i)).symm
    · rw [gS_off W X S h, YMFlow.Lib.Taylor.derivForm_of_not_mem _ _ _ _ h]; rfl
  simp only [hval]
  refine tsum_eq_sum fun es hes => ?_
  rw [Fintype.mem_piFinset] at hes
  push Not at hes
  obtain ⟨i, hi⟩ := hes
  exact ContinuousMultilinearMap.map_coord_zero _ i (Finsupp.notMem_support_iff.1 hi)

private theorem abs_gS_le (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) (S : Finset (Link ℤ))
    {es : Fin 2 → Link ℤ} (h : ∀ i, es i ∈ S) :
    ‖gS W X (S, es)‖ ≤ (1 + (dOrigin S : ℝ)) ^ 2 * (cNorm (W.a S) S 2).toReal := by
  refine ((derivForm (W.a S) S 2 es).le_opNorm _).trans ?_
  rw [mul_comm]
  refine mul_le_mul ?_ (YMFlow.Lib.Torus.norm_derivForm_le_w W S es) (norm_nonneg _) (by positivity)
  calc ∏ i, ‖magA1 X (es i)‖ ≤ ∏ _i : Fin 2, (1 + (dOrigin S : ℝ)) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => norm_magA1_le hX (h i)
    _ = _ := by simp

private theorem summable_gS (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) : Summable (gS W X) := by
  classical
  refine Summable.of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun S => ?_, ?_⟩)
  · refine summable_of_ne_finset_zero (s := Fintype.piFinset fun _ : Fin 2 => S) fun es hes => ?_
    rw [gS_off W X S (by simpa [Fintype.mem_piFinset] using hes), norm_zero]
  · refine Summable.of_nonneg_of_le (fun S => tsum_nonneg fun _ => norm_nonneg _) (fun S => ?_)
      ((YMFlow.Lib.OneStep.summable_pow_cNorm W 10 2).mul_left (64 ^ 2))
    rw [tsum_eq_sum (s := Fintype.piFinset fun _ : Fin 2 => S) fun es hes => by
      rw [gS_off W X S (by simpa [Fintype.mem_piFinset] using hes), norm_zero]]
    refine (Finset.sum_le_card_nsmul _ _ _ fun es hes =>
      abs_gS_le W hX S (Fintype.mem_piFinset.1 hes)).trans ?_
    rw [Fintype.card_piFinset_const, nsmul_eq_mul]
    push_cast
    have hcard := YMFlow.Lib.Graphs.card_le_ball_CriticalField S
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
    have hn : 0 ≤ (1 + (dOrigin S : ℝ)) ^ 2 * (cNorm (W.a S) S 2).toReal := by positivity
    calc (S.card : ℝ) ^ 2 * ((1 + (dOrigin S : ℝ)) ^ 2 * (cNorm (W.a S) S 2).toReal)
        ≤ (64 * (1 + (dOrigin S : ℝ)) ^ 4) ^ 2 * ((1 + (dOrigin S : ℝ)) ^ 2 * (cNorm (W.a S) S 2).toReal) :=
          mul_le_mul_of_nonneg_right h2 hn
      _ = _ := by ring

private theorem term_two (W : LocalTerms N c Cj) (X : Lie N) (S : Finset (Link ℤ)) :
    taylorCoeff 2 (fun t => W.a S (magField X t)) = (2 : ℝ)⁻¹ * ∑' es, gS W X (S, es) := by
  rw [tsum_gS, term_line W X S 0]
  have h := YMFlow.Lib.Taylor.iteratedDeriv_line (chart_smooth W S (magField X 0)) (vS X S) 0 le_rfl
  rw [YMFlow.Lib.Laplace.magField_zero] at h ⊢
  unfold taylorCoeff
  rw [h, div_eq_inv_mul]
  rfl

private theorem form_two (W : LocalTerms N c Cj) (X : Lie N) (es : Fin 2 → Link ℤ) :
    Wcirc.form W 2 es (fun i => magA1 X (es i)) = ∑' S, gS W X (S, es) := by
  have hs : Summable fun S : Finset (Link ℤ) => derivForm (W.a S) S 2 es :=
    Summable.of_norm_bounded (E := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ)
      (YMFlow.Lib.OneStep.summable_pow_cNorm W 0 2) fun S => by
        rw [pow_zero, one_mul]; exact YMFlow.Lib.Torus.norm_derivForm_le_w W S es
  exact ContinuousMultilinearMap.tsum_eval hs _

private theorem swap_tsum {A B : Type} (g : A × B → ℝ) (h : Summable g) :
    ∑' b, ∑' a, g (a, b) = ∑' a, ∑' b, g (a, b) :=
  Summable.tsum_comm (f := fun a b => g (a, b)) h

/-- **`[t²] W°(U^{(t)})` is the coefficient of the density of `W°`** (11:49-56, B:614). -/
theorem taylorCoeff_Wcirc (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) :
    taylorCoeff 2 (fun t => Wcirc W (magField X t)) = densityCoeff X (Wcirc.form W) 2 := by
  have h1 := (YMFlow.Lib.Taylor.taylorCoeff_tsum_Ward (fun S t => W.a S (magField X t))
    (fun k S => (1 + (dOrigin S : ℝ)) ^ k * (cNorm (W.a S) S 2).toReal) (term_smooth W X)
    (fun k _ => YMFlow.Lib.OneStep.summable_pow_cNorm W k 2) (fun k S t hk => term_bound W hX S hk t) 2 le_rfl).1
  have hs := swap_tsum (gS W X) (summable_gS W hX)
  have e1 : (fun t => Wcirc W (magField X t)) = fun t => ∑' S, W.a S (magField X t) := rfl
  have e2 : densityCoeff X (Wcirc.form W) 2 =
      (2 : ℝ)⁻¹ * ∑' es : Fin 2 → Link ℤ, Wcirc.form W 2 es (fun i => magA1 X (es i)) := by
    unfold densityCoeff
    rw [if_neg two_ne_zero, Nat.factorial_two, Nat.cast_two]
  rw [e1, h1, e2, tsum_congr (form_two W X), tsum_congr (term_two W X), tsum_mul_left, hs]

/-- The same at `U^{(t/b²)}` for `b⁴W°`: the two factors cancel. -/
theorem taylorCoeff_Wcirc_fine (W : LocalTerms N c Cj) {X : Lie N} (hX : ‖X‖ ≤ 1) {b : ℕ} (hb : 0 < b) :
    taylorCoeff 2 (fun t => (b : ℝ) ^ 4 * Wcirc W (magField X (t / (b : ℝ) ^ 2))) =
      densityCoeff X (Wcirc.form W) 2 := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have e : (fun t => (b : ℝ) ^ 4 * Wcirc W (magField X (t / (b : ℝ) ^ 2))) =
      fun t => (b : ℝ) ^ 4 * (fun s => Wcirc W (magField X s)) (((b : ℝ) ^ 2)⁻¹ * t) := by
    funext t; simp only [div_eq_inv_mul]
  rw [e, YMFlow.Lib.Taylor.taylorCoeff_const_mul,
    YMFlow.Lib.Taylor.taylorCoeff_comp_mul _ (fun s => Wcirc W (magField X s)), taylorCoeff_Wcirc W hX]
  field_simp

end YMFlow.M3.Proofs.Ends
