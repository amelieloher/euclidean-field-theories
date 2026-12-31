module

public import YMFlow.M2.Proofs.OnEvent.GaussT
public import YMFlow.Lib.Misc.Misc01

/-!
# OnEvent: the derivatives of `E[𝓡(JB+Z)]` on the torus and on `ℤ⁴` (09:322-334)

`gauss_sum`: the sum over the fine links of the torus of `Π J^Λ E[D𝓡(J^ΛB+Z^Λ)]` against the double sum of
`remGaussTerm` (a family with (e.everyfield), the kernels of `KerDec`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2 ProbabilityTheory Matrix YMFlow.Lib.Haar
open scoped ENNReal

variable {N : ℕ} {Lc Lf : ℕ+} {ι : Type} [Countable ι] {r : ι → Field ℤ (Lie N) → ℝ} {c₀ C₀ β : ℝ}

/-- The links of a tuple and their projections. -/
def prT (Lf : ℕ+) {ι : Type} {j : ℕ} (p : ι × (Fin j → Link ℤ)) : Fin j → Link (Torus Lf) :=
  fun i => projLink Lf (p.2 i)

/-- The fibres of the projection. -/
def fibT (Lf : ℕ+) (ι : Type) {j : ℕ} (e'' : Fin j → Link (Torus Lf)) :
    (((i : Fin j) → {f : Link ℤ // projLink Lf f = e'' i}) × ι) ≃ (prT Lf (ι := ι) (j := j) ⁻¹' {e''}) where
  toFun q := ⟨(q.2, fun i => (q.1 i).1), funext fun i => (q.1 i).2⟩
  invFun p := (fun i => ⟨p.1.2 i, congrFun p.2 i⟩, p.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Countable ι] in
/-- **The derivatives on the torus as a sum over `ℤ⁴`.** -/
theorem periodic_sum (hr : EveryFieldFam c₀ C₀ β r) (hM : 0 ≤ efb c₀ C₀ β 0) {RT : Field (Torus Lf) (Lie N) → ℝ}
    {j : ℕ} (hj : j < 6) (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) (A : Field (Torus Lf) (Lie N))
    (e : Link ℤ) (hper : ∀ e'' : Fin j → Link (Torus Lf), dirDeriv RT A (Fin.cons (projLink Lf e) e'') Xs =
      ∑' fs : (i : Fin j) → {f : Link ℤ // projLink Lf f = e'' i},
        ∑' t, dirDeriv (r t) (periodic Lf A) (Fin.cons e fun i => (fs i).1) Xs)
    (w : (Fin j → Link (Torus Lf)) → ℝ) :
    ∑ e'', w e'' * dirDeriv RT A (Fin.cons (projLink Lf e) e'') Xs =
      ∑' p : ι × (Fin j → Link ℤ), w (prT Lf p) * DD r e Xs p (periodic Lf A) := by
  have hb := tsum_bound hM (tsum_all_le hr (periodic Lf A) e hj Xs hX)
  have hs : Summable fun p : ι × (Fin j → Link ℤ) => w (prT Lf p) * DD r e Xs p (periodic Lf A) := by
    refine Summable.of_norm_bounded (g := fun p => (∑ e'', |w e''|) * ‖DD r e Xs p (periodic Lf A)‖)
      (hb.1.norm.mul_left _) fun p => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun e'' => |w e''|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)) (norm_nonneg _)
  rw [← (hs.hasSum.tsum_fiberwise (prT Lf)).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun e'' _ => ?_
  have h1 : Summable fun q : ((i : Fin j) → {f : Link ℤ // projLink Lf f = e'' i}) × ι =>
      DD r e Xs (fibT Lf ι e'' q).1 (periodic Lf A) :=
    hb.1.comp_injective (Subtype.val_injective.comp (fibT Lf ι e'').injective)
  have h2 : ∑' q, DD r e Xs (fibT Lf ι e'' q).1 (periodic Lf A) =
      ∑' fs : (i : Fin j) → {f : Link ℤ // projLink Lf f = e'' i},
        ∑' t, dirDeriv (r t) (periodic Lf A) (Fin.cons e fun i => (fs i).1) Xs := h1.tsum_prod
  rw [hper, ← h2, ← tsum_mul_left, ← (fibT Lf ι e'').tsum_eq]
  refine tsum_congr fun q => ?_
  rw [show prT Lf (fibT Lf ι e'' q).1 = e'' from (fibT Lf ι e'' q).2]

theorem int_coef_sum (hr : EveryFieldFam c₀ C₀ β r) (hM : 0 ≤ efb c₀ C₀ β 0)
    (hfin : ∀ t, ∃ X : Finset (Link ℤ), DependsOn (r t) (X : Set (Link ℤ))) {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → Field ℤ (Lie N)} (hA : Measurable A) (e : Link ℤ) {j : ℕ}
    (hj : j < 6) (Xs : Fin (j + 1) → Lie N) (hX : ∀ i, ‖Xs i‖ ≤ 1) {ca : ι × (Fin j → Link ℤ) → ℝ} {M : ℝ}
    (hc : ∀ p, |ca p| ≤ M) :
    ∫ ω, ∑' p, ca p * DD r e Xs p (A ω) ∂μ = ∑' p, ca p * ∫ ω, DD r e Xs p (A ω) ∂μ := by
  have hi := int_DD hr hM hfin hA (μ := μ) e hj Xs hX
  rw [integral_tsum fun p => ((hi p).const_mul (ca p)).aestronglyMeasurable]
  · exact tsum_congr fun p => integral_const_mul _ _
  · refine ne_top_of_le_ne_top (b := ENNReal.ofReal M * ENNReal.ofReal (efb c₀ C₀ β 0))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
    refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) ((ENNReal.tsum_mul_left).le.trans
      (mul_le_mul_right (tsum_int_all hr hM hfin hA (μ := μ) e hj Xs hX) _))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ω => ?_
    rw [enorm_mul]
    refine mul_le_mul_left ?_ _
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hc p)

omit [Countable ι] in
/-- Two summable column sums with close terms near the centre. -/
theorem col_cmp {b : ℕ} {G J : Kern} {GT : Link (Torus Lf) → Link (Torus Lf) → ℝ}
    {JT : Link (Torus Lf) → Link (Torus Lc) → ℝ} {a C : ℝ} (H : KerDec b Lc Lf G J GT JT a C) (f : Link ℤ)
    {X Y : Link ℤ → ℝ} {E B ρ : ℝ} (hE : 0 ≤ E) (hB : 0 ≤ B) (hX : ∀ e, |X e| ≤ B) (hY : ∀ e, |Y e| ≤ B)
    (hXY : ∀ e, (pdist e.1 (coarseZ b f.1) : ℝ) < ρ → |X e - Y e| ≤ E) :
    |∑' e, J e f * X e - ∑' e, J e f * Y e| ≤ C * Lib.Misc.S a * E + C * Real.exp (-(a * ρ)) * Lib.Misc.S a * (2 * B) := by
  classical
  obtain ⟨s1, b1⟩ := H.col f (g := fun e => J e f) (fun _ => le_rfl) (ρ := 0) fun _ _ => Nat.cast_nonneg _
  obtain ⟨s2, b2⟩ := H.col f (g := fun e => if (pdist e.1 (coarseZ b f.1) : ℝ) < ρ then 0 else J e f)
    (fun e => by split_ifs <;> simp) (ρ := ρ) fun e he => by
      by_contra h
      exact he (if_pos (not_le.1 h))
  have hs : ∀ {X : Link ℤ → ℝ}, (∀ e, |X e| ≤ B) → Summable fun e => J e f * X e := fun hX =>
    Summable.of_norm_bounded (g := fun e => |J e f| * B) (s1.mul_right _) fun e => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hX e) (abs_nonneg _)
  rw [← (hs hX).tsum_sub (hs hY)]
  have hle : ∀ e, ‖J e f * X e - J e f * Y e‖ ≤ |J e f| * E +
      |if (pdist e.1 (coarseZ b f.1) : ℝ) < ρ then 0 else J e f| * (2 * B) := fun e => by
    rw [← mul_sub, Real.norm_eq_abs, abs_mul]
    by_cases h : (pdist e.1 (coarseZ b f.1) : ℝ) < ρ
    · rw [if_pos h, abs_zero, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (hXY e h) (abs_nonneg _)
    · rw [if_neg h]
      have h1 : |X e - Y e| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hX e, hY e])
      have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (J e f))
      have := mul_nonneg (abs_nonneg (J e f)) hE
      linarith
  have hss := (s1.mul_right E).add (s2.mul_right (2 * B))
  have h := tsum_of_norm_bounded hss.hasSum hle
  rw [Real.norm_eq_abs, (s1.mul_right E).tsum_add (s2.mul_right (2 * B)), tsum_mul_right, tsum_mul_right] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right (b1.trans (by simp)) hE)
    (mul_le_mul_of_nonneg_right b2 (by linarith)))

/-- The bound of the coefficients. -/
def mJ (a C : ℝ) : ℝ := 1 + C + C * Lib.Misc.S a

theorem mJ_one {a C : ℝ} (hC : 0 ≤ C) : 1 ≤ mJ a C := by
  have := mul_nonneg hC (Lib.Misc.S_nonneg a); unfold mJ; linarith

theorem KerDec.J_le {b : ℕ} {G J : Kern} {GT : Link (Torus Lf) → Link (Torus Lf) → ℝ}
    {JT : Link (Torus Lf) → Link (Torus Lc) → ℝ} {a C : ℝ} (H : KerDec b Lc Lf G J GT JT a C) (e f : Link ℤ) :
    |J e f| ≤ mJ a C := by
  refine (H.jz e f).trans ?_
  have h1 : Real.exp (-(2 * a * (pdist e.1 (coarseZ b f.1) : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have := H.a_pos; simp only [Left.neg_nonpos_iff]; positivity)
  have := mul_le_mul_of_nonneg_left h1 H.C_nonneg
  have := mul_nonneg H.C_nonneg (Lib.Misc.S_nonneg a)
  unfold mJ; linarith

theorem KerDec.JT_le {b : ℕ} {G J : Kern} {GT : Link (Torus Lf) → Link (Torus Lf) → ℝ}
    {JT : Link (Torus Lf) → Link (Torus Lc) → ℝ} {a C : ℝ} (H : KerDec b Lc Lf G J GT JT a C) (e f : Link ℤ) :
    |JT (projLink Lf e) (projLink Lc f)| ≤ mJ a C := by
  obtain ⟨h1, h2⟩ := decay_tsum (ρ := 0) H.a_pos H.C_nonneg e.1 ((Prod.mk_left_injective f.2).comp
    (YMFlow.Lib.Torus.smul_add_injective (coarseZ b f.1) Lf))
    (fun v => H.jz' e f v) fun v _ => Nat.cast_nonneg _
  rw [H.jT]
  have h3 : |∑' v : Pt ℤ, J e (f.1 + (Lc : ℤ) • v, f.2)| ≤ ∑' v : Pt ℤ, |J e (f.1 + (Lc : ℤ) • v, f.2)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun v : Pt ℤ => J e (f.1 + (Lc : ℤ) • v, f.2)) h1
  have := H.C_nonneg
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h2
  unfold mJ; linarith

theorem abs_prod_le {j : ℕ} {M : ℝ} {a : Fin j → ℝ} (h : ∀ i, |a i| ≤ M) : |∏ i, a i| ≤ M ^ j := by
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => h i).trans (le_of_eq ?_)
  simp

end YMFlow.M2.Proofs.OnEvent
