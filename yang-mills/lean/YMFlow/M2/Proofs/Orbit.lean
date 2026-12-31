module

public import YMFlow.M2.Statements.Contraction
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Proofs.Orbit.Second
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Taylor.Taylor11
import YMFlow.Lib.Taylor.Taylor38

/-!
# x.orbit (10:222-226, 10:373)

`Identity`: the term `𝔯(Ã(s))` is constant near `s = 0` (gauge invariance), and both `s ↦ 𝔯(Ã(s))` and
`τ ↦ 𝔯(A + τV)` have the derivative `DG(0)[V]` of the chart `G` of the term on its support (helper `Term`).
`AtZero`: for each term `D²G(0)[X_e, ∇φ] = -DG(0)[W_e]` with one `W` (helper `Second`); the derivatives of
the terms are summable by (e.decay), so the sum over the terms gives `Σ_{e'} D²𝓡(0)[X_e, (∇φ)_{e'}] =
-D𝓡(0)[W_e] = 0`. The kernel: `K(e,e')(∇φ)_{e'}` is the basis average of `D²𝓡(0)[t_a, (∇(φ t_a))_{e'}]`.
Only the clause `LogRadius` of `Facts.SU.Stmt` is used.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.Orbit

variable {N : ℕ}

/-! ## The identity (e.orbit) -/

theorem identity {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) : _root_.YMFlow.M2.Orbit.Identity N := by
  intro β _ R q φ A V Ã hÃ0 hgauge hV
  set S := shiftLinks q.1 q.2
  set F := Lib.Taylor.Gt R q S A
  have hF : DifferentiableAt ℝ F 0 :=
    (Lib.Taylor.Gt_contDiff hc hN R q (subset_refl S) A).contDiffAt.differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun τ : ℝ => R.term q (A + τ • V)) (fderiv ℝ F 0 (Lib.Misc.rT S V)) 0 := by
    have hl : HasDerivAt (fun τ : ℝ => τ • Lib.Misc.rT S V) (Lib.Misc.rT S V) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Lib.Misc.rT S V)
    have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    simp only [Function.comp_apply, F, Lib.Taylor.Gt]
    exact Lib.Taylor.term_dep R q fun f hf => by
      rw [Pi.add_apply, Pi.add_apply, Lib.Taylor.extendZero_of_mem (T := S) _ hf]
      rfl
  have h2 : HasDerivAt (fun s => R.term q (Ã s)) (fderiv ℝ F 0 (Lib.Misc.rT S V)) 0 := by
    have hl : HasDerivAt (fun s => Lib.Misc.rT S (Ã s) - Lib.Misc.rT S A) (Lib.Misc.rT S V) 0 :=
      hasDerivAt_pi.2 fun f => (hV f).sub_const _
    have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp [hÃ0])
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply, F, Lib.Taylor.Gt]
    exact Lib.Taylor.term_dep R q fun f hf => by
      rw [Pi.add_apply, Lib.Taylor.extendZero_of_mem (T := S) _ hf]
      simp [Lib.Misc.rT]
  have h3 : HasDerivAt (fun s => R.term q (Ã s)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (R.term q A)).congr_of_eventuallyEq ?_
    filter_upwards [hgauge] with s hs
    rw [Lib.Taylor.term_eq_Orbit, Lib.Taylor.term_eq_Orbit, hs, Lib.Taylor.termSU_gauge]
  rw [h2.unique h3] at h1
  exact h1

/-! ## The second derivatives of the terms -/

section Terms

variable {β : ℝ} {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) (R : WeaklyLocal N β)
include hc hN

private theorem dd_zero_right (q : Pt ℤ × Finset (Link ℤ)) (e e' : Link ℤ) (X : Lie N) :
    dirDeriv (R.term q) 0 ![e, e'] ![X, 0] = 0 := by
  rw [Lib.Taylor.dirDeriv_two_eq hc hN R q (subset_refl _) 0]
  have : Lib.Misc.rT (shiftLinks q.1 q.2) (atLink e' (0 : Lie N)) = 0 := by
    funext f
    simp [Lib.Misc.rT, atLink]
  rw [this, map_zero]

private theorem dd_smul_right (q : Pt ℤ × Finset (Link ℤ)) (e e' : Link ℤ) (X Y : Lie N) (r : ℝ) :
    dirDeriv (R.term q) 0 ![e, e'] ![X, r • Y] = r * dirDeriv (R.term q) 0 ![e, e'] ![X, Y] := by
  rw [Lib.Taylor.dirDeriv_two_eq hc hN R q (subset_refl _) 0, Lib.Taylor.dirDeriv_two_eq hc hN R q (subset_refl _) 0]
  have : Lib.Misc.rT (shiftLinks q.1 q.2) (atLink e' (r • Y)) = r • Lib.Misc.rT (shiftLinks q.1 q.2) (atLink e' Y) := by
    funext f
    simp [Lib.Misc.rT, atLink, Pi.single_smul]
  rw [this, map_smul, smul_eq_mul]

private theorem dd_smul_both (q : Pt ℤ × Finset (Link ℤ)) (e e' : Link ℤ) (X Y : Lie N) (r : ℝ) :
    dirDeriv (R.term q) 0 ![e, e'] ![r • X, r • Y] =
      r * r * dirDeriv (R.term q) 0 ![e, e'] ![X, Y] := by
  rw [Lib.Taylor.dirDeriv_two_eq hc hN R q (subset_refl _) 0, Lib.Taylor.dirDeriv_two_eq hc hN R q (subset_refl _) 0]
  have h : ∀ (g : Link ℤ) (Z : Lie N), Lib.Misc.rT (shiftLinks q.1 q.2) (atLink g (r • Z)) =
      r • Lib.Misc.rT (shiftLinks q.1 q.2) (atLink g Z) := by
    intro g Z
    funext f
    simp [Lib.Misc.rT, atLink, Pi.single_smul]
  rw [h, h, map_smul, map_smul]
  simp [smul_eq_mul, mul_assoc]

private theorem dd_not_mem (q : Pt ℤ × Finset (Link ℤ)) {e : Link ℤ}
    (he : e ∉ shiftLinks q.1 q.2) (e' : Link ℤ) (X Y : Lie N) :
    dirDeriv (R.term q) 0 ![e, e'] ![X, Y] = 0 := by
  rw [Lib.Taylor.dirDeriv_two_eq hc hN R q (subset_refl _) 0]
  have : Lib.Misc.rT (shiftLinks q.1 q.2) (atLink e X) = 0 := by
    funext f
    have hf : (f : Link ℤ) ≠ e := fun h => he (h ▸ f.2)
    simp [Lib.Misc.rT, atLink, hf]
  rw [this, map_zero]
  rfl

/-- The second derivatives of the terms are summable ((e.decay) with `j = 2`, `R = 0`). -/
private theorem summable_dd (e e' : Link ℤ) (X Y : Lie N) :
    Summable fun q => dirDeriv (R.term q) 0 ![e, e'] ![X, Y] := by
  obtain ⟨c, C, -, -, hdec⟩ := R.decay
  have hb := hdec 1 (by norm_num) 0 e 0 le_rfl
  set K : ℝ := ‖X‖ + ‖Y‖ + 1
  have hK : 0 < K := by positivity
  set s : Set (Pt ℤ × Finset (Link ℤ)) :=
    {t | e ∈ shiftLinks t.1 t.2 ∧ ∃ f ∈ shiftLinks t.1 t.2, (0 : ℝ) ≤ (ldist e f : ℝ)}
  set u : Pt ℤ × Finset (Link ℤ) → ℝ≥0∞ := fun q => ‖dirDeriv (R.term q) 0 ![e, e'] ![X, Y]‖₊
  have hsupp : Function.support u ⊆ s := by
    intro q hq
    refine ⟨?_, e, ?_, Nat.cast_nonneg _⟩ <;>
    · by_contra hne
      exact hq (by simp only [u, dd_not_mem hc hN R q hne, nnnorm_zero, ENNReal.coe_zero])
  have hle : ∀ q, u q ≤ (‖K * K‖₊ : ℝ≥0∞) * dirDerivSup (R.term q) 0 ![e, e'] := by
    intro q
    have h1 : dirDeriv (R.term q) 0 ![e, e'] ![X, Y] =
        K * K * dirDeriv (R.term q) 0 ![e, e'] ![K⁻¹ • X, K⁻¹ • Y] := by
      rw [← dd_smul_both hc hN R, smul_smul, smul_smul, mul_inv_cancel₀ hK.ne', one_smul, one_smul]
    have hn : ∀ Z : Lie N, ‖Z‖ ≤ K - 1 → ‖K⁻¹ • Z‖ ≤ 1 := by
      intro Z hZ
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hK, inv_mul_le_iff₀ hK]
      linarith
    have h2 : (‖dirDeriv (R.term q) 0 ![e, e'] ![K⁻¹ • X, K⁻¹ • Y]‖₊ : ℝ≥0∞) ≤
        dirDerivSup (R.term q) 0 ![e, e'] := by
      refine le_iSup₂_of_le (f := fun (Xs : Fin 2 → Lie N) (_ : ∀ i, ‖Xs i‖ ≤ 1) =>
        (‖dirDeriv (R.term q) 0 ![e, e'] Xs‖₊ : ℝ≥0∞)) ![K⁻¹ • X, K⁻¹ • Y] ?_ le_rfl
      intro i
      fin_cases i
      · exact hn X (by simp only [K]; linarith [norm_nonneg Y])
      · exact hn Y (by simp only [K]; linarith [norm_nonneg X])
    have h3 : u q = (‖K * K‖₊ : ℝ≥0∞) *
        ‖dirDeriv (R.term q) 0 ![e, e'] ![K⁻¹ • X, K⁻¹ • Y]‖₊ := by
      simp only [u]
      rw [h1, nnnorm_mul, ENNReal.coe_mul]
    rw [h3]
    gcongr
  have hfin : ∑' q, u q ≠ ⊤ := by
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := ‖K * K‖₊))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun q => (hle q).trans ?_
    gcongr
    exact ENNReal.le_tsum (f := fun es : Fin 1 → Link ℤ =>
      dirDerivSup (wlTerm R.a β q.1) 0 (Fin.cons e es : Fin 2 → Link ℤ)) ![e']
  exact Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 hfin)

private theorem deriv_zero_right (e e' : Link ℤ) (X : Lie N) : R.deriv 0 ![e, e'] ![X, 0] = 0 := by
  unfold WeaklyLocal.deriv
  simp only [dd_zero_right hc hN R, tsum_zero]

private theorem deriv_smul_right (e e' : Link ℤ) (X Y : Lie N) (r : ℝ) :
    R.deriv 0 ![e, e'] ![X, r • Y] = r * R.deriv 0 ![e, e'] ![X, Y] := by
  unfold WeaklyLocal.deriv
  simp only [dd_smul_right hc hN R]
  exact tsum_mul_left

/-- **The gradient part of `AtZero`.** -/
private theorem part_grad (hβ : 0 < β) (hD : ∀ (e : Link ℤ) (X : Lie N), R.deriv 0 ![e] ![X] = 0)
    (e : Link ℤ) (X : Lie N) (φ : Pt ℤ →₀ Lie N) :
    ∑' e' : Link ℤ, R.deriv 0 ![e, e'] ![X, gradFin φ e'] = 0 := by
  classical
  set E := (gradFin φ).support
  obtain ⟨W, hW⟩ := term_second hc hN R hβ e X ⇑φ
  rw [tsum_eq_sum (s := E) fun e' he' => by
    rw [Finsupp.notMem_support_iff.1 he', deriv_zero_right hc hN R]]
  unfold WeaklyLocal.deriv
  rw [← Summable.tsum_finsetSum fun e' _ => summable_dd hc hN R e e' X _]
  have per : ∀ q, ∑ e' ∈ E, dirDeriv (R.term q) 0 ![e, e'] ![X, gradFin φ e'] =
      -dirDeriv (R.term q) 0 ![e] ![W] := by
    intro q
    have h := hW q _ (subset_refl _)
    rw [Lib.Taylor.dirDeriv_one_eq hc hN R q (subset_refl _) 0 e W]
    simp_rw [Lib.Taylor.dirDeriv_two_eq hc hN R q (subset_refl _) 0 e _ X _]
    rw [← map_sum]
    have hs : ∑ e' ∈ E, Lib.Misc.rT (shiftLinks q.1 q.2) (atLink e' (gradFin φ e')) =
        Lib.Misc.rT (shiftLinks q.1 q.2) (grad ⇑φ) := by
      funext f
      simp only [Lib.Misc.rT, atLink, Finset.sum_apply, Finset.sum_pi_single]
      rw [← gradFin_apply]
      split_ifs with hf
      · rfl
      · exact (Finsupp.notMem_support_iff.1 hf).symm
    rw [hs]
    exact eq_neg_of_add_eq_zero_left h
  simp_rw [per]
  rw [tsum_neg]
  have := hD e W
  unfold WeaklyLocal.deriv at this
  rw [this, neg_zero]

/-- **The kernel part of `AtZero`.** -/
private theorem part_kernel (hβ : 0 < β) (hD : ∀ (e : Link ℤ) (X : Lie N), R.deriv 0 ![e] ![X] = 0) :
    R.kernel0.VanishesOnGrad := by
  classical
  intro φ e
  set E := (gradFin φ).support
  have hA : ∀ a, ∑ e' ∈ E, R.deriv 0 ![e, e'] ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a] * gradFin φ e' = 0 := by
    intro a
    set φa : Pt ℤ →₀ Lie N := φ.mapRange (fun r => r • stdOrthonormalBasis ℝ (Lie N) a) (zero_smul ℝ _)
    have hg : ∀ e', gradFin φa e' = gradFin φ e' • stdOrthonormalBasis ℝ (Lie N) a := by
      intro e'
      simp only [gradFin_apply, grad, φa, Finsupp.mapRange_apply, sub_smul]
    have h := part_grad hc hN R hβ hD e (stdOrthonormalBasis ℝ (Lie N) a) φa
    rw [tsum_eq_sum (s := E) fun e' he' => by
      rw [hg, Finsupp.notMem_support_iff.1 he', zero_smul, deriv_zero_right hc hN R]] at h
    rw [← h]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [hg, deriv_smul_right hc hN R, mul_comm]
  rw [tsum_eq_sum (s := E) fun e' he' => by rw [Finsupp.notMem_support_iff.1 he', mul_zero]]
  unfold WeaklyLocal.kernel0 scalarPart
  beta_reduce
  simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hA, Finset.sum_const_zero, mul_zero]

end Terms

theorem atZero {c₁ : ℝ} (hc : LogRadius N c₁) (hN : 0 < N) : _root_.YMFlow.M2.Orbit.AtZero N := by
  intro β hβ R hD
  have hβ0 : 0 < β := by linarith
  exact ⟨part_grad hc hN R hβ0 hD, part_kernel hc hN R hβ0 hD⟩

theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Facts.SU.Stmt N) → _root_.YMFlow.M2.Orbit.Stmt N := by
  intro N hSU hN
  obtain ⟨-, -, -, -, -, ⟨c₁, hc⟩, -⟩ := hSU hN
  exact ⟨identity hc (by omega), atZero hc (by omega)⟩

end YMFlow.M2.Proofs.Orbit
