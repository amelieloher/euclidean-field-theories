module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import YMFlow.Lib.Haar.Haar04
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.SUChart.PJ1
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor18
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor24
public import YMFlow.Lib.Taylor.Taylor27
public import YMFlow.Lib.Taylor.Taylor30
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Defs.Lattice
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Paper.Defs.AppB

/-!
# YMFlow.Lib.SUChart.PJ2

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.CovOps.HessZ`: `hasFDerivAt_lgc`, `hasDerivAt_exp_line`, `bch_fderiv`, `gterm`, `term_line`, `gterm_hasDerivAt`, `gterm_hasDerivAt'`, `abs_gterm_le`, `Stat`, `stat_of_diff`, `gterm_gauge`, `stat_gauge`, …
- `YMFlow.M2.Proofs.CovOps.QCov`: `TD_of_contDiffAt`, `q_magTilde`, `qF`, `qD`, `Good`, `eventually_good`, `qD_const`, `qF_dq`, `qF_eq`, `qF_zero`, `qF_mag`, `qF_intw`, …
-/

@[expose] public section

section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology
open Filter

namespace YMFlow.Lib.SUChart

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-! ## The derivative of `bch` at `0` -/

theorem hasFDerivAt_lgc : HasFDerivAt (YMFlow.Lib.Taylor.lgc N) (skewL N) 1 := by
  have h1 : HasFDerivAt (lmat N) (ContinuousLinearMap.id ℝ (Mat N)) 1 := by
    have h := (hasStrictFDerivAt_exp_mat (N := N)).to_localInverse.hasFDerivAt
    rw [NormedSpace.exp_zero] at h
    exact h
  have h2 : HasFDerivAt (lg N) (skewL N) 1 := (skewL N).hasFDerivAt.comp (1 : Mat N) h1
  exact h2.congr_of_eventuallyEq YMFlow.Lib.Taylor.eventually_lgc

theorem hasDerivAt_exp_line (x : Lie N) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • x).mat) x.mat 0 := by
  have := hasDerivAt_exp_smul_const (𝕂 := ℝ) x.mat (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at this
  exact this

theorem bch_fderiv (x y : Lie N) : fderiv ℝ (YMFlow.Lib.Taylor.bch N) 0 (x, y) = x + y := by
  have hd : DifferentiableAt ℝ (YMFlow.Lib.Taylor.bch N) ((0 : ℝ) • (x, y)) := YMFlow.Lib.Taylor.contDiff_bch.contDiffAt.differentiableAt (by norm_num)
  have hl : HasDerivAt (fun s : ℝ => s • (x, y)) (x, y) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (x, y)
  have h1 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • x).mat * NormedSpace.exp (s • y).mat)
      (x.mat + y.mat) 0 := by
    have := (hasDerivAt_exp_line x).mul (hasDerivAt_exp_line y)
    simp only [zero_smul, mat_zero, NormedSpace.exp_zero, mul_one, one_mul] at this
    exact this
  have h3 : HasFDerivAt (YMFlow.Lib.Taylor.lgc N) (skewL N)
      (NormedSpace.exp ((0 : ℝ) • x).mat * NormedSpace.exp ((0 : ℝ) • y).mat) := by
    simp only [zero_smul, mat_zero, NormedSpace.exp_zero, mul_one]
    exact hasFDerivAt_lgc
  have h4 : HasDerivAt (fun s : ℝ => YMFlow.Lib.Taylor.bch N (s • (x, y))) (skewL N (x.mat + y.mat)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := YMFlow.Lib.Taylor.lgc N)
      (f := fun s : ℝ => NormedSpace.exp (s • x).mat * NormedSpace.exp (s • y).mat) (0 : ℝ) h3 h2
  have h5 : skewL N (x.mat + y.mat) = x + y := by
    rw [map_add, YMFlow.Lib.SUChart.skewL_apply_Mixed, YMFlow.Lib.SUChart.skewL_apply_Mixed, skewPart_mat, skewPart_mat]
  rw [h5] at h4
  have := h1.unique h4
  rwa [zero_smul] at this

/-! ## The first derivative of the terms -/

/-- The derivative of the term `(p,S)` at the link `e` in the direction `Y`. -/
def gterm (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) : ℝ :=
  fderiv ℝ (chart (W.a q.2) q.2 (translate q.1 U)) 0 (YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e Y)

theorem term_line (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) (s : ℝ) :
    W.a q.2 (translate q.1 (expMul (s • atLink e Y) U)) =
      chart (W.a q.2) q.2 (translate q.1 U) (s • YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e Y) := by
  apply W.dep q.2
  intro l hl
  have hl' : l ∈ q.2 := hl
  simp only [translate, expMul, extendZero, dif_pos hl', Pi.smul_apply, YMFlow.Lib.Taylor.rv_CovOps, atLink, Pi.single_apply]

theorem gterm_hasDerivAt (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) :
    HasDerivAt (fun s : ℝ => W.a q.2 (translate q.1 (expMul (s • atLink e Y) U))) (gterm W U e Y q) 0 := by
  simp only [term_line]
  have hc := YMFlow.Lib.Taylor.contDiff_chart (W.smooth q.2) (W.dep q.2) (translate q.1 U)
  have hl : HasDerivAt (fun s : ℝ => s • YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e Y) (YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e Y) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e Y)
  have hd : HasFDerivAt (chart (W.a q.2) q.2 (translate q.1 U))
      (fderiv ℝ (chart (W.a q.2) q.2 (translate q.1 U)) 0) ((0 : ℝ) • YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e Y) := by
    rw [zero_smul]; exact (hc.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
  exact hd.comp_hasDerivAt (0 : ℝ) hl

theorem gterm_hasDerivAt' (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => W.a q.2 (translate q.1 (expMul (s • atLink e Y) U)) - W.a q.2 (translate q.1 U))
      (gterm W (expMul (s₀ • atLink e Y) U) e Y q) s₀ := by
  have h := gterm_hasDerivAt W (expMul (s₀ • atLink e Y) U) e Y q
  have h2 : HasDerivAt (fun σ : ℝ => W.a q.2 (translate q.1 (expMul (σ • atLink e Y)
      (expMul (s₀ • atLink e Y) U)))) (gterm W (expMul (s₀ • atLink e Y) U) e Y q) (s₀ - s₀) := by
    rw [sub_self]; exact h
  have h3 := (HasDerivAt.comp_sub_const s₀ s₀ h2).sub_const (W.a q.2 (translate q.1 U))
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only
  rw [← YMFlow.Lib.Taylor.atLink_smul_add, add_sub_cancel]

theorem abs_gterm_le (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) : |gterm W U e Y q| ≤ YMFlow.Lib.Taylor.wt W e e q * ‖Y‖ := by
  by_cases h : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2
  · have h1 : ‖fderiv ℝ (chart (W.a q.2) q.2 (translate q.1 U)) 0‖ ≤ (cNorm (W.a q.2) q.2 4).toReal := by
      rw [← norm_iteratedFDeriv_one]
      exact YMFlow.Lib.Taylor.norm_derivX_le W q.2 _ (by norm_num)
    have h2 : (cNorm (W.a q.2) q.2 4).toReal ≤ YMFlow.Lib.Taylor.wt W e e q := by
      unfold YMFlow.Lib.Taylor.wt
      rw [if_pos ⟨h, h⟩]
      have hd : (0 : ℝ) ≤ dOrigin q.2 := Nat.cast_nonneg _
      exact le_mul_of_one_le_left ENNReal.toReal_nonneg (one_le_pow₀ (by linarith))
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul (h1.trans h2) (YMFlow.Lib.Taylor.norm_rv_le_CovOps _ _ _ _) (norm_nonneg _) (YMFlow.Lib.Taylor.wt_nonneg W e e q)
  · unfold gterm
    rw [YMFlow.Lib.Taylor.rv_eq_zero_CovOps _ _ _ _ h, map_zero, abs_zero]
    exact mul_nonneg (YMFlow.Lib.Taylor.wt_nonneg W e e q) (norm_nonneg _)

/-- The field `U` is stationary for the action. -/
def Stat (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) : Prop := ∀ e Y, ∑' q, gterm W U e Y q = 0

theorem stat_of_diff (W : LocalTerms N c Cj) (U : Field ℤ (SU N))
    (h : ∀ e Y, HasDerivAt (fun s : ℝ => W.diff U (expMul (s • atLink e Y) U)) 0 0) : Stat W U := by
  intro e Y
  have hu : Summable fun q => YMFlow.Lib.Taylor.wt W e e q * ‖Y‖ := (YMFlow.Lib.Taylor.wt_sum W e e).1.mul_right _
  have hg0 : Summable fun q : Pt ℤ × Finset (Link ℤ) =>
      W.a q.2 (translate q.1 (expMul ((0 : ℝ) • atLink e Y) U)) - W.a q.2 (translate q.1 U) := by
    simp only [YMFlow.Lib.Misc.expMul_zero_smul, sub_self]
    exact summable_zero
  have h1 := hasDerivAt_tsum hu (fun q s => gterm_hasDerivAt' W U e Y q s)
    (fun q s => by rw [Real.norm_eq_abs]; exact abs_gterm_le W _ e Y q) hg0 (0 : ℝ)
  have h2 := h1.unique (h e Y)
  simpa only [YMFlow.Lib.Misc.expMul_zero_smul] using h2

theorem gterm_gauge (W : LocalTerms N c Cj) (g : Gauge ℤ N) (U : Field ℤ (SU N)) (e : Link ℤ) (Y : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) :
    gterm W (gaugeAct g U) e Y q = gterm W U e (adSU (g e.1)⁻¹ Y) q := by
  have h1 := gterm_hasDerivAt W (gaugeAct g U) e Y q
  have h2 := gterm_hasDerivAt W U e (adSU (g e.1)⁻¹ Y) q
  refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  simp only
  rw [expMul_gaugeAct, YMFlow.Lib.Misc.translate_gaugeAct, W.gauge]
  congr 3
  funext l
  simp only [Pi.smul_apply, atLink, Pi.single_apply, adSU_smul]
  split_ifs with h
  · rw [h]
  · rw [adSU_zero]

theorem stat_gauge (W : LocalTerms N c Cj) (g : Gauge ℤ N) (U : Field ℤ (SU N)) (h : Stat W U) :
    Stat W (gaugeAct g U) := by
  intro e Y
  simp only [gterm_gauge]
  exact h e _

/-! ## The mixed derivative -/

/-- The correction `[ψ(x_e),X'] - D²bch(0)[(0,B_e),(X',0)]`. -/
def zcor (X' V B : Lie N) : Lie N := YMFlow.Lib.SUChart.br_HSForm V X' - fderiv ℝ (fderiv ℝ (YMFlow.Lib.Taylor.bch N)) 0 (0, B) (X', 0)

section Mixed
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem hasDerivAt_line (y : E) : HasDerivAt (fun s : ℝ => ((0 : E), s • y)) (0, y) 0 := by
  refine (hasDerivAt_const (0 : ℝ) (0 : E)).prodMk ?_
  simpa using (hasDerivAt_id (0 : ℝ)).smul_const y

theorem line_zero (y : E) : ((0 : E), (0 : ℝ) • y) = 0 := by rw [zero_smul]; rfl

theorem hasDerivAt_comp_line {β : E × E → G} (hβ : DifferentiableAt ℝ β 0) (y : E) :
    HasDerivAt (fun s : ℝ => β (0, s • y)) (fderiv ℝ β 0 (0, y)) 0 := by
  have hd : HasFDerivAt β (fderiv ℝ β 0) ((0 : E), (0 : ℝ) • y) := by
    rw [line_zero]; exact hβ.hasFDerivAt
  exact hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line y)

theorem hasDerivAt_fderiv_line {β : E × E → E} (hβ : ContDiff ℝ 4 β) (x y : E) :
    HasDerivAt (fun s : ℝ => fderiv ℝ β (0, s • y) (x, 0)) (fderiv ℝ (fderiv ℝ β) 0 (0, y) (x, 0)) 0 := by
  have hs : ContDiff ℝ 3 (fderiv ℝ β) := hβ.fderiv_right (by norm_num)
  have h1 := hasDerivAt_comp_line (hs.contDiffAt.differentiableAt (by norm_num)) y
  have h2 := h1.clm_apply (hasDerivAt_const (0 : ℝ) ((x, 0) : E × E))
  simpa using h2

theorem clm_line {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : V → V →L[ℝ] ℝ}
    {H' : V →L[ℝ] V →L[ℝ] ℝ} {c d : ℝ → V} {c' d' c0 d0 : V} (hc0 : c 0 = c0) (hd0 : d 0 = d0)
    (hH : HasFDerivAt H H' c0) (hc : HasDerivAt c c' 0) (hd : HasDerivAt d d' 0) :
    HasDerivAt (fun s => H (c s) (d s)) (H' c' d0 + H c0 d') 0 := by
  subst hc0 hd0
  exact (hH.comp_hasDerivAt (0 : ℝ) hc).clm_apply hd

theorem mixed_gen {φ : Type} [Fintype φ] {β : E × E → E} (hβ : ContDiff ℝ 4 β) (h0 : β 0 = 0)
    (h1 : ∀ x y, fderiv ℝ β 0 (x, y) = x + y) (F : (φ → E) → ℝ) (hF : ContDiff ℝ 4 F) (a b : φ → E) :
    HasDerivAt (fun s : ℝ => fderiv ℝ F (fun l => β (0, s • b l)) (fun l => fderiv ℝ β (0, s • b l) (a l, 0)))
      (fderiv ℝ (fderiv ℝ F) 0 b a +
        fderiv ℝ F 0 (fun l => fderiv ℝ (fderiv ℝ β) 0 (0, b l) (a l, 0))) 0 := by
  have hc : HasDerivAt (fun s : ℝ => (fun l => β (0, s • b l) : φ → E)) b 0 := by
    refine hasDerivAt_pi.2 fun l => ?_
    have := hasDerivAt_comp_line (hβ.contDiffAt.differentiableAt (by norm_num)) (b l)
    rwa [h1, zero_add] at this
  have hd2 : HasDerivAt (fun s : ℝ => (fun l => fderiv ℝ β (0, s • b l) (a l, 0) : φ → E))
      (fun l => fderiv ℝ (fderiv ℝ β) 0 (0, b l) (a l, 0)) 0 :=
    hasDerivAt_pi.2 fun l => hasDerivAt_fderiv_line hβ (a l) (b l)
  have hc0 : (fun l => β (0, (0 : ℝ) • b l) : φ → E) = 0 := by
    funext l; rw [line_zero]; exact h0
  have hd0 : (fun l => fderiv ℝ β (0, (0 : ℝ) • b l) (a l, 0) : φ → E) = a := by
    funext l
    rw [line_zero, h1, add_zero]
  have hs : ContDiff ℝ 3 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  exact clm_line (H := fderiv ℝ F) hc0 hd0 (hs.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt hc hd2

/-- The derivative in `r` at `r = 0` of `F(β(r a, s b))`. -/
theorem first_gen {φ : Type} [Fintype φ] {β : E × E → E} (hβ : ContDiff ℝ 4 β) (F : (φ → E) → ℝ)
    (hF : ContDiff ℝ 4 F) (a b : φ → E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => F (fun l => β (r • a l, s • b l)))
      (fderiv ℝ F (fun l => β (0, s • b l)) (fun l => fderiv ℝ β (0, s • b l) (a l, 0))) 0 := by
  have hc : HasDerivAt (fun r : ℝ => (fun l => β (r • a l, s • b l) : φ → E))
      (fun l => fderiv ℝ β (0, s • b l) (a l, 0)) 0 := by
    refine hasDerivAt_pi.2 fun l => ?_
    have hl : HasDerivAt (fun r : ℝ => (r • a l, s • b l)) (a l, 0) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const (0 : ℝ) (s • b l))
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (a l)
    have hd : HasFDerivAt β (fderiv ℝ β (0, s • b l)) ((0 : ℝ) • a l, s • b l) := by
      rw [zero_smul]; exact (hβ.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) hl
  have hd : HasFDerivAt F (fderiv ℝ F (fun l => β (0, s • b l))) (fun l => β ((0 : ℝ) • a l, s • b l)) := by
    simp only [zero_smul]; exact (hF.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
  exact hd.comp_hasDerivAt (0 : ℝ) hc

end Mixed

/-! ## The Hessian on a covariant gradient -/

/-- `(r,s) ↦ a_S(θ_p exp(rX'_e) exp(sB) U)` by `bch`, for `(r,s)` near `0`. -/
theorem eventually_term_bch (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e : Link ℤ) (X' : Lie N)
    (B : Field ℤ (Lie N)) (q : Pt ℤ × Finset (Link ℤ)) : ∀ᶠ w : ℝ × ℝ in 𝓝 (0, 0),
      W.a q.2 (translate q.1 (expMul (w.2 • atLink e X') (expMul (w.1 • B) U))) =
        chart (W.a q.2) q.2 (translate q.1 U)
          (fun l => YMFlow.Lib.Taylor.bch N (w.2 • YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e X' l, w.1 • YMFlow.Lib.Taylor.rB q.2 q.1 B l)) := by
  have hl : ∀ l : q.2, ∀ᶠ w : ℝ × ℝ in 𝓝 (0, 0), expSU (YMFlow.Lib.Taylor.bch N (w.2 • YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e X' l, w.1 • YMFlow.Lib.Taylor.rB q.2 q.1 B l)) =
      expSU (w.2 • YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e X' l) * expSU (w.1 • YMFlow.Lib.Taylor.rB q.2 q.1 B l) := by
    intro l
    have hc : Continuous fun w : ℝ × ℝ =>
        ((w.2 • YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e X' l, w.1 • YMFlow.Lib.Taylor.rB q.2 q.1 B l) : Lie N × Lie N) := by fun_prop
    have ht := hc.tendsto (0, 0)
    simp only [zero_smul] at ht
    exact ht.eventually YMFlow.Lib.Taylor.eventually_bch
  filter_upwards [Filter.eventually_all.2 hl] with w hw
  apply W.dep q.2
  intro l hlS
  have hl' : l ∈ q.2 := hlS
  simp only [translate, expMul, extendZero, dif_pos hl', Pi.smul_apply]
  rw [hw ⟨l, hl'⟩, mul_assoc]
  simp only [YMFlow.Lib.Taylor.rv_CovOps, YMFlow.Lib.Taylor.rB, atLink, Pi.single_apply]

/-- The same function by the gauge invariance, for `B = ∇_Uψ`. -/
theorem term_gauge (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e : Link ℤ) (X' : Lie N) (p : Pt ℤ) (Y : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) (r s : ℝ) :
    W.a q.2 (translate q.1 (expMul (r • atLink e X') (expMul (s • covGradZ U (Pi.single p Y)) U))) =
      W.a q.2 (translate q.1 (expMul (r • atLink e
        (adSU (expSU (s • (Pi.single p Y : Pt ℤ → Lie N) e.1)) X')) U)) := by
  rw [expMul_grad, expMul_gaugeAct, YMFlow.Lib.Misc.translate_gaugeAct, W.gauge]
  generalize (Pi.single p Y : Pt ℤ → Lie N) = ψ
  congr 3
  funext l
  simp only [Pi.smul_apply, atLink, Pi.single_apply, adSU_smul]
  split_ifs with h
  · subst h; rw [expSU_inv, neg_neg]
  · rw [adSU_zero]

theorem rv_add (S : Finset (Link ℤ)) (p : Pt ℤ) (e : Link ℤ) (X' Y' : Lie N) :
    YMFlow.Lib.Taylor.rv_CovOps S p e (X' + Y') = YMFlow.Lib.Taylor.rv_CovOps S p e X' + YMFlow.Lib.Taylor.rv_CovOps S p e Y' := by
  funext l; simp only [YMFlow.Lib.Taylor.rv_CovOps, Pi.add_apply]; split_ifs <;> simp

theorem hasDerivAt_rv (S : Finset (Link ℤ)) (p : Pt ℤ) (e : Link ℤ) (V X' : Lie N) :
    HasDerivAt (fun s : ℝ => YMFlow.Lib.Taylor.rv_CovOps S p e (adSU (expSU (s • V)) X')) (YMFlow.Lib.Taylor.rv_CovOps S p e (YMFlow.Lib.SUChart.br_HSForm V X')) 0 := by
  refine hasDerivAt_pi.2 fun l => ?_
  simp only [YMFlow.Lib.Taylor.rv_CovOps]
  split_ifs
  · exact YMFlow.Lib.Taylor.hasDerivAt_adSU_zero V X'
  · exact hasDerivAt_const _ _

theorem snd_term (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e : Link ℤ) (X' : Lie N) (p : Pt ℤ) (Y : Lie N)
    (q : Pt ℤ × Finset (Link ℤ)) :
    fderiv ℝ (fderiv ℝ (chart (W.a q.2) q.2 (translate q.1 U))) 0
      (YMFlow.Lib.Taylor.rB q.2 q.1 (covGradZ U (Pi.single p Y))) (YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e X') =
      gterm W U e (zcor X' ((Pi.single p Y : Pt ℤ → Lie N) e.1) (covGradZ U (Pi.single p Y) e)) q := by
  set ψ : Pt ℤ → Lie N := Pi.single p Y
  set B := covGradZ U ψ
  set F := chart (W.a q.2) q.2 (translate q.1 U) with hFdef
  have hF : ContDiff ℝ 4 F := YMFlow.Lib.Taylor.contDiff_chart (W.smooth q.2) (W.dep q.2) (translate q.1 U)
  set a := YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e X'
  set b := YMFlow.Lib.Taylor.rB q.2 q.1 B
  have h1 := mixed_gen YMFlow.Lib.Taylor.contDiff_bch YMFlow.Lib.Taylor.bch_zero bch_fderiv F hF a b
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ F 0 (YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e (adSU (expSU (s • ψ e.1)) X')))
      (fderiv ℝ F 0 (YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e (YMFlow.Lib.SUChart.br_HSForm (ψ e.1) X'))) 0 :=
    (fderiv ℝ F 0).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_rv q.2 q.1 e (ψ e.1) X')
  have hev : (fun s : ℝ => fderiv ℝ F 0 (YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e (adSU (expSU (s • ψ e.1)) X'))) =ᶠ[𝓝 0]
      fun s => fderiv ℝ F (fun l => YMFlow.Lib.Taylor.bch N (0, s • b l)) (fun l => fderiv ℝ (YMFlow.Lib.Taylor.bch N) (0, s • b l) (a l, 0)) := by
    filter_upwards [(eventually_term_bch W U e X' B q).curry_nhds] with s hs
    have d1 := gterm_hasDerivAt W U e (adSU (expSU (s • ψ e.1)) X') q
    have d2 := first_gen YMFlow.Lib.Taylor.contDiff_bch F hF a b s
    refine d1.unique (d2.congr_of_eventuallyEq ?_)
    filter_upwards [hs] with r hr
    rw [← term_gauge W U e X' p Y q r s]
    exact hr
  have h3 := (h1.congr_of_eventuallyEq hev).unique h2
  have hE : (fun l => fderiv ℝ (fderiv ℝ (YMFlow.Lib.Taylor.bch N)) 0 (0, b l) (a l, 0)) =
      YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e (fderiv ℝ (fderiv ℝ (YMFlow.Lib.Taylor.bch N)) 0 (0, B e) (X', 0)) := by
    funext l
    simp only [a, b, YMFlow.Lib.Taylor.rv_CovOps, YMFlow.Lib.Taylor.rB]
    split_ifs with h
    · rw [h]
    · rw [show ((0 : Lie N), (0 : Lie N)) = 0 from rfl, map_zero]
  rw [hE] at h3
  have hz : YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e (YMFlow.Lib.SUChart.br_HSForm (ψ e.1) X') = YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e (zcor X' (ψ e.1) (B e)) +
      YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e (fderiv ℝ (fderiv ℝ (YMFlow.Lib.Taylor.bch N)) 0 (0, B e) (X', 0)) := by
    rw [← rv_add, zcor, sub_add_cancel]
  rw [hz, map_add] at h3
  exact add_right_cancel h3

/-- **The Hessian vanishes on covariant gradients at a stationary field.** -/
theorem hess_grad (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (hU : Stat W U) (e : Link ℤ) (X' : Lie N)
    (p : Pt ℤ) (Y : Lie N) (s : Finset (Link ℤ)) (hs : ∀ f ∉ s, covGradZ U (Pi.single p Y) f = 0) :
    ∑ f ∈ s, actionHess W U e f X' (covGradZ U (Pi.single p Y) f) = 0 := by
  set B := covGradZ U (Pi.single p Y)
  simp only [YMFlow.Lib.Taylor.actionHess_eq]
  rw [← Summable.tsum_finsetSum fun f _ => summable_hterm W U e f X' (B f)]
  rw [← hU e (zcor X' ((Pi.single p Y : Pt ℤ → Lie N) e.1) (B e))]
  refine tsum_congr fun q => ?_
  rw [← snd_term]
  have hb : YMFlow.Lib.Taylor.rB q.2 q.1 B = ∑ f ∈ s, YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 f (B f) := by
    funext l
    rw [Finset.sum_apply]
    simp only [YMFlow.Lib.Taylor.rv_CovOps, YMFlow.Lib.Taylor.rB]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hs _ h
  change _ = fderiv ℝ (fderiv ℝ (chart (W.a q.2) q.2 (translate q.1 U))) 0 (YMFlow.Lib.Taylor.rB q.2 q.1 B) (YMFlow.Lib.Taylor.rv_CovOps q.2 q.1 e X')
  rw [hb, map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [YMFlow.Lib.Taylor.hterm_symm, YMFlow.Lib.Taylor.hterm_chart_CovOps, iteratedFDeriv_two_apply]
  rfl

/-! ## Stationarity of the magnetic fields -/

theorem stat_magField (K : Construction N ε) (hI : M2.Image.Stmt N ε K) : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ X : Lie N,
    ‖X‖ = 1 → ∀ (c : ℝ) (Cj : ℕ → ℝ) (W : LocalAction N c Cj) (t : ℝ), |t| ≤ t₀ →
      Stat W.toLocalTerms (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB 1) X t) ∧ Stat W.toLocalTerms (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t) := by
  obtain ⟨t₀, ht₀, h⟩ := hI
  have hst : ∀ X : Lie N, ‖X‖ = 1 → ∀ (c : ℝ) (Cj : ℕ → ℝ) (W : LocalAction N c Cj) (t : ℝ), |t| ≤ t₀ →
      Stat W.toLocalTerms (magField X t) := fun X hX c Cj W t ht =>
    stat_of_diff _ _ fun e Y => (h X hX t ht).2 c Cj W e Y
  refine ⟨t₀, ht₀, fun X hX c Cj W t ht => ⟨?_, ?_⟩⟩
  · rw [← YMFlow.Lib.Taylor.magField_eq_CovOps]; exact hst X hX c Cj W t ht
  · rw [← YMFlow.Lib.Taylor.magTilde_eq_CovOps]
    refine stat_gauge _ _ _ (hst X hX c Cj W _ ?_)
    have hb : (1 : ℝ) ≤ (K.b : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) K.three_le_b)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (K.b : ℝ) ^ 2)]
    exact (div_le_self (abs_nonneg _) hb).trans ht

end YMFlow.Lib.SUChart
end
end

section

noncomputable section

open scoped Matrix.Norms.Frobenius Topology
open Filter

namespace YMFlow.Lib.SUChart

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-! ## Taylor data of `C²` functions -/

theorem TD_of_contDiffAt {f : ℝ → ℝ} (h : ContDiffAt ℝ 2 f 0) : ∃ d, YMFlow.Lib.Taylor.TD f d := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f t := h.eventually (by decide)
  have h2 : ContDiffAt ℝ 1 (deriv f) 0 := by
    have := h.fderiv_right (m := 1) (by norm_num)
    exact this.clm_apply contDiffAt_const
  refine ⟨![f 0, deriv f 0, deriv (deriv f) 0 / 2], rfl, deriv f, ?_, rfl, ?_⟩
  · exact h1.mono fun t ht => (ht.differentiableAt (by norm_num)).hasDerivAt
  · have := (h2.differentiableAt (by norm_num)).hasDerivAt
    have e : 2 * (![f 0, deriv f 0, deriv (deriv f) 0 / 2] : Fin 3 → ℝ) 2 = deriv (deriv f) 0 := by
      show 2 * (deriv (deriv f) 0 / 2) = _
      ring
    rw [e]; exact this

/-! ## `Q(Ũ^{(t)}) = U^{(t)}` -/

/-- `Q` at the translates of `Ũ^{(t)}`, from l.image (i). -/
theorem q_magTilde (K : Construction N ε) (X : Lie N) (t : ℝ) (y : Pt ℤ) (i : Dir)
    (hsm : ∀ p, absSU (hol (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t) p) ≤ K.δ₀)
    (him : K.q i (translate (coarseZ K.b y) (magField X (t / (K.b : ℝ) ^ 2))) = magField X t (y, i)) :
    K.q i (translate (coarseZ K.b y) (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t)) = magField X t (y, i) := by
  set M := magField X (t / (K.b : ℝ) ^ 2)
  set G := cellTreeGaugeZ K.b M
  have hG : ∀ u, G (coarseZ K.b u) = 1 := by
    intro u
    simp only [G, M, YMFlow.Lib.Taylor.cellTreeGaugeZ_magField, YMFlow.Lib.Taylor.phB, coarseZ, Int.mul_emod_right, Int.cast_zero, mul_zero]
    rw [zero_smul, YMFlow.Lib.SUChart.expSU_zero']
  have e : YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t = gaugeAct G M := (YMFlow.Lib.Taylor.magTilde_eq_CovOps K.b X t).symm
  have hh : ∀ (U : Field ℤ (SU N)) (v : Pt ℤ) (p : Plaq ℤ), hol (translate v U) p = hol U (p.1 + v, p.2) := by
    intro U v p
    simp only [hol, translate, add_right_comm]
  have hM : ∀ p, absSU (hol M p) ≤ K.δ₀ := fun p => by
    have := hsm p
    rwa [e, YMFlow.Lib.Haar.absSU_hol_gauge] at this
  rw [e, YMFlow.Lib.Misc.translate_gaugeAct, YMFlow.Lib.Torus.q_gauge K _ _ i (fun p => by rw [hh]; exact hM _)
    (fun p => by rw [YMFlow.Lib.Haar.absSU_hol_gauge, hh]; exact hM _), him, zero_add, hG]
  have : coarseZ K.b (unit i) + coarseZ K.b y = coarseZ K.b (unit i + y) := by
    funext k; simp only [coarseZ, Pi.add_apply]; ring
  rw [this, hG, one_mul, _root_.inv_one, mul_one]

/-! ## The entries of `Q'` -/

/-- The literal entries of `qPrime`. -/
def qF (K : Construction N ε) (X : Lie N) (t : ℝ) (y y' : Pt ℤ) : Matrix (CellIdx 1 N) (CellIdx K.b N) ℝ :=
  fun a a' => inner ℝ (lieBasis N a.2.2)
    (qDerivAt K (magTilde K.b X t) (magField X t) (a.link y) (a'.link y') (lieBasis N a'.2.2))

/-- The derivative of `Q` at `Ũ^{(t)}` in the row `0`. -/
def qD (K : Construction N ε) (X : Lie N) (t : ℝ) (i : Dir) (e : Link ℤ) (Y : Lie N) : Lie N :=
  dq K (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t) i (atLink e Y)

/-- The fields `Ũ^{(t)}` for which l.image (i) and the bounds of the plaquettes hold. -/
def Good (K : Construction N ε) (X : Lie N) (t : ℝ) : Prop :=
  (∀ p, absSU (hol (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t) p) < K.δ₀) ∧
    ∀ (y : Pt ℤ) (i : Dir), K.q i (translate (coarseZ K.b y) (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t)) = magField X t (y, i)

theorem eventually_good (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Good K X t := by
  obtain ⟨t₀, ht₀, h⟩ := hI
  obtain ⟨η, hη, h1⟩ := exists_small_hol (YMFlow.Lib.Misc.K_N_pos K) K.b (YMFlow.Lib.Misc.K_b_pos K) X K.δ₀_pos
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min ht₀ hη)] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have hs := h1 t (ht.trans_le (min_le_right _ _))
  exact ⟨hs, fun y i => q_magTilde K X t y i (fun p => (hs p).le)
    ((h X hX t (ht.le.trans (min_le_left _ _))).1 y i)⟩

theorem qD_const (K : Construction N ε) (X : Lie N) (t : ℝ) (ht : Good K X t) (i : Dir) (e : Link ℤ)
    (Y : Lie N) (r : ℝ) :
    qD K X t i e (adSU (expSU (r • X)) Y) = adSU (expSU (r • X)) (qD K X t i e Y) := by
  have h := dq_gauge K (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t) ht.1 (fun _ => expSU (r • X)) i e (adSU (expSU (r • X)) Y)
  rw [gaugeAct_const_linF] at h
  simp only [YMFlow.Lib.SUChart.adSU_inv_adSU] at h
  exact h

/-- The entries of `Q'` by the derivative at the translate of `Ũ^{(t)}`. -/
theorem qF_dq (K : Construction N ε) (X : Lie N) (t : ℝ) (ht : Good K X t) (y z : Pt ℤ) (a : CellIdx 1 N)
    (a' : CellIdx K.b N) :
    qF K X t y (y + z) a a' = inner ℝ (lieBasis N a.2.2)
      (dq K (translate (coarseZ K.b y) (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t)) a.2.1
        (atLink (a'.link z) (lieBasis N a'.2.2))) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  set U := YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t
  have hf1 : (a.link y).1 = y := by
    funext k
    have : ((a.1 k : ℕ) : ℤ) = 0 := by have := (a.1 k).2; omega
    simp only [CellIdx.link, this]; simp
  have hf : a.link y = (y, a.2.1) := Prod.ext hf1 rfl
  unfold qF qDerivAt
  congr 1
  rw [YMFlow.Lib.Taylor.magTilde_eq_CovOps, hf, show YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t = U from rfl]
  simp only
  have hV := ht.2 y a.2.1
  have htr : ∀ r : ℝ, translate (coarseZ K.b y) (expMul (r • atLink (a'.link (y + z)) (lieBasis N a'.2.2)) U) =
      expMul (r • atLink (a'.link z) (lieBasis N a'.2.2)) (translate (coarseZ K.b y) U) := by
    intro r
    funext l
    simp only [translate, expMul, Pi.smul_apply, atLink, Pi.single_apply]
    congr 4
    have := link_shift_iff l (a'.link z) 0 (coarseZ K.b y)
    rw [zero_add, add_zero, ← link_add' K.b y z a'] at this
    exact propext this
  simp only [htr]
  rw [← hV]
  refine (hasDerivAt_dq K _ (fun p => ?_) a.2.1 (atLink (a'.link z) (lieBasis N a'.2.2))).deriv
  rw [YMFlow.Lib.Taylor.translate_linF K.b hb, YMFlow.Lib.Haar.absSU_hol_gauge]
  exact (ht.1 p).le

/-- The entries of `Q'` by the derivative in the row `0`. -/
theorem qF_eq (K : Construction N ε) (X : Lie N) (t : ℝ) (ht : Good K X t) (y z : Pt ℤ) (a : CellIdx 1 N)
    (a' : CellIdx K.b N) :
    qF K X t y (y + z) a a' = inner ℝ (lieBasis N a.2.2)
      (adSU (expSU ((t * ((y 0 : ℝ) * (z 1 : ℝ))) • X)) (qD K X t a.2.1 (a'.link z) (lieBasis N a'.2.2))) := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  set s := t * ((y 0 : ℝ) * (z 1 : ℝ)) with hs
  rw [qF_dq K X t ht, YMFlow.Lib.Taylor.translate_linF K.b hb, dq_gauge K _ ht.1]
  have g1 : magGammaGauge K.b X t y 0 = 1 := by
    simp only [magGammaGauge, Pi.zero_apply, Int.zero_ediv, Int.cast_zero, mul_zero, neg_zero, zero_smul,
      YMFlow.Lib.SUChart.expSU_zero']
  have g2 : (magGammaGauge K.b X t y (a'.link z).1)⁻¹ = expSU (s • X) := by
    simp only [magGammaGauge, div_linkz K.b hb z a']
    rw [expSU_inv, neg_neg]
    congr 2
    rw [hs]; ring
  rw [g1, adSU_one, g2]
  congr 1
  exact qD_const K X t ht a.2.1 _ _ s

theorem qF_zero (K : Construction N ε) (X : Lie N) (t : ℝ) (ht : Good K X t) (z : Pt ℤ) (a : CellIdx 1 N)
    (a' : CellIdx K.b N) :
    qF K X t 0 z a a' = inner ℝ (lieBasis N a.2.2) (qD K X t a.2.1 (a'.link z) (lieBasis N a'.2.2)) := by
  have := qF_eq K X t ht 0 z a a'
  simpa [YMFlow.Lib.SUChart.expSU_zero', adSU_one] using this

theorem qF_mag (K : Construction N ε) (X : Lie N) (t : ℝ) (ht : Good K X t) (y z : Pt ℤ) :
    qF K X t y (y + z) = YMFlow.Lib.Taylor.blkC 1 (YMFlow.Lib.Taylor.Ead X (t * ((y 0 : ℝ) * (z 1 : ℝ)))) * qF K X t 0 z := by
  ext a a'
  rw [YMFlow.Lib.Taylor.blkC_mul_apply, qF_eq K X t ht, YMFlow.Lib.Taylor.inner_adSU_expand]
  exact Finset.sum_congr rfl fun l _ => by rw [qF_zero K X t ht]; rfl

theorem qF_intw (K : Construction N ε) (X : Lie N) (t : ℝ) (ht : Good K X t) (z : Pt ℤ) :
    YMFlow.Lib.Taylor.blkC 1 (adMat X) * qF K X t 0 z = qF K X t 0 z * YMFlow.Lib.Taylor.blkC K.b (adMat X) := by
  ext a a'
  rw [YMFlow.Lib.Taylor.blkC_mul_apply, mul_blkC_apply]
  set M : LieEnd N := Matrix.of fun γ δ =>
    inner ℝ (lieBasis N γ) (qD K X t a.2.1 (a'.link z) (lieBasis N δ))
  have hM : ∀ r, M = YMFlow.Lib.Taylor.Ead X r * M * (YMFlow.Lib.Taylor.Ead X r).transpose := by
    intro r
    ext γ δ
    have e1 : M γ δ = inner ℝ (lieBasis N γ) (adSU (expSU (r • X))
        (qD K X t a.2.1 (a'.link z) (adSU (expSU (r • X))⁻¹ (lieBasis N δ)))) := by
      rw [← qD_const K X t ht, YMFlow.Lib.SUChart.adSU_adSU_inv]; rfl
    have e2 : qD K X t a.2.1 (a'.link z) (adSU (expSU (r • X))⁻¹ (lieBasis N δ)) =
        ∑ δ', YMFlow.Lib.Taylor.Ead X r δ δ' • qD K X t a.2.1 (a'.link z) (lieBasis N δ') := by
      have hY : adSU (expSU (r • X))⁻¹ (lieBasis N δ) = ∑ δ', YMFlow.Lib.Taylor.Ead X r δ δ' • lieBasis N δ' := by
        conv_lhs => rw [← (lieBasis N).sum_repr' (adSU (expSU (r • X))⁻¹ (lieBasis N δ))]
        exact Finset.sum_congr rfl fun δ' _ => by rw [inner_inv_Ead]
      have hA : atLink (a'.link z) (∑ δ', YMFlow.Lib.Taylor.Ead X r δ δ' • lieBasis N δ') =
          ∑ δ', YMFlow.Lib.Taylor.Ead X r δ δ' • atLink (a'.link z) (lieBasis N δ') := by
        funext l
        rw [Finset.sum_apply]
        simp only [atLink, Pi.smul_apply, Pi.single_apply]
        split_ifs <;> simp
      rw [hY, qD, hA, dq_sum]
      exact Finset.sum_congr rfl fun δ' _ => dq_smul _ _ _ _ _
    rw [e1, YMFlow.Lib.Taylor.inner_adSU_expand, e2]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, inner_sum, inner_smul_right, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [M, Matrix.of_apply, YMFlow.Lib.Taylor.Ead]
    ring
  have h := congrFun (congrFun (intw_of_conj X M hM) a.2.2) a'.2.2
  simp only [Matrix.mul_apply, M, Matrix.of_apply] at h
  simp only [qF_zero K X t ht]
  exact h

/-! ## Smoothness in `t` -/

/-- `(t,s) ↦ q_i(exp(sA)Ũ^{(t)})` in the chart at the flat field. -/
def qPhi (K : Construction N ε) (X : Lie N) (i : Dir) (A : Field ℤ (Lie N)) (p : ℝ × ℝ) :
    Fin N → Fin N → ℂ :=
  chartSU (K.q i) (ballLinks (K.R₀ * K.b)) 1 fun l => YMFlow.Lib.Taylor.bch N (p.2 • A l, (p.1 * YMFlow.Lib.Taylor.thB K.b l) • X)

theorem contDiffAt_qPhi (K : Construction N ε) (X : Lie N) (i : Dir) (A : Field ℤ (Lie N)) :
    ContDiffAt ℝ 4 (qPhi K X i A) 0 := by
  have h1 : ∀ p, absSU (hol (1 : Field ℤ (SU N)) p) ≤ K.δ₀ := fun p => by
    have : hol (1 : Field ℤ (SU N)) p = 1 := by simp [hol]
    rw [this, YMFlow.Lib.SUChart.absSU_one' (YMFlow.Lib.Misc.K_N_pos K)]; exact K.δ₀_pos.le
  have hB : ContDiff ℝ 4 (fun p : ℝ × ℝ => fun l : ballLinks (K.R₀ * K.b) =>
      YMFlow.Lib.Taylor.bch N (p.2 • A l, (p.1 * YMFlow.Lib.Taylor.thB K.b l) • X)) := by
    refine contDiff_pi.2 fun l => YMFlow.Lib.Taylor.contDiff_bch.comp (ContDiff.prodMk ?_ ?_)
    · exact contDiff_snd.smul contDiff_const
    · exact (contDiff_fst.mul contDiff_const).smul contDiff_const
  refine ContDiffAt.comp (0 : ℝ × ℝ) ?_ hB.contDiffAt
  have h0 : (fun l : ballLinks (K.R₀ * K.b) =>
      YMFlow.Lib.Taylor.bch N ((0 : ℝ × ℝ).2 • A l, ((0 : ℝ × ℝ).1 * YMFlow.Lib.Taylor.thB K.b l) • X)) = 0 := by
    funext l
    simp only [Prod.snd_zero, Prod.fst_zero, zero_mul, zero_smul, Pi.zero_apply]
    exact YMFlow.Lib.Taylor.bch_zero
  rw [h0]
  exact (chart_diff K 1 h1 i).of_le (WithTop.coe_le_coe.2 le_top)

theorem eventually_qPhi (K : Construction N ε) (X : Lie N) (i : Dir) (A : Field ℤ (Lie N)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), chartSU (K.q i) (ballLinks (K.R₀ * K.b)) (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X p.1)
      (p.2 • YMFlow.Lib.Misc.rT _ A) = qPhi K X i A p := by
  have hl : ∀ l : ballLinks (K.R₀ * K.b), ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      expSU (YMFlow.Lib.Taylor.bch N (p.2 • A l, (p.1 * YMFlow.Lib.Taylor.thB K.b l) • X)) = expSU (p.2 • A l) * expSU ((p.1 * YMFlow.Lib.Taylor.thB K.b l) • X) := by
    intro l
    have hc : Continuous fun p : ℝ × ℝ => ((p.2 • A l, (p.1 * YMFlow.Lib.Taylor.thB K.b l) • X) : Lie N × Lie N) := by
      fun_prop
    have ht := hc.tendsto (0, 0)
    simp only [zero_mul, zero_smul] at ht
    exact ht.eventually YMFlow.Lib.Taylor.eventually_bch
  filter_upwards [Filter.eventually_all.2 hl] with p hp
  have : K.q i (expMul (extendZero (ballLinks (K.R₀ * K.b)) (p.2 • YMFlow.Lib.Misc.rT _ A)) (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X p.1)) =
      K.q i (expMul (extendZero (ballLinks (K.R₀ * K.b))
        (fun l => YMFlow.Lib.Taylor.bch N (p.2 • A l, (p.1 * YMFlow.Lib.Taylor.thB K.b l) • X))) 1) := by
    refine K.q_local i _ _ fun l hl => ?_
    have hl' : l ∈ ballLinks (K.R₀ * K.b) := (YMFlow.Lib.Misc.mem_ball_iff l i _).1 hl
    simp only [expMul, extendZero, dif_pos hl', Pi.smul_apply, YMFlow.Lib.Misc.rT, YMFlow.Lib.Taylor.linF_CovOps, Pi.one_apply, mul_one]
    exact (hp ⟨l, hl'⟩).symm
  unfold qPhi chartSU
  rw [this]

/-- For small `t` the derivative `dqM` at `Ũ^{(t)}` is a partial derivative of `qPhi`. -/
theorem eventually_dqM (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1) (i : Dir)
    (A : Field ℤ (Lie N)) : ∀ᶠ t in 𝓝 (0 : ℝ), dq K (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t) i A =
      skewL N (ofCL N (fderiv ℝ (qPhi K X i A) (t, 0) (0, 1))) := by
  have hd : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), DifferentiableAt ℝ (qPhi K X i A) p :=
    ((contDiffAt_qPhi K X i A).eventually (by decide)).mono fun p hp => hp.differentiableAt (by norm_num)
  have hd' : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ (qPhi K X i A) (t, 0) :=
    (Continuous.prodMk_left (0 : ℝ)).tendsto' 0 (0, 0) rfl |>.eventually hd
  filter_upwards [eventually_good K hI X hX, hd', (eventually_qPhi K X i A).curry_nhds] with t ht h1 h2
  have hq : K.q i (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t) = 1 := by
    have h := ht.2 0 i
    have e1 : translate (coarseZ K.b 0) (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t) = YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t := by
      have h0 : coarseZ K.b 0 = 0 := by funext k; simp [coarseZ]
      funext l; simp [translate, h0]
    rw [e1] at h
    rw [h, magField]
    simp [YMFlow.Lib.SUChart.expSU_zero']
  unfold dq dqM
  rw [hq]
  have e1 : ((1 : SU N) : Mat N) = 1 := rfl
  rw [e1, star_one, Matrix.mul_one]
  congr 2
  have hD : DifferentiableAt ℝ (chartSU (K.q i) (ballLinks (K.R₀ * K.b)) (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t)) 0 :=
    (chart_diff K _ (fun p => (ht.1 p).le) i).differentiableAt (by simp)
  have hl : HasDerivAt (fun s : ℝ => s • YMFlow.Lib.Misc.rT (ballLinks (K.R₀ * K.b)) A) (YMFlow.Lib.Misc.rT _ A) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (YMFlow.Lib.Misc.rT (ballLinks (K.R₀ * K.b)) A)
  have hD' : HasFDerivAt (chartSU (K.q i) (ballLinks (K.R₀ * K.b)) (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t))
      (fderiv ℝ (chartSU (K.q i) (ballLinks (K.R₀ * K.b)) (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t)) 0)
      ((0 : ℝ) • YMFlow.Lib.Misc.rT (ballLinks (K.R₀ * K.b)) A) := by
    rw [zero_smul]; exact hD.hasFDerivAt
  have d1 := hD'.comp_hasDerivAt (0 : ℝ) hl
  have hp : HasDerivAt (fun s : ℝ => ((t, s) : ℝ × ℝ)) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ))
  have d2 := h1.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hp
  exact (d1.congr_of_eventuallyEq (h2.mono fun s hs => hs.symm)).unique d2

theorem qD_TD (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1) (i : Dir)
    (A : Field ℤ (Lie N)) (V : Lie N) :
    ∃ d, YMFlow.Lib.Taylor.TD (fun t => inner ℝ V (dq K (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB K.b) X t) i A)) d := by
  have hF : ContDiffAt ℝ 2 (fun t : ℝ => fderiv ℝ (qPhi K X i A) (t, 0)) 0 := by
    have h1 : ContDiffAt ℝ 2 (fderiv ℝ (qPhi K X i A)) ((0 : ℝ), (0 : ℝ)) :=
      (contDiffAt_qPhi K X i A).fderiv_right (by norm_num)
    exact ContDiffAt.comp (0 : ℝ) h1 (contDiff_id.prodMk contDiff_const).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun t : ℝ =>
      innerSL ℝ V (skewL N (ofCL N (fderiv ℝ (qPhi K X i A) (t, 0) (0, 1))))) 0 :=
    (innerSL ℝ V).contDiff.contDiffAt.comp (0 : ℝ) ((skewL N).contDiff.contDiffAt.comp (0 : ℝ)
      ((ofCL N).contDiff.contDiffAt.comp (0 : ℝ) (hF.clm_apply contDiffAt_const)))
  obtain ⟨d, hd⟩ := TD_of_contDiffAt h2
  refine ⟨d, hd.congr ?_⟩
  filter_upwards [eventually_dqM K hI X hX i A] with t ht
  rw [ht]; rfl

/-! ## Finite range -/

theorem qD_range (K : Construction N ε) (X : Lie N) (t : ℝ) (i : Dir) (z : Pt ℤ) (a' : CellIdx K.b N) (Y : Lie N)
    (hz : K.R₀ * K.b + K.b < pdist z 0) : qD K X t i (a'.link z) Y = 0 := by
  have hb := YMFlow.Lib.Misc.K_b_pos K
  have hne : a'.link z ∉ ballLinks (K.R₀ * K.b) := by
    intro h
    have h1 := (YMFlow.Lib.Misc.mem_ball_iff (a'.link z) i _).2 h
    have h2 := pdist_link_ge K.b hb z ((fun _ => ⟨0, hb⟩, a'.2) : CellIdx K.b N) a'
    have h3 : (CellIdx.link 0 ((fun _ => ⟨0, hb⟩, a'.2) : CellIdx K.b N)).1 = 0 := by
      funext k; simp [CellIdx.link]
    rw [h3, YMFlow.Lib.LatticeSym.pdist_comm' 0] at h2
    have h4 : pdist z 0 ≤ pdist (a'.link z).1 0 + K.b := by exact_mod_cast h2
    simp only [ldist] at h1
    omega
  rw [qD, dq_local K _ i _ 0 fun l hl => ?_, dq_zero]
  have : l ≠ a'.link z := fun h => hne (h ▸ hl)
  simp [atLink, Pi.single_eq_of_ne this]

/-- **`Q'` is covariant.** -/
theorem qPrime_cov (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1) :
    (qPrime K X).IsCovariantWith (M2.adCell X 1) (M2.adCell X K.b)
      (fun z => YMFlow.Lib.Taylor.rexp (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) (M2.adCell X 1) (fun n => qPrime K X n 0 z)) := by
  have hg := eventually_good K hI X hX
  refine YMFlow.Lib.Taylor.isCovariantWith_mag X (YMFlow.Lib.Taylor.fib_cell 1) (qF K X) _ (fun n y y' i j => rfl)
    (hg.mono fun t ht y z => by rw [qF_mag K X t ht]; rfl) (fun z i j => ?_)
    (hg.mono fun t ht z => qF_intw K X t ht z)
    (YMFlow.Lib.Taylor.decay_of_range _ (K.R₀ * K.b + K.b) fun z n i j hz => ?_)
  · obtain ⟨d, hd⟩ := qD_TD K hI X hX i.2.1 (atLink (j.link z) (lieBasis N j.2.2)) (lieBasis N i.2.2)
    exact ⟨d, hd.congr (hg.mono fun t ht => (qF_zero K X t ht z i j).symm)⟩
  · have h0 : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 0] fun t => qF K X t 0 z i j :=
      hg.mono fun t ht => by
        show (0 : ℝ) = qF K X t 0 z i j
        rw [qF_zero K X t ht, qD_range K X t _ z j _ hz, inner_zero_right]
    have := ((YMFlow.Lib.Taylor.TD.const (0 : ℝ)).congr h0).taylor n
    rw [show qPrime K X n 0 z i j = taylorCoeff n (fun t => qF K X t 0 z i j) from rfl, this]
    fin_cases n <;> rfl

theorem isCov_qPrime (K : Construction N ε) (hI : M2.Image.Stmt N ε K) (X : Lie N) (hX : ‖X‖ = 1) :
    M2.IsCov (M2.adCell X 1) (M2.adCell X K.b) (qPrime K X) := ⟨_, qPrime_cov K hI X hX⟩

end YMFlow.Lib.SUChart
end
end
