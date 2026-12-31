module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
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
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc01
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc14
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.SUChart.SUChart09
public import YMFlow.Lib.Taylor.Taylor04
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor15
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor18
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor24
public import YMFlow.Lib.Taylor.Taylor26
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Torus.Torus12
public import YMFlow.Defs.Lattice
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Paper.Defs.AppB

/-!
# YMFlow.Lib.SUChart.PJ1

Shared by several M1/M2 lemmas, moved unchanged except for the namespace, `private` and the names of
library lemmas, from:
- `YMFlow.M2.Proofs.CovOps.Grad`: 
- `YMFlow.M2.Proofs.CovOps.HessG`: `expMul_gaugeAct`, `hterm_gauge`, `link_shift_iff`, `hterm_translate`, `actionHess_translate`, `actionHess_gauge`, `summable_hterm`, `actionHess_sum_left`, `actionHess_symm`, `actionHess_sum_right`, `actionHess_basis_left`, `actionHess_basis_right`, …
- `YMFlow.M2.Proofs.CovOps.HessC`: `HF`, `mul_blkC_apply`, `inner_inv_Ead`, `div_link0`, `div_linkz`, `link_add'`, `HF_mag`, `intw_of_conj`, `HB`, `HF_conj`, `HF_intw`, `pdist_link_ge`, …
- `YMFlow.M2.Proofs.CovOps.HessK`: `Ktilde_eq`, `Kcoarse_eq`, `isCov_Ktilde`, `isCov_Kcoarse`, `tKernelOf_adj`, `Ktilde_adj`
- `YMFlow.M2.Proofs.CovOps.LinField`: 
- `YMFlow.M2.Proofs.CovOps.QLog`: `norm_logTerm_le`, `norm_logSeries_sub`, `hasFDerivAt_logSeries`, `hasDerivAt_logSU`, `skewL_conj`, `exists_small`, `cuB`, `hol_linF`, `abs_cuB_le`, `exists_small_hol`, `eventually_hol_small`
- `YMFlow.M2.Proofs.CovOps.QDer`: `ofL`, `ofCL`, `ofCL_apply`, `dqM`, `dq`, `chart_eq`, `chart_diff`, `hasDerivAt_q`, `hasDerivAt_dq`, `dq_add`, `dq_smul`, `dq_zero`, …
-/

@[expose] public section

section

noncomputable section

open Filter Topology

namespace YMFlow.Lib.SUChart

open YMFlow

variable {N : ℕ}

/-! ## Finite range gives decay -/

/-! ## Block matrices on cells -/

/-! ## The entries of the gradient -/

/-! ## Indices -/

/-! ## Covariance -/

end YMFlow.Lib.SUChart
end
end

section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.Lib.SUChart

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## Gauge transformations (copied) -/

theorem expMul_gaugeAct (g : Gauge ℤ N) (A : Field ℤ (Lie N)) (U : Field ℤ (SU N)) :
    expMul A (gaugeAct g U) = gaugeAct g (expMul (fun l => adSU (g l.1)⁻¹ (A l)) U) := by
  funext l
  simp only [expMul, gaugeAct, expSU_adSU]
  group

/-! ## The terms -/

theorem hterm_gauge (W : LocalTerms N c Cj) (g : Gauge ℤ N) (U : Field ℤ (SU N)) (e e' : Link ℤ)
    (X' Y' : Lie N) (q : Pt ℤ × Finset (Link ℤ)) :
    YMFlow.Lib.Taylor.hterm_CovOps W (gaugeAct g U) e e' X' Y' q = YMFlow.Lib.Taylor.hterm_CovOps W U e e' (adSU (g e.1)⁻¹ X') (adSU (g e'.1)⁻¹ Y') q := by
  have hfun : (fun τ : Fin 2 → ℝ => W.a q.2 (translate q.1 (expMul ((0 : Field ℤ (Lie N)) +
      ∑ i, τ i • atLink (![e, e'] i) (![X', Y'] i)) (gaugeAct g U)))) =
      fun τ => W.a q.2 (translate q.1 (expMul ((0 : Field ℤ (Lie N)) +
        ∑ i, τ i • atLink (![e, e'] i) (![adSU (g e.1)⁻¹ X', adSU (g e'.1)⁻¹ Y'] i)) U)) := by
    funext τ
    rw [expMul_gaugeAct, YMFlow.Lib.Misc.translate_gaugeAct, W.gauge]
    congr 3
    funext l
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.zero_apply, zero_add, Pi.smul_apply, atLink, Pi.single_apply, adSU_add, adSU_smul]
    split_ifs with h1 h2 h2 <;> subst_vars <;> simp [adSU_zero]
  unfold YMFlow.Lib.Taylor.hterm_CovOps dirDeriv
  simp only
  rw [hfun]

theorem link_shift_iff (l f : Link ℤ) (p u : Pt ℤ) :
    ((l.1 + (p + u), l.2) : Link ℤ) = (f.1 + u, f.2) ↔ ((l.1 + p, l.2) : Link ℤ) = f := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    refine Prod.ext ?_ h2
    simp only
    rw [← add_assoc] at h1
    exact add_right_cancel h1
  · intro h
    subst h
    simp only [Prod.mk.injEq, and_true]
    rw [add_assoc]

theorem hterm_translate (W : LocalTerms N c Cj) (u : Pt ℤ) (U : Field ℤ (SU N)) (e e' : Link ℤ)
    (X' Y' : Lie N) (q : Pt ℤ × Finset (Link ℤ)) :
    YMFlow.Lib.Taylor.hterm_CovOps W (translate u U) e e' X' Y' q =
      YMFlow.Lib.Taylor.hterm_CovOps W U (e.1 + u, e.2) (e'.1 + u, e'.2) X' Y' (q.1 + u, q.2) := by
  have hfun : (fun τ : Fin 2 → ℝ => W.a q.2 (translate q.1 (expMul ((0 : Field ℤ (Lie N)) +
      ∑ i, τ i • atLink (![e, e'] i) (![X', Y'] i)) (translate u U)))) =
      fun τ => W.a q.2 (translate (q.1 + u) (expMul ((0 : Field ℤ (Lie N)) +
        ∑ i, τ i • atLink (![(e.1 + u, e.2), (e'.1 + u, e'.2)] i) (![X', Y'] i)) U)) := by
    funext τ
    congr 1
    funext l
    simp only [translate, expMul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply, atLink, Pi.single_apply, link_shift_iff]
    rw [add_assoc]
  unfold YMFlow.Lib.Taylor.hterm_CovOps dirDeriv
  simp only
  rw [hfun]

/-! ## The sums -/

theorem actionHess_translate (W : LocalTerms N c Cj) (u : Pt ℤ) (U : Field ℤ (SU N)) (e e' : Link ℤ)
    (X' Y' : Lie N) :
    actionHess W (translate u U) e e' X' Y' = actionHess W U (e.1 + u, e.2) (e'.1 + u, e'.2) X' Y' := by
  rw [YMFlow.Lib.Taylor.actionHess_eq, YMFlow.Lib.Taylor.actionHess_eq]
  simp_rw [hterm_translate]
  exact Equiv.tsum_eq (Equiv.prodCongr (Equiv.addRight u) (Equiv.refl _))
    (fun q => YMFlow.Lib.Taylor.hterm_CovOps W U (e.1 + u, e.2) (e'.1 + u, e'.2) X' Y' q)

theorem actionHess_gauge (W : LocalTerms N c Cj) (g : Gauge ℤ N) (U : Field ℤ (SU N)) (e e' : Link ℤ)
    (X' Y' : Lie N) :
    actionHess W (gaugeAct g U) e e' X' Y' =
      actionHess W U e e' (adSU (g e.1)⁻¹ X') (adSU (g e'.1)⁻¹ Y') := by
  rw [YMFlow.Lib.Taylor.actionHess_eq, YMFlow.Lib.Taylor.actionHess_eq]
  simp_rw [hterm_gauge]

theorem summable_hterm (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (X' Y' : Lie N) :
    Summable fun q => YMFlow.Lib.Taylor.hterm_CovOps W U e e' X' Y' q := by
  refine ((YMFlow.Lib.Taylor.wt_sum W e e').1.mul_right (‖X'‖ * ‖Y'‖)).of_norm_bounded fun q => ?_
  rw [Real.norm_eq_abs]
  by_cases h : ((e.1 - q.1, e.2) : Link ℤ) ∈ q.2 ∧ ((e'.1 - q.1, e'.2) : Link ℤ) ∈ q.2
  · refine (YMFlow.Lib.Taylor.abs_hterm_le W U e e' X' Y' q).trans ?_
    unfold YMFlow.Lib.Taylor.wt
    rw [if_pos h]
    have h1 := YMFlow.Lib.OneStep.cNorm_toReal_mono W q.2 (show 2 ≤ 4 by norm_num)
    have hd : (0 : ℝ) ≤ dOrigin q.2 := Nat.cast_nonneg _
    have h2 : 1 ≤ (1 + (dOrigin q.2 : ℝ)) ^ 4 := one_le_pow₀ (by linarith)
    have hN := ENNReal.toReal_nonneg (a := cNorm (W.a q.2) q.2 4)
    have hXY : 0 ≤ ‖X'‖ * ‖Y'‖ := by positivity
    refine mul_le_mul_of_nonneg_right ?_ hXY
    exact h1.trans (le_mul_of_one_le_left hN h2)
  · rw [YMFlow.Lib.Taylor.hterm_zero W U e e' X' Y' q (by tauto), abs_zero]
    exact mul_nonneg (YMFlow.Lib.Taylor.wt_nonneg W e e' q) (by positivity)

theorem actionHess_sum_left (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (Y' : Lie N)
    {κ : Type} (s : Finset κ) (a : κ → ℝ) (X : κ → Lie N) :
    actionHess W U e e' (∑ k ∈ s, a k • X k) Y' = ∑ k ∈ s, a k * actionHess W U e e' (X k) Y' := by
  rw [YMFlow.Lib.Taylor.actionHess_eq]
  simp_rw [YMFlow.Lib.Taylor.hterm_sum_left]
  rw [Summable.tsum_finsetSum (fun k _ => (summable_hterm W U e e' (X k) Y').mul_left (a k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tsum_mul_left]
  rfl

theorem actionHess_symm (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (X' Y' : Lie N) :
    actionHess W U e e' X' Y' = actionHess W U e' e Y' X' := by
  rw [YMFlow.Lib.Taylor.actionHess_eq, YMFlow.Lib.Taylor.actionHess_eq]
  simp_rw [YMFlow.Lib.Taylor.hterm_symm W U e e' X' Y']

theorem actionHess_sum_right (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (X' : Lie N)
    {κ : Type} (s : Finset κ) (a : κ → ℝ) (Y : κ → Lie N) :
    actionHess W U e e' X' (∑ k ∈ s, a k • Y k) = ∑ k ∈ s, a k * actionHess W U e e' X' (Y k) := by
  rw [actionHess_symm, actionHess_sum_left]
  exact Finset.sum_congr rfl fun k _ => by rw [actionHess_symm]

/-- Expansion of the first vector in the basis. -/
theorem actionHess_basis_left (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (V Y' : Lie N) :
    actionHess W U e e' V Y' =
      ∑ γ, inner ℝ (lieBasis N γ) V * actionHess W U e e' (lieBasis N γ) Y' := by
  conv_lhs => rw [← (lieBasis N).sum_repr' V]
  rw [actionHess_sum_left]

theorem actionHess_basis_right (W : LocalTerms N c Cj) (U : Field ℤ (SU N)) (e e' : Link ℤ) (X' V : Lie N) :
    actionHess W U e e' X' V =
      ∑ γ, inner ℝ (lieBasis N γ) V * actionHess W U e e' X' (lieBasis N γ) := by
  conv_lhs => rw [← (lieBasis N).sum_repr' V]
  rw [actionHess_sum_right]

/-! ## Constant gauge transformations of `exp(tθX)` -/

theorem gaugeAct_const_linF (θ : Link ℤ → ℝ) (X : Lie N) (t r : ℝ) :
    gaugeAct (fun _ => expSU (r • X)) (YMFlow.Lib.Taylor.linF_CovOps θ X t) = YMFlow.Lib.Taylor.linF_CovOps θ X t := by
  funext l
  simp only [gaugeAct, YMFlow.Lib.Taylor.linF_CovOps]
  rw [(expSU_commute X r (t * θ l)).eq, mul_assoc, mul_inv_cancel, mul_one]

theorem actionHess_const (W : LocalTerms N c Cj) (θ : Link ℤ → ℝ) (X : Lie N) (t r : ℝ) (e e' : Link ℤ)
    (X' Y' : Lie N) :
    actionHess W (YMFlow.Lib.Taylor.linF_CovOps θ X t) e e' X' Y' =
      actionHess W (YMFlow.Lib.Taylor.linF_CovOps θ X t) e e' (adSU (expSU (r • X))⁻¹ X') (adSU (expSU (r • X))⁻¹ Y') := by
  conv_lhs => rw [← gaugeAct_const_linF θ X t r]
  rw [actionHess_gauge]

end YMFlow.Lib.SUChart
end
end

section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.Lib.SUChart

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- The blocks of the Hessian at `exp(tθX)`. -/
def HF (W : LocalTerms N c Cj) (b : ℕ) (θ : Link ℤ → ℝ) (X : Lie N) (t : ℝ) (y y' : Pt ℤ) :
    Matrix (CellIdx b N) (CellIdx b N) ℝ :=
  fun a a' => actionHess W (YMFlow.Lib.Taylor.linF_CovOps θ X t) (a.link y) (a'.link y') (lieBasis N a.2.2) (lieBasis N a'.2.2)

theorem mul_blkC_apply {κ : Type} (b : ℕ) (E : LieEnd N) (M : Matrix κ (CellIdx b N) ℝ)
    (i : κ) (a : CellIdx b N) : (M * YMFlow.Lib.Taylor.blkC b E) i a = ∑ l, M i (a.1, a.2.1, l) * E l a.2.2 := by
  rw [Matrix.mul_apply, ← YMFlow.Lib.Taylor.fib_sum (YMFlow.Lib.Taylor.fib_cell b) a (fun l => M i (a.1, a.2.1, l) * E l a.2.2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [YMFlow.Lib.Taylor.blkC]
  by_cases h : (k.1, k.2.1) = (a.1, a.2.1)
  · rw [if_pos h, if_pos h.symm]
    simp only [Prod.mk.injEq] at h
    rw [show k = (a.1, a.2.1, k.2.2) from Prod.ext h.1 (Prod.ext h.2 rfl)]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

theorem inner_inv_Ead (X : Lie N) (s : ℝ) (α γ : LieIdx N) :
    inner ℝ (lieBasis N γ) (adSU (expSU (s • X))⁻¹ (lieBasis N α)) = YMFlow.Lib.Taylor.Ead X s α γ := by
  rw [expSU_inv]
  show YMFlow.Lib.Taylor.Ead X (-s) γ α = _
  rw [← YMFlow.Lib.Taylor.Ead_transpose]
  rfl

theorem div_link0 (b : ℕ) (a : CellIdx b N) : (a.link 0).1 1 / (b : ℤ) = 0 := by
  obtain ⟨h1, h2⟩ := YMFlow.Lib.Taylor.coord_lt b (a.1 1)
  simp only [CellIdx.link, Pi.zero_apply, mul_zero, zero_add]
  exact Int.ediv_eq_zero_of_lt h1 h2

theorem div_linkz (b : ℕ) (hb : 0 < b) (z : Pt ℤ) (a : CellIdx b N) : (a.link z).1 1 / (b : ℤ) = z 1 := by
  obtain ⟨h1, h2⟩ := YMFlow.Lib.Taylor.coord_lt b (a.1 1)
  have hbz : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [CellIdx.link]
  rw [show (b : ℤ) * z 1 + (a.1 1 : ℤ) = (a.1 1 : ℤ) + z 1 * b by ring, Int.add_mul_ediv_right _ _ hbz,
    Int.ediv_eq_zero_of_lt h1 h2, zero_add]

theorem link_add' (b : ℕ) (y z : Pt ℤ) (a : CellIdx b N) :
    a.link (y + z) = ((a.link z).1 + coarseZ b y, (a.link z).2) := by
  refine Prod.ext ?_ rfl
  funext α
  simp only [CellIdx.link, coarseZ, Pi.add_apply]
  ring

/-- **The magnetic translation of the blocks.** -/
theorem HF_mag (W : LocalTerms N c Cj) (b : ℕ) (hb : 0 < b) (X : Lie N) (t : ℝ) (y z : Pt ℤ) :
    HF W b (YMFlow.Lib.Taylor.thB b) X t y (y + z) =
      YMFlow.Lib.Taylor.blkC b (YMFlow.Lib.Taylor.Ead X (t * ((y 0 : ℝ) * (z 1 : ℝ)))) * HF W b (YMFlow.Lib.Taylor.thB b) X t 0 z := by
  ext a a'
  rw [YMFlow.Lib.Taylor.blkC_mul_apply]
  set s := t * ((y 0 : ℝ) * (z 1 : ℝ)) with hs
  have hl : ∀ l, CellIdx.link 0 ((a.1, a.2.1, l) : CellIdx b N) = a.link 0 := fun l => rfl
  simp only [HF, hl]
  have e1 : a.link y = ((a.link 0).1 + coarseZ b y, (a.link 0).2) := YMFlow.Lib.Taylor.link_add b y a
  have e2 := link_add' b y z a'
  have htr := actionHess_translate W (coarseZ b y) (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X t) (a.link 0) (a'.link z)
    (lieBasis N a.2.2) (lieBasis N a'.2.2)
  rw [e1, e2, ← htr, YMFlow.Lib.Taylor.translate_linF b hb, actionHess_gauge]
  have g1 : magGammaGauge b X t y (a.link 0).1 = 1 := by
    simp only [magGammaGauge, div_link0 b a, Int.cast_zero, mul_zero, neg_zero, zero_smul, YMFlow.Lib.SUChart.expSU_zero']
  have g2 : magGammaGauge b X t y (a'.link z).1 = expSU ((-s) • X) := by
    simp only [magGammaGauge, div_linkz b hb z a']
    congr 2
    rw [hs]; ring
  rw [g1, g2, _root_.inv_one, adSU_one, expSU_inv, neg_neg, actionHess_const W (YMFlow.Lib.Taylor.thB b) X t s, YMFlow.Lib.SUChart.adSU_inv_adSU,
    actionHess_basis_left]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [inner_inv_Ead]

/-- A matrix invariant under the conjugation by all `E(r)` commutes with `ad_X`. -/
theorem intw_of_conj (X : Lie N) (M : LieEnd N) (h : ∀ r, M = YMFlow.Lib.Taylor.Ead X r * M * (YMFlow.Lib.Taylor.Ead X r).transpose) :
    adMat X * M = M * adMat X := by
  have hc : ∀ r, M * YMFlow.Lib.Taylor.Ead X r = YMFlow.Lib.Taylor.Ead X r * M := by
    intro r
    conv_lhs => rw [h r]
    rw [YMFlow.Lib.Taylor.Ead_transpose, Matrix.mul_assoc, Matrix.mul_assoc, ← YMFlow.Lib.Taylor.Ead_add, neg_add_cancel, YMFlow.Lib.Taylor.Ead_zero,
      Matrix.mul_one]
  ext α β
  have d1 : HasDerivAt (fun r => (YMFlow.Lib.Taylor.Ead X r * M) α β) ((adMat X * M) α β) 0 := by
    simp only [Matrix.mul_apply]
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun γ _ => (YMFlow.Lib.Taylor.hasDerivAt_Ead X 0 α γ).mul_const (M γ β))
    simpa [YMFlow.Lib.Taylor.Ead_zero] using this
  have d2 : HasDerivAt (fun r => (M * YMFlow.Lib.Taylor.Ead X r) α β) ((M * adMat X) α β) 0 := by
    simp only [Matrix.mul_apply]
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun γ _ => (YMFlow.Lib.Taylor.hasDerivAt_Ead X 0 γ β).const_mul (M α γ))
    simpa [YMFlow.Lib.Taylor.Ead_zero] using this
  have e : (fun r => (M * YMFlow.Lib.Taylor.Ead X r) α β) = fun r => (YMFlow.Lib.Taylor.Ead X r * M) α β := funext fun r => by rw [hc r]
  rw [e] at d2
  exact d1.unique d2

/-- The block of `HF` between the cells of `a` and `a'`, on the Lie indices. -/
def HB (W : LocalTerms N c Cj) (b : ℕ) (θ : Link ℤ → ℝ) (X : Lie N) (t : ℝ) (y y' : Pt ℤ)
    (a a' : CellIdx b N) : LieEnd N :=
  Matrix.of fun γ δ => HF W b θ X t y y' (a.1, a.2.1, γ) (a'.1, a'.2.1, δ)

theorem HF_conj (W : LocalTerms N c Cj) (b : ℕ) (θ : Link ℤ → ℝ) (X : Lie N) (t : ℝ) (y y' : Pt ℤ)
    (a : CellIdx b N) (a' : CellIdx b N) (r : ℝ) :
    HB W b θ X t y y' a a' = YMFlow.Lib.Taylor.Ead X r * HB W b θ X t y y' a a' * (YMFlow.Lib.Taylor.Ead X r).transpose := by
  ext γ δ
  have hl : ∀ l, CellIdx.link y ((a.1, a.2.1, l) : CellIdx b N) = a.link y := fun l => rfl
  have hl' : ∀ l, CellIdx.link y' ((a'.1, a'.2.1, l) : CellIdx b N) = a'.link y' := fun l => rfl
  simp only [HB, HF, Matrix.of_apply, hl, hl', Matrix.mul_apply, Matrix.transpose_apply]
  rw [actionHess_const W θ X t r, actionHess_basis_left]
  simp only [inner_inv_Ead]
  simp_rw [actionHess_basis_right W _ _ _ _ (adSU (expSU (r • X))⁻¹ (lieBasis N δ)), inner_inv_Ead,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ' _ => Finset.sum_congr rfl fun γ' _ => ?_
  ring

theorem HF_intw (W : LocalTerms N c Cj) (b : ℕ) (θ : Link ℤ → ℝ) (X : Lie N) (t : ℝ) (y y' : Pt ℤ) :
    YMFlow.Lib.Taylor.blkC b (adMat X) * HF W b θ X t y y' = HF W b θ X t y y' * YMFlow.Lib.Taylor.blkC b (adMat X) := by
  ext a a'
  rw [YMFlow.Lib.Taylor.blkC_mul_apply, mul_blkC_apply]
  have := intw_of_conj X _ (HF_conj W b θ X t y y' a a')
  have h := congrFun (congrFun this a.2.2) a'.2.2
  simp only [Matrix.mul_apply, HB, Matrix.of_apply] at h
  exact h

/-! ## Decay -/

theorem pdist_link_ge (b : ℕ) (hb : 0 < b) (z : Pt ℤ) (a a' : CellIdx b N) :
    (pdist z 0 : ℝ) ≤ pdist (a.link 0).1 (a'.link z).1 + b := by
  have h : pdist z 0 ≤ pdist (a.link 0).1 (a'.link z).1 + b := by
    rw [YMFlow.Lib.LatticeSym.pdist_le_iff]
    intro k
    have h1 := YMFlow.Lib.LatticeSym.natAbs_le_pdist (a.link 0).1 (a'.link z).1 k
    obtain ⟨c1, c2⟩ := YMFlow.Lib.Taylor.coord_lt b (a.1 k)
    obtain ⟨c3, c4⟩ := YMFlow.Lib.Taylor.coord_lt b (a'.1 k)
    simp only [CellIdx.link, Pi.zero_apply, mul_zero, zero_add, sub_zero] at h1 ⊢
    have hm : (z k).natAbs ≤ ((b : ℤ) * z k).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (by simpa using hb)
    omega
  exact_mod_cast h

/-- **The Hessian kernel at `exp(t thB_b X)` is covariant.** -/
theorem hessKernel_cov (W : LocalTerms N c Cj) (b : ℕ) (hb : 0 < b) (X : Lie N) :
    (tKernelOf b fun t => actionHess W (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X t)).IsCovariantWith (M2.adCell X b) (M2.adCell X b)
      (fun z => YMFlow.Lib.Taylor.rexp (-((z 0 : ℝ) * (z 1 : ℝ) / 2)) (M2.adCell X b)
        (fun n => (tKernelOf b fun t => actionHess W (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X t)) n 0 z)) := by
  have hA : (0 : ℝ) ≤ 3 := by norm_num
  have hθ := YMFlow.Lib.Taylor.abs_thB_le b hb
  refine YMFlow.Lib.Taylor.isCovariantWith_mag X (YMFlow.Lib.Taylor.fib_cell b) (HF W b (YMFlow.Lib.Taylor.thB b) X) _ (fun n y y' i j => rfl)
    (Eventually.of_forall fun t y z => by rw [HF_mag W b hb]; rfl)
    (fun z i j => ⟨_, YMFlow.Lib.Taylor.hess_TD W (YMFlow.Lib.Taylor.thB b) hA zero_le_one hθ X _ _ _ _⟩)
    (Eventually.of_forall fun t z => HF_intw W b (YMFlow.Lib.Taylor.thB b) X t 0 z) ?_
  -- decay
  have hc := W.c_pos
  set K0 : ℝ := 2 + ‖X‖ * (3 + 3 * b + 1)
  refine ⟨c / 2, 24 * (1 + YMFlow.Lib.Taylor.Cb N * K0) ^ 4 * YMFlow.Lib.Taylor.MW W * Real.exp (c / 2 * b), by positivity,
    fun z n i j => ?_⟩
  have hO : (tKernelOf b fun t => actionHess W (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X t)) n 0 z i j =
      YMFlow.Lib.Taylor.hessC W (YMFlow.Lib.Taylor.thB b) X (i.link 0) (j.link z) (lieBasis N i.2.2) (lieBasis N j.2.2) n :=
    (YMFlow.Lib.Taylor.hess_TD W (YMFlow.Lib.Taylor.thB b) hA zero_le_one hθ X _ _ _ _).taylor n
  rw [hO]
  refine (YMFlow.Lib.Taylor.abs_hessC_le W (YMFlow.Lib.Taylor.thB b) hA zero_le_one hθ X _ _ _ _ n).trans ?_
  have hk : YMFlow.Lib.Taylor.kap X (lieBasis N i.2.2) (lieBasis N j.2.2) 3 1 (i.link 0) ≤ K0 := by
    unfold YMFlow.Lib.Taylor.kap
    rw [norm_lieBasis, norm_lieBasis]
    have h0 : |((i.link 0).1 0 : ℝ)| ≤ b := by
      obtain ⟨c1, c2⟩ := YMFlow.Lib.Taylor.coord_lt b (i.1 0)
      simp only [CellIdx.link, Pi.zero_apply, mul_zero, zero_add]
      rw [abs_of_nonneg (by exact_mod_cast c1)]
      exact_mod_cast c2.le
    have := mul_le_mul_of_nonneg_left (show 3 + 3 * |((i.link 0).1 0 : ℝ)| + 1 ≤ 3 + 3 * b + 1 by linarith)
      (norm_nonneg X)
    linarith
  have hCb : (0 : ℝ) ≤ YMFlow.Lib.Taylor.Cb N := le_trans zero_le_one (YMFlow.Lib.Taylor.one_le_Cb (N := N))
  have hk0 : 0 ≤ YMFlow.Lib.Taylor.kap X (lieBasis N i.2.2) (lieBasis N j.2.2) 3 1 (i.link 0) := by
    unfold YMFlow.Lib.Taylor.kap; positivity
  have h1 : (1 + YMFlow.Lib.Taylor.Cb N * YMFlow.Lib.Taylor.kap X (lieBasis N i.2.2) (lieBasis N j.2.2) 3 1 (i.link 0)) ^ 4 ≤
      (1 + YMFlow.Lib.Taylor.Cb N * K0) ^ 4 := by
    gcongr
  have hd := pdist_link_ge b hb z i j
  have h2 : Real.exp (-(c / 2 * pdist (i.link 0).1 (j.link z).1)) ≤
      Real.exp (c / 2 * b) * Real.exp (-(c / 2 * pdist z 0)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hM := YMFlow.Lib.Taylor.MW_nonneg W
  calc 24 * (1 + YMFlow.Lib.Taylor.Cb N * YMFlow.Lib.Taylor.kap X (lieBasis N i.2.2) (lieBasis N j.2.2) 3 1 (i.link 0)) ^ 4 * YMFlow.Lib.Taylor.MW W *
        Real.exp (-(c / 2 * pdist (i.link 0).1 (j.link z).1))
      ≤ 24 * (1 + YMFlow.Lib.Taylor.Cb N * K0) ^ 4 * YMFlow.Lib.Taylor.MW W * (Real.exp (c / 2 * b) * Real.exp (-(c / 2 * pdist z 0))) := by
        gcongr
    _ = _ := by ring

end YMFlow.Lib.SUChart
end
end

section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.Lib.SUChart

open YMFlow YMFlow.LocalTerms

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem Ktilde_eq (b : ℕ) (W0 : LocalAction N c Cj) (X : Lie N) :
    Ktilde b W0 X = tKernelOf b (fun t => actionHess W0.toLocalTerms (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X t)) := by
  unfold Ktilde
  congr 1
  funext t
  rw [YMFlow.Lib.Taylor.magTilde_eq_CovOps]

theorem Kcoarse_eq (W0 : LocalAction N c Cj) (X : Lie N) :
    Kcoarse W0 X = tKernelOf 1 (fun t => actionHess W0.toLocalTerms (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB 1) X t)) := by
  unfold Kcoarse
  congr 1
  funext t
  rw [YMFlow.Lib.Taylor.magField_eq_CovOps]

theorem isCov_Ktilde (b : ℕ) (hb : 0 < b) (W0 : LocalAction N c Cj) (X : Lie N) :
    M2.IsCov (M2.adCell X b) (M2.adCell X b) (Ktilde b W0 X) := by
  rw [Ktilde_eq]
  exact ⟨_, hessKernel_cov W0.toLocalTerms b hb X⟩

theorem isCov_Kcoarse (W0 : LocalAction N c Cj) (X : Lie N) :
    M2.IsCov (M2.adCell X 1) (M2.adCell X 1) (Kcoarse W0 X) := by
  rw [Kcoarse_eq]
  exact ⟨_, hessKernel_cov W0.toLocalTerms 1 one_pos X⟩

theorem tKernelOf_adj (b : ℕ) (W : LocalTerms N c Cj) (U : ℝ → Field ℤ (SU N)) :
    (tKernelOf b fun t => actionHess W (U t)).adj = tKernelOf b fun t => actionHess W (U t) := by
  funext n y y'
  ext a a'
  simp only [TKernel.adj, Matrix.transpose_apply, tKernelOf]
  congr 1
  funext t
  rw [actionHess_symm]

theorem Ktilde_adj (b : ℕ) (W0 : LocalAction N c Cj) (X : Lie N) : (Ktilde b W0 X).adj = Ktilde b W0 X := by
  rw [Ktilde_eq]
  exact tKernelOf_adj b W0.toLocalTerms _

/-! ## `t = 0` -/

end YMFlow.Lib.SUChart
end
end

section

noncomputable section

namespace YMFlow.Lib.SUChart

open YMFlow

variable {N : ℕ}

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

/-! ## The logarithm series near `1` -/

theorem norm_logTerm_le (D : Mat N) (k : ℕ) :
    ‖((-1 : ℂ) ^ k / ((k : ℂ) + 1)) • D ^ (k + 1)‖ ≤ ‖D‖ ^ (k + 1) := by
  rw [norm_smul]
  have h1 : ‖((-1 : ℂ) ^ k / ((k : ℂ) + 1))‖ ≤ 1 := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
    have : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
      have := Complex.norm_natCast (k + 1)
      push_cast at this
      exact this
    rw [this]
    exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (by positivity)
  calc _ ≤ 1 * ‖D ^ (k + 1)‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact norm_pow_le' D (Nat.succ_pos k)

theorem norm_logSeries_sub (V : Mat N) (hV : ‖V - 1‖ ≤ 1 / 2) :
    ‖logSeries V - (V - 1)‖ ≤ 2 * ‖V - 1‖ ^ 2 := by
  set D := V - 1
  have hD := norm_nonneg D
  have hg : Summable fun k : ℕ => ‖D‖ ^ (k + 1) :=
    (summable_geometric_of_lt_one hD (by linarith)).mul_left ‖D‖ |>.congr fun k => by rw [pow_succ']
  have hs : Summable fun k : ℕ => ((-1 : ℂ) ^ k / ((k : ℂ) + 1)) • D ^ (k + 1) :=
    Summable.of_norm_bounded hg (norm_logTerm_le D)
  have e : logSeries V - D = ∑' k : ℕ, ((-1 : ℂ) ^ (k + 1) / (((k + 1 : ℕ) : ℂ) + 1)) • D ^ (k + 1 + 1) := by
    have h := hs.tsum_eq_zero_add
    rw [show logSeries V = ∑' k : ℕ, ((-1 : ℂ) ^ k / ((k : ℂ) + 1)) • D ^ (k + 1) from rfl, h]
    simp
  rw [e]
  have hg2 : HasSum (fun k : ℕ => ‖D‖ ^ 2 * ‖D‖ ^ k) (‖D‖ ^ 2 * (1 - ‖D‖)⁻¹) :=
    (hasSum_geometric_of_lt_one hD (by linarith)).mul_left _
  refine (tsum_of_norm_bounded hg2 fun k => ?_).trans ?_
  · refine (norm_logTerm_le D (k + 1)).trans (le_of_eq ?_)
    ring
  · have : (1 - ‖D‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith [sq_nonneg ‖D‖]

theorem hasFDerivAt_logSeries_CovOps :
    HasFDerivAt (logSeries : Mat N → Mat N) (ContinuousLinearMap.id ℝ (Mat N)) 1 := by
  have h0 : logSeries (1 : Mat N) = 0 := by simp [logSeries]
  refine hasFDerivAt_iff_isLittleO_nhds_zero.2 ?_
  have hO : (fun h : Mat N => logSeries (1 + h) - logSeries 1 - (ContinuousLinearMap.id ℝ (Mat N)) h)
      =O[𝓝 0] fun h => ‖h‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Mat N) (show (0 : ℝ) < 1 / 2 by norm_num)] with h hh
    have hh' : ‖h‖ < 1 / 2 := by simpa using hh
    have := norm_logSeries_sub (1 + h) (by rw [add_sub_cancel_left]; exact hh'.le)
    rw [add_sub_cancel_left] at this
    rw [h0, sub_zero, ContinuousLinearMap.id_apply, Real.norm_of_nonneg (by positivity)]
    exact this
  exact hO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

/-- The derivative of `logSU` along a curve through `1`. -/
theorem hasDerivAt_logSU_CovOps {V : ℝ → SU N} {D : Mat N} (h1 : V 0 = 1)
    (hV : HasDerivAt (fun s => ((V s : SU N) : Mat N)) D 0) :
    HasDerivAt (fun s => logSU (V s)) (skewL N D) 0 := by
  have h0 : ((V 0 : SU N) : Mat N) = 1 := by rw [h1]; rfl
  have hL : HasFDerivAt (logSeries : Mat N → Mat N) (ContinuousLinearMap.id ℝ (Mat N))
      ((V 0 : SU N) : Mat N) := by rw [h0]; exact YMFlow.Lib.SUChart.hasFDerivAt_logSeries_CovOps
  have h2 : HasDerivAt (fun s => logSeries ((V s : SU N) : Mat N)) D 0 :=
    HasFDerivAt.comp_hasDerivAt (l := logSeries) (f := fun s => ((V s : SU N) : Mat N))
      (l' := ContinuousLinearMap.id ℝ (Mat N)) (0 : ℝ) hL hV
  exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (skewL N).hasFDerivAt h2

theorem skewL_conj (g : SU N) (D : Mat N) :
    skewL N ((g : Mat N) * D * star (g : Mat N)) = adSU g (skewL N D) := by
  have hu := YMFlow.Lib.SUChart.star_mul_self' g
  have hu' := YMFlow.Lib.SUChart.self_mul_star_SU g
  apply lie_ext
  rw [adSU_mat]
  simp only [YMFlow.Lib.SUChart.skewL_apply_Mixed, skewPart, Lie.mat]
  have h1 : star ((g : Mat N) * D * star (g : Mat N)) = (g : Mat N) * star D * star (g : Mat N) := by
    rw [star_mul, star_mul, star_star, Matrix.mul_assoc]
  have h2 : (g : Mat N) * D * star (g : Mat N) - (g : Mat N) * star D * star (g : Mat N) =
      (g : Mat N) * (D - star D) * star (g : Mat N) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have h3 : ((g : Mat N) * (D - star D) * star (g : Mat N)).trace = (D - star D).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  rw [h1, h2, h3]
  generalize D - star D = F
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hu']

/-! ## Plaquettes -/

theorem exists_small (hN : 0 < N) (X : Lie N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ s : ℝ, |s| < η → absSU (expSU (s • X)) < δ := by
  have hc : Continuous fun s : ℝ => absSU (expSU (s • X)) :=
    YMFlow.Lib.Misc.continuous_absSU.comp (continuous_expSU.comp (continuous_id.smul continuous_const))
  have h0 : absSU (expSU ((0 : ℝ) • X)) = 0 := by rw [expSU_smul_zero, YMFlow.Lib.SUChart.absSU_one' hN]
  obtain ⟨η, hη, h⟩ := Metric.continuous_iff.1 hc 0 δ hδ
  refine ⟨η, hη, fun s hs => ?_⟩
  have := h s (by rwa [Real.dist_eq, sub_zero])
  rw [h0, Real.dist_eq, sub_zero] at this
  exact (le_abs_self _).trans_lt this

/-- The curl of `thB b`. -/
def cuB (b : ℕ) (p : Plaq ℤ) : ℝ :=
  YMFlow.Lib.Taylor.thB b (p.1, p.2.1.1) + YMFlow.Lib.Taylor.thB b (p.1 + unit p.2.1.1, p.2.1.2) - YMFlow.Lib.Taylor.thB b (p.1 + unit p.2.1.2, p.2.1.1) -
    YMFlow.Lib.Taylor.thB b (p.1, p.2.1.2)

theorem hol_linF (b : ℕ) (X : Lie N) (t : ℝ) (p : Plaq ℤ) :
    hol (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X t) p = expSU ((t * cuB b p) • X) := by
  simp only [hol, YMFlow.Lib.Taylor.linF_CovOps]
  rw [expSU_inv, expSU_inv, YMFlow.Lib.SUChart.expSU_mul_smul, YMFlow.Lib.SUChart.expSU_mul_smul, YMFlow.Lib.SUChart.expSU_mul_smul]
  congr 2
  unfold cuB
  ring

theorem abs_cuB_le (b : ℕ) (hb : 0 < b) (p : Plaq ℤ) : |cuB b p| ≤ 1 := by
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  simp only at hij
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb2 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := one_le_pow₀ hb1
  have e : cuB b (x, ⟨⟨i, j⟩, hij⟩) =
      (YMFlow.Lib.Laplace.th1 (x, i) + YMFlow.Lib.Laplace.th1 (x + unit i, j) - YMFlow.Lib.Laplace.th1 (x + unit j, i) - YMFlow.Lib.Laplace.th1 (x, j)) / (b : ℝ) ^ 2 := by
    have e1 : x + unit i + unit j = x + unit j + unit i := add_right_comm _ _ _
    simp only [cuB, YMFlow.Lib.Taylor.thB, Link.tgt, e1]
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (b : ℝ) ^ 2), div_le_one (by positivity)]
  refine le_trans ?_ hb2
  have hne : j ≠ i := (ne_of_lt hij).symm
  simp only [YMFlow.Lib.Laplace.th1, Pi.add_apply]
  by_cases h1 : i = 1
  · subst h1
    have hj0 : (0 : Dir) ≠ j := by rintro rfl; exact absurd hij (by decide)
    simp [hne, YMFlow.Lib.Misc.unit_apply_ne hj0]
  · by_cases h2 : j = 1
    · subst h2
      by_cases h0 : i = 0
      · subst h0; simp [YMFlow.Lib.Misc.unit_apply_self]
      · simp [h1, YMFlow.Lib.Misc.unit_apply_ne (Ne.symm h0)]
    · simp [h1, h2]

theorem exists_small_hol (hN : 0 < N) (b : ℕ) (hb : 0 < b) (X : Lie N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ t : ℝ, |t| < η → ∀ p, absSU (hol (YMFlow.Lib.Taylor.linF_CovOps (YMFlow.Lib.Taylor.thB b) X t) p) < δ := by
  obtain ⟨η, hη, h⟩ := exists_small hN X hδ
  refine ⟨η, hη, fun t ht p => ?_⟩
  rw [hol_linF]
  apply h
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cuB_le b hb p)).trans_lt ht

/-- The plaquettes stay small after a small change of one link. -/
theorem eventually_hol_small (U : Field ℤ (SU N)) {δ : ℝ} (hU : ∀ p, absSU (hol U p) < δ) (e : Link ℤ)
    (Y : Lie N) : ∀ᶠ s : ℝ in 𝓝 0, ∀ p, absSU (hol (expMul (s • atLink e Y) U) p) < δ := by
  have hc : ∀ l : Link ℤ, Continuous fun s : ℝ => expMul (s • atLink e Y) U l := fun l =>
    (continuous_expSU.comp (continuous_id.smul continuous_const)).mul continuous_const
  have hp : ∀ p ∈ plaqAround {e}, ∀ᶠ s : ℝ in 𝓝 0, absSU (hol (expMul (s • atLink e Y) U) p) < δ := by
    intro p _
    have hcp : Continuous fun s : ℝ => absSU (hol (expMul (s • atLink e Y) U) p) :=
      YMFlow.Lib.Misc.continuous_absSU.comp ((((hc _).mul (hc _)).mul (hc _).inv).mul (hc _).inv)
    have h0 : expMul ((0 : ℝ) • atLink e Y) U = U := by
      funext l; simp [expMul, YMFlow.Lib.SUChart.expSU_zero']
    refine hcp.continuousAt.eventually (gt_mem_nhds ?_)
    show absSU (hol (expMul ((0 : ℝ) • atLink e Y) U) p) < δ
    rw [h0]; exact hU p
  filter_upwards [(Finset.eventually_all (plaqAround {e})).2 hp] with s hs p
  by_cases h : p ∈ plaqAround {e}
  · exact hs p h
  · have hne : ∀ k, p.links k ≠ e := fun k hk => h (mem_plaqAround_of ⟨k, Finset.mem_singleton.2 hk⟩)
    have hl : ∀ k, expMul (s • atLink e Y) U (p.links k) = U (p.links k) := fun k => by
      simp [expMul, atLink, Pi.single_eq_of_ne (hne k), YMFlow.Lib.SUChart.expSU_zero']
    have : hol (expMul (s • atLink e Y) U) p = hol U p := by
      have h0 := hl 0
      have h1 := hl 1
      have h2 := hl 2
      have h3 := hl 3
      simp only [Plaq.links, Matrix.cons_val] at h0 h1 h2 h3
      simp only [hol, h0, h1, h2, h3]
    rw [this]; exact hU p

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

/-- The identity from functions of two indices to matrices, as a linear map. -/
def ofL (N : ℕ) : (Fin N → Fin N → ℂ) →ₗ[ℝ] Mat N where
  toFun f := Matrix.of f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The same as a continuous linear map. -/
def ofCL (N : ℕ) : (Fin N → Fin N → ℂ) →L[ℝ] Mat N := LinearMap.toContinuousLinearMap (ofL N)

theorem ofCL_apply (f : Fin N → Fin N → ℂ) : ofCL N f = Matrix.of f := rfl

/-- The matrix derivative of `s ↦ q_i(exp(sA)U)` at `s = 0`. -/
def dqM (K : Construction N ε) (U : Field ℤ (SU N)) (i : Dir) (A : Field ℤ (Lie N)) : Mat N :=
  ofCL N (fderiv ℝ (chartSU (K.q i) (ballLinks (K.R₀ * K.b)) U) 0 (YMFlow.Lib.Misc.rT _ A))

/-- The derivative of `log(q_i(exp(sA)U) q_i(U)⁻¹)` at `s = 0`. -/
def dq (K : Construction N ε) (U : Field ℤ (SU N)) (i : Dir) (A : Field ℤ (Lie N)) : Lie N :=
  skewL N (dqM K U i A * star ((K.q i U : SU N) : Mat N))

theorem chart_eq_CovOps (K : Construction N ε) (U : Field ℤ (SU N)) (i : Dir) (A : Field ℤ (Lie N)) (s : ℝ) :
    ofCL N (chartSU (K.q i) (ballLinks (K.R₀ * K.b)) U (s • YMFlow.Lib.Misc.rT _ A)) =
      ((K.q i (expMul (s • A) U) : SU N) : Mat N) := by
  have : K.q i (expMul (extendZero (ballLinks (K.R₀ * K.b)) (s • YMFlow.Lib.Misc.rT _ A)) U) =
      K.q i (expMul (s • A) U) := by
    refine K.q_local i _ _ fun l hl => ?_
    have hl' : l ∈ ballLinks (K.R₀ * K.b) := (YMFlow.Lib.Misc.mem_ball_iff l i _).1 hl
    simp only [expMul, extendZero, dif_pos hl', Pi.smul_apply, YMFlow.Lib.Misc.rT]
  rw [ofCL_apply]
  unfold chartSU
  rw [this]
  rfl

theorem chart_diff (K : Construction N ε) (U : Field ℤ (SU N)) (hU : ∀ p, absSU (hol U p) ≤ K.δ₀) (i : Dir) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chartSU (K.q i) (ballLinks (K.R₀ * K.b)) U) 0 := by
  obtain ⟨δ₁, h1, h⟩ := K.q_smooth
  exact h i U fun p _ => (hU p).trans_lt h1

theorem hasDerivAt_q (K : Construction N ε) (U : Field ℤ (SU N)) (hU : ∀ p, absSU (hol U p) ≤ K.δ₀)
    (i : Dir) (A : Field ℤ (Lie N)) :
    HasDerivAt (fun s : ℝ => ((K.q i (expMul (s • A) U) : SU N) : Mat N)) (dqM K U i A) 0 := by
  have hd : DifferentiableAt ℝ (chartSU (K.q i) (ballLinks (K.R₀ * K.b)) U) 0 :=
    (chart_diff K U hU i).differentiableAt (by simp)
  have hl : HasDerivAt (fun s : ℝ => s • YMFlow.Lib.Misc.rT (ballLinks (K.R₀ * K.b)) A) (YMFlow.Lib.Misc.rT _ A) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (YMFlow.Lib.Misc.rT (ballLinks (K.R₀ * K.b)) A)
  have hd' : HasFDerivAt (chartSU (K.q i) (ballLinks (K.R₀ * K.b)) U)
      (fderiv ℝ (chartSU (K.q i) (ballLinks (K.R₀ * K.b)) U) 0)
      ((0 : ℝ) • YMFlow.Lib.Misc.rT (ballLinks (K.R₀ * K.b)) A) := by
    rw [zero_smul]; exact hd.hasFDerivAt
  have h2 := (ofCL N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd'.comp_hasDerivAt (0 : ℝ) hl)
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact (YMFlow.Lib.SUChart.chart_eq_CovOps K U i A s).symm

theorem hasDerivAt_dq (K : Construction N ε) (U : Field ℤ (SU N)) (hU : ∀ p, absSU (hol U p) ≤ K.δ₀)
    (i : Dir) (A : Field ℤ (Lie N)) :
    HasDerivAt (fun s : ℝ => logSU (K.q i (expMul (s • A) U) * (K.q i U)⁻¹)) (dq K U i A) 0 := by
  refine YMFlow.Lib.SUChart.hasDerivAt_logSU_CovOps (V := fun s => K.q i (expMul (s • A) U) * (K.q i U)⁻¹) ?_ ?_
  · rw [YMFlow.Lib.Misc.expMul_zero_smul, mul_inv_cancel]
  · exact (hasDerivAt_q K U hU i A).mul_const (star ((K.q i U : SU N) : Mat N))

/-! ## Linearity and locality -/

theorem dq_add (K : Construction N ε) (U : Field ℤ (SU N)) (i : Dir) (A B : Field ℤ (Lie N)) :
    dq K U i (A + B) = dq K U i A + dq K U i B := by
  have : YMFlow.Lib.Misc.rT (ballLinks (K.R₀ * K.b)) (A + B) = YMFlow.Lib.Misc.rT _ A + YMFlow.Lib.Misc.rT _ B := rfl
  simp only [dq, dqM, this, map_add, Matrix.add_mul]

theorem dq_smul (K : Construction N ε) (U : Field ℤ (SU N)) (i : Dir) (c : ℝ) (A : Field ℤ (Lie N)) :
    dq K U i (c • A) = c • dq K U i A := by
  have : YMFlow.Lib.Misc.rT (ballLinks (K.R₀ * K.b)) (c • A) = c • YMFlow.Lib.Misc.rT _ A := rfl
  simp only [dq, dqM, this, map_smul, Matrix.smul_mul]

theorem dq_zero (K : Construction N ε) (U : Field ℤ (SU N)) (i : Dir) : dq K U i 0 = 0 := by
  have := dq_smul K U i 0 0
  simpa using this

theorem dq_sum (K : Construction N ε) (U : Field ℤ (SU N)) (i : Dir) {κ : Type} (s : Finset κ)
    (A : κ → Field ℤ (Lie N)) : dq K U i (∑ k ∈ s, A k) = ∑ k ∈ s, dq K U i (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dq_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dq_add, ih]

theorem dq_local (K : Construction N ε) (U : Field ℤ (SU N)) (i : Dir) (A B : Field ℤ (Lie N))
    (h : ∀ l ∈ ballLinks (K.R₀ * K.b), A l = B l) : dq K U i A = dq K U i B := by
  have : YMFlow.Lib.Misc.rT (ballLinks (K.R₀ * K.b)) A = YMFlow.Lib.Misc.rT _ B := funext fun l => h l l.2
  simp only [dq, dqM, this]

/-! ## Gauge covariance -/

theorem dq_gauge (K : Construction N ε) (U : Field ℤ (SU N)) (hU : ∀ p, absSU (hol U p) < K.δ₀)
    (g : Gauge ℤ N) (i : Dir) (e : Link ℤ) (Y : Lie N) :
    dq K (gaugeAct g U) i (atLink e Y) = adSU (g 0) (dq K U i (atLink e (adSU (g e.1)⁻¹ Y))) := by
  have hU' : ∀ p, absSU (hol U p) ≤ K.δ₀ := fun p => (hU p).le
  have hgU : ∀ p, absSU (hol (gaugeAct g U) p) ≤ K.δ₀ := fun p => by rw [YMFlow.Lib.Haar.absSU_hol_gauge]; exact hU' p
  set Y' := adSU (g e.1)⁻¹ Y
  have hA : ∀ s : ℝ, expMul (s • atLink e Y) (gaugeAct g U) = gaugeAct g (expMul (s • atLink e Y') U) := by
    intro s
    rw [expMul_gaugeAct]
    congr 2
    funext l
    simp only [Pi.smul_apply, atLink, Pi.single_apply, adSU_smul]
    split_ifs with h
    · rw [h]
    · rw [adSU_zero]
  have h1 := hasDerivAt_dq K (gaugeAct g U) hgU i (atLink e Y)
  set D := dqM K U i (atLink e Y') * star ((K.q i U : SU N) : Mat N)
  have hm : HasDerivAt (fun s : ℝ => ((K.q i (expMul (s • atLink e Y') U) * (K.q i U)⁻¹ : SU N) : Mat N)) D 0 :=
    (hasDerivAt_q K U hU' i (atLink e Y')).mul_const (star ((K.q i U : SU N) : Mat N))
  have hm2 : HasDerivAt (fun s : ℝ => ((g 0 * (K.q i (expMul (s • atLink e Y') U) * (K.q i U)⁻¹) * (g 0)⁻¹ :
      SU N) : Mat N)) ((g 0 : Mat N) * D * star (g 0 : Mat N)) 0 :=
    (hm.const_mul (g 0 : Mat N)).mul_const (star (g 0 : Mat N))
  have h2 := YMFlow.Lib.SUChart.hasDerivAt_logSU_CovOps (V := fun s : ℝ => g 0 * (K.q i (expMul (s • atLink e Y') U) * (K.q i U)⁻¹) *
    (g 0)⁻¹) (by rw [YMFlow.Lib.Misc.expMul_zero_smul]; group) hm2
  have hev : (fun s : ℝ => logSU (K.q i (expMul (s • atLink e Y) (gaugeAct g U)) * (K.q i (gaugeAct g U))⁻¹))
      =ᶠ[𝓝 0] fun s => logSU (g 0 * (K.q i (expMul (s • atLink e Y') U) * (K.q i U)⁻¹) * (g 0)⁻¹) := by
    filter_upwards [eventually_hol_small U hU e Y'] with s hs
    rw [hA s, YMFlow.Lib.Torus.q_gauge K _ g i (fun p => (hs p).le) (fun p => by rw [YMFlow.Lib.Haar.absSU_hol_gauge]; exact (hs p).le),
      YMFlow.Lib.Torus.q_gauge K U g i hU' hgU]
    congr 1
    group
  rw [(h1.congr_of_eventuallyEq hev.symm).unique h2, skewL_conj]
  rfl

/-! ## Covariant gradients of one-point functions -/

/-- `exp(s ∇_Uψ)U` is the gauge transform of `U` by `exp(-sψ)` for a one-point function `ψ`. -/
theorem expMul_grad (U : Field ℤ (SU N)) (p : Pt ℤ) (Y : Lie N) (s : ℝ) :
    expMul (s • covGradZ U (Pi.single p Y)) U =
      gaugeAct (fun x => expSU ((-s) • (Pi.single p Y : Pt ℤ → Lie N) x)) U := by
  funext e
  simp only [expMul, gaugeAct, covGradZ, Pi.smul_apply]
  by_cases h1 : e.tgt = p
  · have h2 : e.1 ≠ p := fun h => YMFlow.Lib.Torus.tgt_ne e (h1.trans h.symm)
    rw [h1, Pi.single_eq_same, Pi.single_eq_of_ne h2, sub_zero, smul_zero, YMFlow.Lib.SUChart.expSU_zero', one_mul, expSU_inv,
      neg_neg, ← adSU_smul, expSU_adSU, inv_mul_cancel_right]
  · rw [Pi.single_eq_of_ne h1, adSU_zero, zero_sub, smul_zero, YMFlow.Lib.SUChart.expSU_zero', _root_.inv_one, mul_one, smul_neg, neg_smul]

theorem coarse_unit_ne (b : ℕ) (hb : 0 < b) (i : Dir) : coarseZ b (unit i) ≠ 0 := by
  intro h
  have := congrFun h i
  simp [coarseZ, unit] at this
  omega

theorem logSU_exp_deriv (Z : Lie N) : HasDerivAt (fun s : ℝ => logSU (expSU (s • Z))) Z 0 := by
  have h : HasDerivAt (fun s : ℝ => ((expSU (s • Z) : SU N) : Mat N)) Z.mat 0 := by
    have := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z.mat (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at this
    exact this
  have h2 := YMFlow.Lib.SUChart.hasDerivAt_logSU_CovOps (by rw [expSU_smul_zero]) h
  have : skewL N Z.mat = Z := by rw [YMFlow.Lib.SUChart.skewL_apply_Mixed, skewPart_mat]
  rwa [this] at h2

/-- **`Q'` of a covariant gradient.** -/
theorem dq_grad (K : Construction N ε) (U : Field ℤ (SU N)) (hU : ∀ p, absSU (hol U p) ≤ K.δ₀)
    (i : Dir) (p : Pt ℤ) (Y : Lie N) :
    dq K U i (covGradZ U (Pi.single p Y)) =
      adSU (K.q i U) ((Pi.single p Y : Pt ℤ → Lie N) (coarseZ K.b (unit i))) -
        (Pi.single p Y : Pt ℤ → Lie N) 0 := by
  have hb : 0 < K.b := lt_of_lt_of_le (by norm_num) K.three_le_b
  set ψ : Pt ℤ → Lie N := Pi.single p Y with hψ
  have h1 := hasDerivAt_dq K U hU i (covGradZ U ψ)
  set Z := adSU (K.q i U) (ψ (coarseZ K.b (unit i))) - ψ 0 with hZ
  have hf : (fun s : ℝ => logSU (K.q i (expMul (s • covGradZ U ψ) U) * (K.q i U)⁻¹)) =
      fun s => logSU (expSU (s • Z)) := by
    funext s
    rw [hψ, expMul_grad, YMFlow.Lib.Torus.q_gauge K U _ i hU (fun q => by rw [YMFlow.Lib.Haar.absSU_hol_gauge]; exact hU q)]
    congr 1
    by_cases h0 : (0 : Pt ℤ) = p
    · have h2 : coarseZ K.b (unit i) ≠ p := fun h => coarse_unit_ne K.b hb i (h.trans h0.symm)
      rw [hZ, hψ, Pi.single_eq_of_ne h2, adSU_zero, zero_sub, smul_zero, YMFlow.Lib.SUChart.expSU_zero', _root_.inv_one, mul_one,
        mul_inv_cancel_right, smul_neg, neg_smul]
    · rw [hZ, hψ, Pi.single_eq_of_ne h0, sub_zero, smul_zero, YMFlow.Lib.SUChart.expSU_zero', one_mul, expSU_inv, neg_neg,
        ← adSU_smul, expSU_adSU]
  rw [hf] at h1
  exact h1.unique (logSU_exp_deriv Z)

end YMFlow.Lib.SUChart
end
end
