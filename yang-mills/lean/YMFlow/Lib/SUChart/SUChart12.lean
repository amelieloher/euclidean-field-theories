module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Trace
public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Laplace.Laplace06
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc15
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart05
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Series.Series02
public import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor08
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Taylor.Taylor17
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.Torus05

/-!
# YMFlow.Lib.SUChart.SUChart12

Library subject `SUChart`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Scaling.MulJ`
- `YMFlow.M3.Proofs.Scaling.DMat`
- `YMFlow.M3.Proofs.Scaling.Ad`
- `YMFlow.M3.Proofs.Ward.GV`
- `YMFlow.M3.Proofs.Ward.OneP`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}
variable {ι κ μ : Type} [Fintype κ]

/-- Two `C²` matrix functions with the same coefficients up to `t²`. -/
def JEq (M M' : ℝ → Matrix ι μ ℝ) : Prop := YMFlow.Lib.Taylor.SmM M ∧ YMFlow.Lib.Taylor.SmM M' ∧ ∀ k ≤ 2, YMFlow.Lib.Taylor.tcM_Scaling k M = YMFlow.Lib.Taylor.tcM_Scaling k M'

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart.JEq

open Matrix
open YMFlow
variable {N : ℕ}
variable {ι κ μ : Type} [Fintype κ]

theorem refl {M : ℝ → Matrix ι μ ℝ} (h : YMFlow.Lib.Taylor.SmM M) : JEq M M := ⟨h, h, fun _ _ => rfl⟩

theorem symm {M M' : ℝ → Matrix ι μ ℝ} (h : JEq M M') : JEq M' M :=
  ⟨h.2.1, h.1, fun k hk => (h.2.2 k hk).symm⟩

theorem trans {M M' M'' : ℝ → Matrix ι μ ℝ} (h : JEq M M') (h' : JEq M' M'') : JEq M M'' :=
  ⟨h.1, h'.2.1, fun k hk => (h.2.2 k hk).trans (h'.2.2 k hk)⟩

theorem of_eq {M M' : ℝ → Matrix ι μ ℝ} (hM : YMFlow.Lib.Taylor.SmM M) (h : ∀ t, M t = M' t) : JEq M M' := by
  have e : M = M' := funext h
  subst e
  exact JEq.refl hM

end YMFlow.Lib.SUChart.JEq

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}

/-- The coefficients up to `t²` of the family `M R` are affine in `log R`, entry by entry. -/
def JAff (M : ℝ → ℝ → LieEnd N) : Prop :=
  (∀ R, 2 ≤ R → YMFlow.Lib.Taylor.SmM (M R)) ∧ ∀ k ≤ 2, ∀ α β, AffLog (fun R => YMFlow.Lib.Taylor.tcM_Scaling k (M R) α β)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart.JAff

open Matrix
open YMFlow
variable {N : ℕ}

theorem congr {M M' : ℝ → ℝ → LieEnd N} (h : JAff M) (he : ∀ R, 2 ≤ R → JEq (M R) (M' R)) : JAff M' := by
  refine ⟨fun R hR => (he R hR).2.1, fun k hk α β => (h.2 k hk α β).congr fun R hR => ?_⟩
  rw [(he R hR).2.2 k hk]

end YMFlow.Lib.SUChart.JAff

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}

theorem tcM_sum {ν : Type} (s : Finset ν) {M : ν → ℝ → LieEnd N} (h : ∀ i, YMFlow.Lib.Taylor.SmM (M i)) {n : ℕ} (hn : n ≤ 2) :
    YMFlow.Lib.Taylor.tcM_Scaling n (fun t => ∑ i ∈ s, M i t) = ∑ i ∈ s, YMFlow.Lib.Taylor.tcM_Scaling n (M i) := by
  funext a c
  simp only [YMFlow.Lib.Taylor.tcM_Scaling, Matrix.sum_apply]
  exact YMFlow.Lib.Taylor.taylorCoeff_sum s (fun i => h i a c) hn

theorem smM_FrD (y : Pt ℤ) (e : Link ℤ) : YMFlow.Lib.Taylor.SmM (fun t => FrD (N := N) t y e) := YMFlow.Lib.Taylor.SmM.const _

theorem smM_pow_smul (m : ℕ) (M : LieEnd N) : YMFlow.Lib.Taylor.SmM (fun t : ℝ => t ^ m • M) :=
  YMFlow.Lib.Taylor.SmM.smul (contDiff_id.pow m) (YMFlow.Lib.Taylor.SmM.const M)

theorem tcM_eval_mul {S S' S'' : Type} (F : TKer N S S') (G : TKer N S' S'') (s : S) (s' : S') (s'' : S'')
    (n : Fin 3) : YMFlow.Lib.Taylor.tcM_Scaling n (fun t => F.eval t s s' * G.eval t s' s'') =
      ∑ a : Fin 3, ∑ c : Fin 3, if (a : ℕ) + c = n then F a s s' * G c s' s'' else 0 := by
  have hn : (n : ℕ) ≤ 2 := by omega
  simp only [eval_mul_eval]
  rw [tcM_sum _ (fun a => YMFlow.Lib.Taylor.SmM.sum _ fun c => smM_pow_smul _ _) hn]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tcM_sum _ (fun c => smM_pow_smul _ _) hn]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tcM_pow_smul]
  simp only [eq_comm]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart.JEq

open Matrix
open YMFlow
variable {N : ℕ}
variable {ι κ μ : Type} [Fintype κ]

theorem add {M M' B B' : ℝ → Matrix ι μ ℝ} (h : JEq M M') (hB : JEq B B') :
    JEq (fun t => M t + B t) (fun t => M' t + B' t) := by
  refine ⟨h.1.add hB.1, h.2.1.add hB.2.1, fun k hk => ?_⟩
  rw [YMFlow.Lib.Taylor.tcM_add_Scaling h.1 hB.1 hk, YMFlow.Lib.Taylor.tcM_add_Scaling h.2.1 hB.2.1 hk, h.2.2 k hk, hB.2.2 k hk]

end YMFlow.Lib.SUChart.JEq

namespace YMFlow.Lib.SUChart.JAff

open Matrix
open YMFlow
variable {N : ℕ}

theorem add {M M' : ℝ → ℝ → LieEnd N} (h : JAff M) (h' : JAff M') : JAff (fun R t => M R t + M' R t) := by
  refine ⟨fun R hR => (h.1 R hR).add (h'.1 R hR), fun k hk α β => ((h.2 k hk α β).add (h'.2 k hk α β)).congr
    fun R hR => ?_⟩
  rw [YMFlow.Lib.Taylor.tcM_add_Scaling (h.1 R hR) (h'.1 R hR) hk, Matrix.add_apply]

end YMFlow.Lib.SUChart.JAff

namespace YMFlow.Lib.SUChart.JEq

open Matrix
open YMFlow
variable {N : ℕ}
variable {ι κ μ : Type} [Fintype κ]

theorem mul {M M' : ℝ → Matrix ι κ ℝ} {B B' : ℝ → Matrix κ μ ℝ} (h : JEq M M') (hB : JEq B B') :
    JEq (fun t => M t * B t) (fun t => M' t * B' t) := by
  refine ⟨h.1.mul hB.1, h.2.1.mul hB.2.1, fun k hk => ?_⟩
  rw [YMFlow.Lib.Taylor.tcM_mul_Scaling h.1 hB.1 hk, YMFlow.Lib.Taylor.tcM_mul_Scaling h.2.1 hB.2.1 hk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [h.2.2 i (hi'.trans hk), hB.2.2 (k - i) ((Nat.sub_le k i).trans hk)]

end YMFlow.Lib.SUChart.JEq

namespace YMFlow.Lib.SUChart.JAff

open Matrix
open YMFlow
variable {N : ℕ}

theorem mul_left {M : ℝ → ℝ → LieEnd N} (h : JAff M) {P : ℝ → LieEnd N} (hP : YMFlow.Lib.Taylor.SmM P) :
    JAff (fun R t => P t * M R t) := by
  refine ⟨fun R hR => hP.mul (h.1 R hR), fun k hk α β => ?_⟩
  refine (AffLog.sum (Finset.range (k + 1)) fun i => AffLog.sum Finset.univ fun γ =>
    (h.2 (k - i) ((Nat.sub_le k i).trans hk) γ β).const_mul (YMFlow.Lib.Taylor.tcM_Scaling i P α γ)).congr fun R hR => ?_
  rw [YMFlow.Lib.Taylor.tcM_mul_Scaling hP (h.1 R hR) hk, Matrix.sum_apply]
  simp only [Matrix.mul_apply]

theorem mul_right {M : ℝ → ℝ → LieEnd N} (h : JAff M) {P : ℝ → LieEnd N} (hP : YMFlow.Lib.Taylor.SmM P) :
    JAff (fun R t => M R t * P t) := by
  refine ⟨fun R hR => (h.1 R hR).mul hP, fun k hk α β => ?_⟩
  refine (AffLog.sum_mem (Finset.range (k + 1)) fun i hi => AffLog.sum Finset.univ fun γ =>
    ((h.2 i (by have := Finset.mem_range.mp hi; omega) α γ).mul_const' (YMFlow.Lib.Taylor.tcM_Scaling (k - i) P γ β))).congr
      fun R hR => ?_
  rw [YMFlow.Lib.Taylor.tcM_mul_Scaling (h.1 R hR) hP hk, Matrix.sum_apply]
  simp only [Matrix.mul_apply]

end YMFlow.Lib.SUChart.JAff

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}
variable {S : Type}

theorem smM_endSum (F : TKer N S (Pt ℤ)) (G : TKer N (Pt ℤ) (Link ℤ)) (s : S) (e : Link ℤ) :
    YMFlow.Lib.Taylor.SmM (fun t => endSum F G t s e) :=
  ((YMFlow.Lib.Taylor.smM_eval F s e.1).mul (YMFlow.Lib.Taylor.smM_eval G e.1 e)).add ((YMFlow.Lib.Taylor.smM_eval F s e.tgt).mul (YMFlow.Lib.Taylor.smM_eval G e.tgt e))

/-- **The coefficients of `F.mul G`.** -/
theorem mul_eq_endSum {F : TKer N S (Pt ℤ)} {G : TKer N (Pt ℤ) (Link ℤ)} (hG : EndSupp G) (n : Fin 3) (s : S)
    (e : Link ℤ) : (F.mul G) n s e = YMFlow.Lib.Taylor.tcM_Scaling n (fun t => endSum F G t s e) := by
  have hn : (n : ℕ) ≤ 2 := by omega
  simp only [endSum]
  rw [YMFlow.Lib.Taylor.tcM_add_Scaling ((YMFlow.Lib.Taylor.smM_eval F s e.1).mul (YMFlow.Lib.Taylor.smM_eval G e.1 e)) ((YMFlow.Lib.Taylor.smM_eval F s e.tgt).mul (YMFlow.Lib.Taylor.smM_eval G e.tgt e)) hn,
    tcM_eval_mul, tcM_eval_mul, ← Finset.sum_add_distrib]
  simp only [TKer.mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rw [tsum_eq_sum (s := {e.1, e.tgt}), Finset.sum_pair (YMFlow.Lib.Misc.tgt_ne e)]
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    rw [hG c y e (Ne.symm hy.1) (Ne.symm hy.2), Matrix.mul_zero]
  · rw [add_zero]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem hasDerivAt_ex_entry (A : LieEnd N) (c : ℝ) (α β : LieIdx N) :
    HasDerivAt (fun s => ex A (-s) α β) (-(A * ex A (-c)) α β) c := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A (-c)
  have h2 := ((YMFlow.Lib.Taylor.entryL α β).hasFDerivAt.comp_hasDerivAt (-c) h).scomp c (hasDerivAt_neg c)
  have h2' : HasDerivAt (fun s => ex A (-s) α β) ((-1 : ℝ) • ((A * ex A (-c)) α β)) c := h2
  rw [neg_one_smul] at h2'
  exact h2'

/-- **`Ad(exp(cX)) = exp(c ad_X)`.** -/
theorem adExp_eq (X : Lie N) (c : ℝ) : adExp X c = ex (adMat X) c := by
  have hg : ∀ α β, ∀ s, HasDerivAt (fun s => (adExp X s * ex (adMat X) (-s)) α β) 0 s := by
    intro α β s
    have h : HasDerivAt (fun s => (adExp X s * ex (adMat X) (-s)) α β)
        (∑ γ, ((adExp X s * adMat X) α γ * ex (adMat X) (-s) γ β +
          adExp X s α γ * (-(adMat X * ex (adMat X) (-s))) γ β)) s := by
      simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun γ _ => (hasDerivAt_adExp X s α γ).mul (hasDerivAt_ex_entry (adMat X) s γ β)
    convert h using 1
    rw [Finset.sum_add_distrib, ← Matrix.mul_apply, ← Matrix.mul_apply, Matrix.mul_neg, Matrix.mul_assoc,
      Matrix.neg_apply, add_neg_cancel]
  have hc : adExp X c * ex (adMat X) (-c) = 1 := by
    funext α β
    have := is_const_of_deriv_eq_zero (fun s => (hg α β s).differentiableAt) (fun s => (hg α β s).deriv) c 0
    rw [this]
    show (adSUMat (expSU ((0 : ℝ) • X)) * ex (adMat X) (-0)) α β = (1 : LieEnd N) α β
    rw [YMFlow.Lib.SUChart.expSU_smul_zero, adSUMat_one, neg_zero, ex_zero, Matrix.mul_one]
  calc adExp X c = adExp X c * ex (adMat X) (-c) * ex (adMat X) c := by
        rw [Matrix.mul_assoc, ← ex_add, neg_add_cancel, ex_zero, Matrix.mul_one]
    _ = ex (adMat X) c := by rw [hc, Matrix.one_mul]

theorem adSUMat_expSU_Scaling (X : Lie N) (c : ℝ) : adSUMat (expSU (c • X)) = ex (adMat X) c := adExp_eq X c

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius Topology ContDiff
open Filter
open YMFlow
variable {N : ℕ}

/-- The cancellation of the transports of a link. -/
theorem PQ (X : Lie N) (t : ℝ) (k : Link ℤ) (Y : Lie N) : YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k))
    (YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt k) (ptR k.1)) Y) = Y := YMFlow.Lib.Taylor.matAct_Upsilon_cancel' X t k Y

/-- The trace is invariant under the transports. -/
theorem trace_PQ (X : Lie N) (t : ℝ) (k : Link ℤ) (L : Lie N →L[ℝ] Lie N) :
    ∑ β, inner ℝ (lieBasis N β) (YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt k) (ptR k.1)) (L (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k))
      (lieBasis N β)))) = ∑ β, inner ℝ (lieBasis N β) (L (lieBasis N β)) := by
  set P : Lie N →ₗ[ℝ] Lie N := (YMFlow.Lib.SUChart.matActLin (Upsilon X t (ptR k.1) (midpt k))).toLinearMap
  set Q : Lie N →ₗ[ℝ] Lie N := (YMFlow.Lib.SUChart.matActLin (Upsilon X t (midpt k) (ptR k.1))).toLinearMap
  have h1 := LinearMap.trace_eq_sum_inner (Q ∘ₗ L.toLinearMap ∘ₗ P) (lieBasis N)
  have h2 := LinearMap.trace_eq_sum_inner L.toLinearMap (lieBasis N)
  have h3 : LinearMap.trace ℝ (Lie N) (Q ∘ₗ L.toLinearMap ∘ₗ P) = LinearMap.trace ℝ (Lie N) L.toLinearMap := by
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]
    congr 1
    refine LinearMap.ext fun Y => ?_
    show L (P (Q Y)) = L Y
    exact congrArg L (PQ X t k Y)
  exact h1.symm.trans (h3.trans h2)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}

theorem adSUMat_magField (X : Lie N) (t : ℝ) (e : Link ℤ) :
    adSUMat (magField X t e) = ex (adMat X) (YMFlow.Lib.Laplace.th1 e * t) := by
  unfold magField YMFlow.Lib.Laplace.th1
  split_ifs with h
  · rw [YMFlow.Lib.SUChart.adSUMat_expSU_Scaling, mul_comm]
  · rw [adSUMat_one, zero_mul, ex_zero]

/-- The value of `𝒟` at `t`. -/
def Dmat (X : Lie N) (t : ℝ) (e : Link ℤ) (x : Pt ℤ) : LieEnd N :=
  Upsilon X t (midpt e) (ptR e.1) *
    ((if e.tgt = x then (1 : ℝ) else 0) • ex (adMat X) (YMFlow.Lib.Laplace.th1 e * t) - (if e.1 = x then (1 : ℝ) else 0) • 1)

/-- **The coefficients of `𝒟`.** -/
theorem Dker0_apply (X : Lie N) (n : Fin 3) (e : Link ℤ) (x : Pt ℤ) :
    Dker0 X n e x = YMFlow.Lib.Taylor.tcM_Scaling n (fun t => Dmat X t e x) := by
  funext α β
  simp only [Dker0, Dker, YMFlow.Lib.Taylor.tcM_Scaling]
  congr 1
  funext t
  have h0 : (fun e' : Link ℤ => matAct (Upsilon X t (ptR e'.1) (midpt e')) ((0 : Field ℤ (Lie N)) e')) =
      (0 : Field ℤ (Lie N)) := by
    funext e'
    exact YMFlow.Lib.Misc.matAct_zero _
  change inner ℝ (lieBasis N α) (transDA X t (0 + ∑ i : Fin 0, _) (Pi.single x (lieBasis N β)) e) = _
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, transDA, h0, gaugeDerivD_zero, YMFlow.Lib.Misc.inner_matAct,
    inner_basis_D, adSUMat_magField]
  rw [Dmat, Matrix.mul_apply]

theorem Dmat_eq_zero (X : Lie N) (t : ℝ) (e : Link ℤ) {x : Pt ℤ} (h1 : e.1 ≠ x) (h2 : e.tgt ≠ x) :
    Dmat X t e x = 0 := by
  simp [Dmat, h1, h2]

theorem Dker0_eq_zero (X : Lie N) (n : Fin 3) (e : Link ℤ) {x : Pt ℤ} (h1 : e.1 ≠ x) (h2 : e.tgt ≠ x) :
    Dker0 X n e x = 0 := by
  rw [Dker0_apply]
  funext α β
  simp [YMFlow.Lib.Taylor.tcM_Scaling, Dmat_eq_zero X _ e h1 h2, taylorCoeff]

theorem kU_tgt (e : Link ℤ) (t : ℝ) :
    YMFlow.Lib.Misc.kU (midpt e) (ptR e.tgt) * t + -(YMFlow.Lib.Laplace.th1 e * t) + YMFlow.Lib.Misc.kU (ptR e.1) (midpt e) * t = 0 := by
  obtain ⟨p, i⟩ := e
  simp only [YMFlow.Lib.Misc.kU, midpt, ptR, YMFlow.Lib.Laplace.th1, Link.tgt, unit, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  all_goals simp
  all_goals ring

/-- **`Υ(m_e,y)𝒟(e,y)ᵀ` is the centred difference.** -/
theorem frame_Dmat (X : Lie N) (t : ℝ) (y : Pt ℤ) (e : Link ℤ) :
    Upsilon X t (midpt e) (ptR y) * (Dmat X t e y)ᵀ = FrD t y e := by
  simp only [Dmat, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    YMFlow.Lib.Misc.Upsilon_transpose, ex_transpose, FrD]
  by_cases h2 : e.tgt = y
  · have h1 : e.1 ≠ y := fun h => YMFlow.Lib.Misc.tgt_ne e (h.trans h2.symm)
    subst h2
    simp only [if_true, h1, if_false, zero_smul, sub_zero, one_smul]
    rw [Upsilon_eq, Upsilon_eq, ← Matrix.mul_assoc, ← ex_add, ← ex_add, kU_tgt, ex_zero]
  · by_cases h1 : e.1 = y
    · subst h1
      simp only [h2, if_false, if_true, zero_smul, zero_sub, one_smul, Matrix.neg_mul, Matrix.one_mul,
        Matrix.mul_neg]
      rw [Upsilon_inv]
      simp
    · simp [h1, h2]

/-- **`𝒟* = ofFrame FrD`.** -/
theorem adj_Dker0 (X : Lie N) :
    (Dker0 X).adj = TKer.ofFrame X ptSites linkSites (fun t y e => FrD (N := N) t y e) := by
  funext n y e
  have hn : (n : ℕ) ≤ 2 := by omega
  rw [YMFlow.Lib.Taylor.ofFrame_apply]
  have h : (fun t => Upsilon X t (ptSites.pos y) (linkSites.pos e) * FrD (N := N) t y e) =
      fun t => (Dmat X t e y)ᵀ := by
    funext t
    rw [← frame_Dmat X t y e, ← Matrix.mul_assoc]
    change Upsilon X t (ptR y) (midpt e) * Upsilon X t (midpt e) (ptR y) * _ = _
    rw [Upsilon_inv, Matrix.one_mul]
  rw [h, tcM_transpose, ← Dker0_apply]
  rfl

theorem adj_eq_zero (X : Lie N) (n : Fin 3) {y : Pt ℤ} {e : Link ℤ} (h1 : e.1 ≠ y) (h2 : e.tgt ≠ y) :
    (Dker0 X).adj n y e = 0 := by
  simp only [TKer.adj, Dker0_eq_zero X n e h1 h2, Matrix.transpose_zero]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}
variable {S : Type}

theorem endSupp_adj (X : Lie N) : EndSupp (Dker0 X).adj := fun c _ _ h1 h2 => adj_eq_zero X c h1 h2

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem norm_chart_fT_le (W : LocalTerms N c Cj) (p : Pt ℤ × Finset (Link ℤ)) (V : Field ℤ (SU N)) {i j : ℕ}
    (hij : i ≤ j) :
    ‖iteratedFDeriv ℝ i (chart (YMFlow.Lib.Series.fT W p) (shiftLinks p.1 p.2) V) 0‖ ≤ (cNorm (W.a p.2) p.2 j).toReal := by
  have := YMFlow.Lib.Torus.norm_derivX_shift (W.a p.2) p.1 p.2 V i
  unfold derivX at this
  unfold YMFlow.Lib.Series.fT
  rw [this]
  exact YMFlow.Lib.Taylor.norm_derivX_le W p.2 _ hij

theorem abs_fT_le (W : LocalTerms N c Cj) (p : Pt ℤ × Finset (Link ℤ)) (V : Field ℤ (SU N)) (j : ℕ) :
    |YMFlow.Lib.Series.fT W p V| ≤ (cNorm (W.a p.2) p.2 j).toReal := by
  have h := norm_chart_fT_le W p V (Nat.zero_le j)
  rw [norm_iteratedFDeriv_zero] at h
  have e : chart (YMFlow.Lib.Series.fT W p) (shiftLinks p.1 p.2) V 0 = YMFlow.Lib.Series.fT W p V := by
    unfold chart
    congr 1
    funext f
    simp [expMul, extendZero, YMFlow.Lib.SUChart.expSU_zero']
  rwa [e, Real.norm_eq_abs] at h

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}

theorem magPhase_cancel (X : Lie N) (t r : ℝ) : magPhase X t (-r) * magPhase X t r = 1 := by
  rw [YMFlow.Lib.Torus.magPhase_eq, YMFlow.Lib.Torus.magPhase_eq, ← ex_add, neg_mul, neg_add_cancel, ex_zero]

theorem split_mag (X : Lie N) (F : TKer N (Pt ℤ) (Pt ℤ)) (G : TKer N (Pt ℤ) (Link ℤ)) (t r0 r1 a1 a2 : ℝ)
    (x : Pt ℤ) (e : Link ℤ) :
    magPhase X t r0 * endSum F G t x e * magPhase X t r1 =
      (magPhase X t r0 * F.eval t x e.1 * magPhase X t (-a1)) *
          (magPhase X t a1 * G.eval t e.1 e * magPhase X t r1) +
        (magPhase X t r0 * F.eval t x e.tgt * magPhase X t (-a2)) *
          (magPhase X t a2 * G.eval t e.tgt e * magPhase X t r1) := by
  simp only [endSum, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (magPhase X t (-a1)) (magPhase X t a1), magPhase_cancel, Matrix.one_mul,
    ← Matrix.mul_assoc (magPhase X t (-a2)) (magPhase X t a2), magPhase_cancel, Matrix.one_mul]

/-- The polynomial `eval F` has the coefficients of `F`. -/
theorem jEq_eval_of {S S' : Type} {F : TKer N S S'} {s : S} {s' : S'} {M : ℝ → LieEnd N} (hM : YMFlow.Lib.Taylor.SmM M)
    (h : ∀ n : Fin 3, YMFlow.Lib.Taylor.tcM_Scaling n M = F n s s') : JEq M (fun t => F.eval t s s') :=
  ⟨hM, YMFlow.Lib.Taylor.smM_eval F s s', fun k hk => by rw [h ⟨k, by omega⟩, YMFlow.Lib.Torus.tcM_eval_le F s s' hk]⟩

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}
variable {S : Type}

theorem jEq_mul_endSum {F : TKer N S (Pt ℤ)} {G : TKer N (Pt ℤ) (Link ℤ)} (hG : EndSupp G) (s : S) (e : Link ℤ) :
    JEq (fun t => endSum F G t s e) (fun t => (F.mul G).eval t s e) :=
  jEq_eval_of (smM_endSum F G s e) fun n => (mul_eq_endSum hG n s e).symm

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}

theorem jEq_magnetic {S S' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {F : TKer N S S'}
    (hF : F.CommMagnetic X dS dS') (u : Pt ℤ) (s : S) (s' : S') :
    JEq (fun t => magPhase X t ((u 0 : ℝ) * dS.pos s 1) * F.eval t (dS.shift u s) (dS'.shift u s') *
      magPhase X t (-((u 0 : ℝ) * dS'.pos s' 1))) (fun t => F.eval t s s') :=
  jEq_eval_of (((YMFlow.Lib.Torus.smM_magPhase X _).mul (YMFlow.Lib.Taylor.smM_eval _ _ _)).mul (YMFlow.Lib.Torus.smM_magPhase X _)) fun n => by
    funext α β
    exact hF u trivial n s s' α β

/-- **A product with `𝒟*`-like kernels commutes with the magnetic translations.** -/
theorem commMagnetic_mul {X : Lie N} {F : TKer N (Pt ℤ) (Pt ℤ)} {G : TKer N (Pt ℤ) (Link ℤ)}
    (hF : F.CommMagnetic X ptSites ptSites) (hGm : G.CommMagnetic X ptSites linkSites) (hG : EndSupp G) :
    (F.mul G).CommMagnetic X ptSites linkSites := by
  intro u _ n x e α β
  have hn : (n : ℕ) ≤ 2 := by omega
  have h1 : JEq (fun t => magPhase X t ((u 0 : ℝ) * ptSites.pos x 1) *
        (F.mul G).eval t (ptSites.shift u x) (linkSites.shift u e) * magPhase X t (-((u 0 : ℝ) * linkSites.pos e 1)))
      (fun t => magPhase X t ((u 0 : ℝ) * ptSites.pos x 1) *
        endSum F G t (ptSites.shift u x) (linkSites.shift u e) * magPhase X t (-((u 0 : ℝ) * linkSites.pos e 1))) :=
    ((JEq.refl (YMFlow.Lib.Torus.smM_magPhase X _)).mul (jEq_mul_endSum hG _ _).symm).mul (JEq.refl (YMFlow.Lib.Torus.smM_magPhase X _))
  have h2 : JEq (fun t => magPhase X t ((u 0 : ℝ) * ptSites.pos x 1) *
        endSum F G t (ptSites.shift u x) (linkSites.shift u e) * magPhase X t (-((u 0 : ℝ) * linkSites.pos e 1)))
      (fun t => (magPhase X t ((u 0 : ℝ) * ptSites.pos x 1) * F.eval t (ptSites.shift u x) (ptSites.shift u e.1) *
            magPhase X t (-((u 0 : ℝ) * ptSites.pos e.1 1))) *
          (magPhase X t ((u 0 : ℝ) * ptSites.pos e.1 1) * G.eval t (ptSites.shift u e.1) (linkSites.shift u e) *
            magPhase X t (-((u 0 : ℝ) * linkSites.pos e 1))) +
        (magPhase X t ((u 0 : ℝ) * ptSites.pos x 1) * F.eval t (ptSites.shift u x) (ptSites.shift u e.tgt) *
            magPhase X t (-((u 0 : ℝ) * ptSites.pos e.tgt 1))) *
          (magPhase X t ((u 0 : ℝ) * ptSites.pos e.tgt 1) * G.eval t (ptSites.shift u e.tgt) (linkSites.shift u e) *
            magPhase X t (-((u 0 : ℝ) * linkSites.pos e 1)))) := by
    refine JEq.of_eq h1.2.1 fun t => ?_
    rw [split_mag X F G t _ _ ((u 0 : ℝ) * ptSites.pos e.1 1) ((u 0 : ℝ) * ptSites.pos e.tgt 1), shift_tgt]
    rfl
  have h3 := ((jEq_magnetic hF u x e.1).mul (jEq_magnetic hGm u e.1 e)).add
    ((jEq_magnetic hF u x e.tgt).mul (jEq_magnetic hGm u e.tgt e))
  have h4 := ((h1.trans h2).trans h3).2.2 n hn
  rw [mul_eq_endSum hG n x e]
  exact congrFun (congrFun h4 α) β

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}
variable {S : Type}

theorem commColourX_mul {X : Lie N} {F : TKer N S (Pt ℤ)} {G : TKer N (Pt ℤ) (Link ℤ)} (hF : F.CommColourX X)
    (hGc : G.CommColourX X) (hG : EndSupp G) : (F.mul G).CommColourX X := by
  intro n s e
  have hn : (n : ℕ) ≤ 2 := by omega
  rw [mul_eq_endSum hG, ← YMFlow.Lib.Taylor.tcM_const_mul _ (smM_endSum F G s e) hn, ← YMFlow.Lib.Taylor.tcM_mul_const (smM_endSum F G s e) _ hn]
  congr 1
  funext t
  have h : Commute (endSum F G t s e) (adMat X) := by
    unfold endSum
    exact ((YMFlow.Lib.Torus.commute_eval hF t _ _).mul_left (YMFlow.Lib.Torus.commute_eval hGc t _ _)).add_left
      ((YMFlow.Lib.Torus.commute_eval hF t _ _).mul_left (YMFlow.Lib.Torus.commute_eval hGc t _ _))
  exact h.symm.eq

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open YMFlow
variable {N : ℕ}

theorem commColourX_adj (X : Lie N) : (Dker0 X).adj.CommColourX X := by
  rw [adj_Dker0]
  exact YMFlow.Lib.Torus.commColourX_ofFrame _ _ (fun y e => smM_FrD y e) (fun t y e => commute_FrD X t y e)

theorem commMagnetic_adj (X : Lie N) : (Dker0 X).adj.CommMagnetic X ptSites linkSites := by
  rw [adj_Dker0]
  exact YMFlow.Lib.Torus.commMagnetic_ofFrame YMFlow.Lib.Torus.shiftPos_pt YMFlow.Lib.Torus.shiftPos_link (fun y e => smM_FrD y e) (fun t y e => commute_FrD X t y e)
    (fun t u y e => FrD_shift t u y e)

end YMFlow.Lib.SUChart
