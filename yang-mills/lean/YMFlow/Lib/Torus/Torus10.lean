module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Laws
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneStep
public import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Laplace.Laplace01
public import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Misc.Misc21
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.SUChart.SUChart08
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor03
public import YMFlow.Lib.Taylor.Taylor05
public import YMFlow.Lib.Taylor.Taylor09
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Taylor.Taylor11
public import YMFlow.Lib.Taylor.Taylor13
public import YMFlow.Lib.Taylor.Taylor19
public import YMFlow.Lib.Taylor.Taylor20
public import YMFlow.Lib.Torus.Torus01
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Torus.Torus04
public import YMFlow.Lib.Torus.Torus06
public import YMFlow.Lib.Torus.Torus07
public import YMFlow.Lib.Torus.Torus08
public import YMFlow.Lib.Torus.Torus11

/-!
# YMFlow.Lib.Torus.Torus10

Library subject `Torus`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Vertices.Rho`
- `YMFlow.M2.Proofs.ScalingAll.SymJ`
- `YMFlow.M2.Proofs.Vertices.HessW`
- `YMFlow.M2.Proofs.Vertices.Cover`
- `YMFlow.M2.Proofs.Vertices.Y0`
- `YMFlow.M2.Proofs.ScalingAll.KAlg`
- `YMFlow.M2.Proofs.Vertices.PerBasic`
- `YMFlow.M2.Proofs.ScalingAll.KSym`
- `YMFlow.M2.Proofs.Vertices.PerInv`
- `YMFlow.M2.Proofs.GaussAverage.PartT`
- `YMFlow.M2.Proofs.Vertices.PerR1`
- `YMFlow.M2.Proofs.Vertices.PerR2`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}
variable {Lc Lf : ℕ+}

theorem taylorCoeff_gT_ray (K : Construction N ε) (f : Link (Torus Lc)) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (hA : ∀ e, inTreeT K.b e → A e = 0) :
    taylorCoeff 2 (fun u : ℝ => gT K f (u • Sum.elim (fun x : FreeT K.b Lf => A x.1) B)) =
      ‖B f - ∑ e, TbT K.params Lc Lf f e • A e‖ ^ 2 / 2 := by
  set V := Sum.elim (fun x : FreeT K.b Lf => A x.1) B with hV
  set c := ellT K f V with hc
  have hN : N ≠ 0 := by have := K.two_le_N; omega
  set T := Tbar K.b K.r K.R₀ K.ψ (extendZero (YMFlow.Lib.Taylor.XB K) c) ((0 : Pt ℤ), f.2) with hT
  let P : ℝ → Fin N → Fin N → ℂ := fun u s t => (expSU (u • B f) : Matrix (Fin N) (Fin N) ℂ) s t
  let Q : ℝ → Fin N → Fin N → ℂ := fun u => chartSU (K.q f.2) (YMFlow.Lib.Taylor.XB K) 1 (u • c)
  let φ : Fin N → Fin N → ℝ → ℂ := fun s t u => P u s t - Q u s t
  have hfun : (fun u : ℝ => gT K f (u • V)) = fun u => (2 * (N : ℝ))⁻¹ *
      ∑ s, ∑ t, ((φ s t u).re * (φ s t u).re + (φ s t u).im * (φ s t u).im) := by
    funext u
    rw [gT_eq, map_smul]
    unfold gt
    rw [YMFlow.Lib.Series.rho_mul_inv hN]
    congr 1
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    rfl
  have hQe : ∀ u : ℝ, expMul (extendZero (YMFlow.Lib.Taylor.XB K) (u • c)) (1 : Field ℤ (SU N)) =
      expField (u • extendZero (YMFlow.Lib.Taylor.XB K) c) := by
    intro u
    funext e
    simp [expMul, expField, YMFlow.Lib.Torus.extendZero_smul_Taylor]
  have hP : ∀ s t, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => P u s t) 0 := fun s t =>
    ((contDiff_apply_apply ℝ ℂ s t).comp (YMFlow.Lib.Taylor.contDiff_expEntries.comp (contDiff_id.smul contDiff_const))).contDiffAt
  have hQ : ∀ s t, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => Q u s t) 0 := by
    intro s t
    have hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chartSU (K.q f.2) (YMFlow.Lib.Taylor.XB K) 1) ((fun u : ℝ => u • c) 0) := by
      simpa using YMFlow.Lib.Taylor.contDiffAt_qchart K f.2
    have h1 := ContDiffAt.comp (g := chartSU (K.q f.2) (YMFlow.Lib.Taylor.XB K) 1) (f := fun u : ℝ => u • c) 0 hg
      (contDiff_id.smul contDiff_const).contDiffAt
    exact ContDiffAt.comp (g := fun M : Fin N → Fin N → ℂ => M s t) 0
      (contDiff_apply_apply ℝ ℂ s t).contDiffAt h1
  have hφ : ∀ s t, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ s t) 0 := fun s t => (hP s t).sub (hQ s t)
  have hre : ∀ s t, ContDiffAt ℝ 2 (fun u => (φ s t u).re) 0 := fun s t =>
    ((Complex.reCLM.contDiff.contDiffAt.comp 0 (hφ s t))).of_le (by exact_mod_cast YMFlow.Lib.Taylor.le_smooth 2)
  have him : ∀ s t, ContDiffAt ℝ 2 (fun u => (φ s t u).im) 0 := fun s t =>
    ((Complex.imCLM.contDiff.contDiffAt.comp 0 (hφ s t))).of_le (by exact_mod_cast YMFlow.Lib.Taylor.le_smooth 2)
  have hφd : ∀ s t, HasDerivAt (φ s t) ((B f).mat s t - T.mat s t) 0 := by
    intro s t
    have hq := K.q_deriv f.2 (extendZero (YMFlow.Lib.Taylor.XB K) c)
    have hQf : (fun u : ℝ => Q u) = fun u : ℝ => fun s u' : Fin N =>
        ((K.q f.2 (expField (u • extendZero (YMFlow.Lib.Taylor.XB K) c)) : SU N) : Matrix (Fin N) (Fin N) ℂ) s u' := by
      funext u
      show chartSU (K.q f.2) (YMFlow.Lib.Taylor.XB K) 1 (u • c) = _
      unfold chartSU
      rw [hQe]
    rw [← hQf] at hq
    have hq2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 hq s) t
    exact (hasDerivAt_expEntry (B f) s t).sub hq2
  have h0 : ∀ s t, φ s t 0 = 0 := by
    intro s t
    have hP0 : expSU ((0 : ℝ) • B f) = 1 := by rw [zero_smul]; exact YMFlow.Lib.SUChart.expSU_zero'
    have hQ0 : K.q f.2 (expMul (extendZero (YMFlow.Lib.Taylor.XB K) ((0 : ℝ) • c)) 1) = 1 := by
      rw [hQe, zero_smul]
      have : expField (0 : Field ℤ (Lie N)) = 1 := by
        funext e; simp [expField, YMFlow.Lib.SUChart.expSU_zero']
      rw [this]
      exact YMFlow.Lib.Misc.q_one K f.2
    show P 0 s t - chartSU (K.q f.2) (YMFlow.Lib.Taylor.XB K) 1 ((0 : ℝ) • c) s t = 0
    unfold chartSU
    simp only [P, hP0, hQ0, sub_self]
  have hsq : ∀ s t, taylorCoeff 2 (fun u => (φ s t u).re * (φ s t u).re + (φ s t u).im * (φ s t u).im) =
      ‖(B f - T).mat s t‖ ^ 2 := by
    intro s t
    rw [taylorCoeff_fun_add ((hre s t).mul (hre s t)) ((him s t).mul (him s t)),
      YMFlow.Lib.Taylor.taylorCoeff_two_sq _ (hre s t) (by simp [h0]), YMFlow.Lib.Taylor.taylorCoeff_two_sq _ (him s t) (by simp [h0])]
    have d1 : HasDerivAt (fun u => (φ s t u).re) ((B f).mat s t - T.mat s t).re 0 :=
      (Complex.reCLM.hasFDerivAt).comp_hasDerivAt (0 : ℝ) (hφd s t)
    have d2 : HasDerivAt (fun u => (φ s t u).im) ((B f).mat s t - T.mat s t).im 0 :=
      (Complex.imCLM.hasFDerivAt).comp_hasDerivAt (0 : ℝ) (hφd s t)
    rw [d1.deriv, d2.deriv, Complex.sq_norm, Complex.normSq_apply]
    show _ = ((B f).mat s t - T.mat s t).re * ((B f).mat s t - T.mat s t).re +
      ((B f).mat s t - T.mat s t).im * ((B f).mat s t - T.mat s t).im
    ring
  have hin : ∀ s, ContDiffAt ℝ 2 (fun u => ∑ t, ((φ s t u).re * (φ s t u).re + (φ s t u).im * (φ s t u).im)) 0 :=
    fun s => ContDiffAt.sum fun t _ => ((hre s t).mul (hre s t)).add ((him s t).mul (him s t))
  rw [hfun, YMFlow.Lib.Taylor.taylorCoeff_const_mul,
    taylorCoeff_fun_sum Finset.univ
      (f := fun s u => ∑ t, ((φ s t u).re * (φ s t u).re + (φ s t u).im * (φ s t u).im)) (fun s _ => hin s)]
  simp only [taylorCoeff_fun_sum Finset.univ
      (f := fun t u => ((φ _ t u).re * (φ _ t u).re + (φ _ t u).im * (φ _ t u).im))
      (fun t _ => ((hre _ t).mul (hre _ t)).add ((him _ t).mul (him _ t))), hsq]
  have hl := YMFlow.Lib.SUChart.lie_norm_sq (B f - T)
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [← Tbar_ellT K f A B hA, ← hT]
  rw [hl]
  field_simp

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open MeasureTheory Complex Matrix
open YMFlow

theorem symbolK_eq_tser (k : Kern) (q : Dir → ℝ) (i i' : Dir) :
    k.symbolK q i i' = tser (fun z => (k (0, i) (z, i') : ℂ)) q := by
  simp only [Kern.symbolK, Matrix.of_apply, exp_I_sum_eq_ewave, tser_apply]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem coverFormSummable_two (hD : DerivNorm.Stmt N) (W : LocalTerms N c Cj) (es : Fin 2 → Link ℤ) :
    CoverFormSummable W.a 2 es := by
  obtain ⟨C, _, hC⟩ := hD.1 2 one_le_two c W.c_pos
  refine (hC W.a W.dep (fun X U => (W.smooth X U).of_le (by exact_mod_cast YMFlow.Lib.Taylor.le_smooth 2)) ?_).1 es
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (W.summable 2)

theorem hessian_eq_coverForm (W : LocalTerms N c Cj) (e e' : Link ℤ)
    (hs : CoverFormSummable W.a 2 ![e, e']) (X Y : Lie N) :
    W.hessian e e' X Y = coverForm W.a 2 one_le_two ![e, e'] ![X, Y] := by
  rw [YMFlow.Lib.OneStep.coverForm_apply one_le_two hs]
  simp only [derivForm_shift (W.a _) _ (W.dep _) (W.smooth _)]
  unfold LocalTerms.hessian
  let S : Set (Pt ℤ × Finset (Link ℤ)) := {t | (e.1 - t.1, e.2) ∈ t.2 ∧ (e'.1 - t.1, e'.2) ∈ t.2}
  have hsupp : Function.support (fun t : Pt ℤ × Finset (Link ℤ) =>
      derivForm (W.a t.2) t.2 2 (fun i => (((![e, e'] : Fin 2 → Link ℤ) i).1 - t.1,
        ((![e, e'] : Fin 2 → Link ℤ) i).2)) ![X, Y]) ⊆ S := by
    intro t ht
    by_contra h
    apply ht
    have hex : ∃ i, (fun i => (((![e, e'] : Fin 2 → Link ℤ) i).1 - t.1,
        ((![e, e'] : Fin 2 → Link ℤ) i).2)) i ∉ t.2 := by
      by_cases h1 : (e.1 - t.1, e.2) ∈ t.2
      · exact ⟨1, fun h2 => h ⟨h1, by simpa using h2⟩⟩
      · exact ⟨0, by simpa using h1⟩
    show (derivForm (W.a t.2) t.2 2 _) ![X, Y] = 0
    rw [YMFlow.Lib.Laplace.derivForm_vanish _ _ _ hex]
    rfl
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  refine tsum_congr fun t => ?_
  obtain ⟨⟨x, X'⟩, h1, h2⟩ := t
  have hmem : ∀ i, (fun i => (((![e, e'] : Fin 2 → Link ℤ) i).1 - x,
      ((![e, e'] : Fin 2 → Link ℤ) i).2)) i ∈ X' := by
    intro i; fin_cases i
    · exact h1
    · exact h2
  unfold LocalTerms.hessTerm derivForm
  rw [dif_pos hmem, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem coverForm_two_eq (hD : DerivNorm.Stmt N) (W : LocalTerms N c Cj) (e e' : Link ℤ) (X Y : Lie N) :
    coverForm W.a 2 one_le_two ![e, e'] ![X, Y] = W.kernel e e' * inner ℝ X Y :=
  YMFlow.Lib.Resolvent.coverForm_scalar W (fun e e' X Y => (hessian_eq_coverForm W e e' (coverFormSummable_two hD W _) X Y).symm)
    (coverFormSummable_two hD W) e e' X Y

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal
open YMFlow
variable {N : ℕ} {L : ℕ+} {c : ℝ} {Cj : ℕ → ℝ}

/-- The fibres of `f ↦ τ_x ∘ f` are the lifts inside `X`. -/
def fibreLiftsIn (x : Pt (Torus L)) (X : Finset (Link ℤ)) {d : ℕ} (es : Fin d → Link (Torus L)) :
    {f : Fin d → X // (fun i => YMFlow.Lib.SUChart.tau L x (f i).1) = es} ≃ LiftsIn L x X es where
  toFun f i := ⟨f.1 i, congrFun f.2 i⟩
  invFun r := ⟨fun i => (r i).1, funext fun i => (r i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem derivX_AX_expand (G : Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ)) (x : Pt (Torus L))
    (A : Field (Torus L) (Lie N)) (d : ℕ) :
    derivX G X 1 d (fun _ => AX x X A) = ∑ es : Fin d → Link (Torus L), ∑ r : LiftsIn L x X es,
      derivForm G X d (fun i => (r i).1.1) (fun i => A (es i)) := by
  classical
  have hA : AX x X A = ∑ e : X, Pi.single e (AX x X A e) := (Finset.univ_sum_single _).symm
  rw [hA, ContinuousMultilinearMap.map_sum]
  let φ : (Fin d → X) → ℝ := fun f => derivX G X 1 d (fun i => Pi.single (f i) (AX x X A (f i)))
  let π : (Fin d → X) → (Fin d → Link (Torus L)) := fun f i => YMFlow.Lib.SUChart.tau L x (f i).1
  have h1 : ∑ f : Fin d → X, φ f = ∑ s : (Σ es, {f // π f = es}), φ s.2.1 :=
    (Fintype.sum_equiv (Equiv.sigmaFiberEquiv π) _ _ fun _ => rfl).symm
  rw [show (∑ r : Fin d → X, derivX G X 1 d (fun i => Pi.single (r i) (AX x X A (r i)))) =
    ∑ f, φ f from rfl, h1, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun es _ => ?_
  refine Fintype.sum_equiv (fibreLiftsIn x X es) _ _ fun f => ?_
  rw [derivForm_apply_sub]
  exact congrArg (derivX G X 1 d) (funext fun i =>
    congrArg (Pi.single (f.1 i)) (congrArg A (congrFun f.2 i)))

theorem card_liftsIn_le (x : Pt (Torus L)) (X : Finset (Link ℤ)) {d : ℕ}
    (es : Fin d → Link (Torus L)) : Fintype.card (LiftsIn L x X es) ≤ X.card ^ d := by
  rw [Fintype.card_pi]
  calc ∏ i, Fintype.card {f : X // YMFlow.Lib.SUChart.tau L x f.1 = es i} ≤ ∏ _i : Fin d, X.card :=
        Finset.prod_le_prod' fun i _ => (Fintype.card_subtype_le _).trans (by simp)
    _ = X.card ^ d := by simp

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2 Matrix
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ} {Lc Lf : ℕ+}

theorem energy_K (K : Construction N ε) (Kq : Kern) (A : Field (Torus Lf) (Lie N))
    (hA : ∀ e, inTreeT K.b e → A e = 0) :
    ∑ α : LieIdx N, (fun e : FreeT K.params.b Lf => inner ℝ (lieBasis N α) (A e.1)) ⬝ᵥ
        (KMat K.params Lf Kq *ᵥ fun e : FreeT K.params.b Lf => inner ℝ (lieBasis N α) (A e.1)) =
      ∑ e, ∑ e', perKern Lf Lf Kq e e' * inner ℝ (A e) (A e') := by
  simp only [dotProduct, Matrix.mulVec, KMat, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [(YMFlow.Lib.Gaussian.sum_free (b := K.b) _ fun e he => by simp [hA e he])]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm, (YMFlow.Lib.Gaussian.sum_free (b := K.b) _ fun e' he' => by simp [hA e' he'])]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [← YMFlow.Lib.Misc.parseval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

theorem energy_T (K : Construction N ε) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N))
    (hA : ∀ e, inTreeT K.b e → A e = 0) :
    ∑ α : LieIdx N,
      ((fun f => inner ℝ (lieBasis N α) (B f)) - TbMat K.params Lc Lf *ᵥ
          fun e : FreeT K.params.b Lf => inner ℝ (lieBasis N α) (A e.1)) ⬝ᵥ
        ((fun f => inner ℝ (lieBasis N α) (B f)) - TbMat K.params Lc Lf *ᵥ
          fun e : FreeT K.params.b Lf => inner ℝ (lieBasis N α) (A e.1)) =
      ∑ f, ‖B f - ∑ e, TbT K.params Lc Lf f e • A e‖ ^ 2 := by
  have h1 : ∀ α f, ((fun f => inner ℝ (lieBasis N α) (B f)) - TbMat K.params Lc Lf *ᵥ
      fun e : FreeT K.params.b Lf => inner ℝ (lieBasis N α) (A e.1)) f =
      inner ℝ (lieBasis N α) (B f - ∑ e, TbT K.params Lc Lf f e • A e) := by
    intro α f
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, TbMat, inner_sub_right, inner_sum, inner_smul_right]
    congr 1
    exact ((YMFlow.Lib.Gaussian.sum_free (b := K.b) (fun e => TbT K.params Lc Lf f e * inner ℝ (lieBasis N α) (A e)))
      fun e he => by rw [hA e he, inner_zero_right, mul_zero]).symm
  simp only [dotProduct, h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [YMFlow.Lib.Misc.parseval, real_inner_self_eq_norm_sq]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow

theorem colB_iff_rowB (A : Kern) (M : ℝ) : YMFlow.Lib.Series.ColB A M ↔ RowB A.transpose M := Iff.rfl

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus.RowB

open YMFlow

/-- The joint row family `(g, f) ↦ |A(e,g)| |B(g,f)|` is summable with sum at most `ab`. -/
theorem double {A B : Kern} {a b : ℝ} (hA : RowB A a) (hB : RowB B b) (e : Link ℤ) :
    Summable (fun p : Link ℤ × Link ℤ => |A e p.1| * |B p.1 p.2|) ∧
      ∑' p : Link ℤ × Link ℤ, |A e p.1| * |B p.1 p.2| ≤ a * b := by
  have hb := hB.nonneg
  have h0 : ∀ p : Link ℤ × Link ℤ, 0 ≤ |A e p.1| * |B p.1 p.2| :=
    fun p => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hrow : ∀ g, ∑' f, |A e g| * |B g f| ≤ |A e g| * b := fun g => by
    rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hB g).2 (abs_nonneg _)
  let F : Link ℤ × Link ℤ → ℝ := fun p => |A e p.1| * |B p.1 p.2|
  have hs : Summable F := by
    refine (summable_prod_of_nonneg (f := F) h0).2 ⟨fun g => ?_, ?_⟩
    · show Summable fun f : Link ℤ => |A e g| * |B g f|
      exact (hB g).1.mul_left _
    · refine Summable.of_nonneg_of_le (fun g => tsum_nonneg fun f => h0 (g, f)) (fun g => ?_)
        ((hA e).1.mul_right b)
      exact hrow g
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod]
  calc ∑' g, ∑' f, |A e g| * |B g f| ≤ ∑' g, |A e g| * b :=
        hs.prod.tsum_le_tsum hrow ((hA e).1.mul_right b)
    _ = (∑' g, |A e g|) * b := tsum_mul_right
    _ ≤ a * b := mul_le_mul_of_nonneg_right (hA e).2 hb

end YMFlow.Lib.Torus.RowB

namespace YMFlow.Lib.Torus

open YMFlow

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}

theorem inTree_add_dvd (b : ℕ) (e : Link ℤ) (w : Pt ℤ) (hw : ∀ k, (b : ℤ) ∣ w k) :
    inTree b (e.1 + w, e.2) ↔ inTree b e := by
  have h : ∀ k, (e.1 k + w k) % (b : ℤ) = e.1 k % b := fun k => by
    obtain ⟨m, hm⟩ := hw k
    rw [hm, Int.add_mul_emod_self_left]
  unfold inTree
  simp only [Pi.add_apply, h]

theorem inTree_iff_inTreeT {b : ℕ} {L : ℕ+} (hb : b ∣ (L : ℕ)) (e : Link ℤ) :
    inTree b e ↔ inTreeT b (projLink L e) := by
  unfold inTreeT liftLink
  have hd : ∀ k, (b : ℤ) ∣ (liftPt (projLink L e).1 - e.1) k := by
    intro k
    have h1 := dvd_of_projLink (L := L) (e := e) rfl k
    have h2 : (b : ℤ) ∣ ((L : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hb
    have := h2.trans h1
    rw [Pi.sub_apply, ← neg_sub]
    exact (dvd_neg).2 this
  have := inTree_add_dvd b e _ hd
  simp only [add_sub_cancel] at this
  exact this.symm

theorem taylorKernel_comp {Fi Co Fi' Co' : Type} [DecidableEq Fi] [DecidableEq Co] [DecidableEq Fi']
    [DecidableEq Co'] (σ : Fi ⊕ Co → Fi' ⊕ Co') (hσ : Function.Injective σ)
    (g : (Fi ⊕ Co → Lie N) → ℝ) (g' : (Fi' ⊕ Co' → Lie N) → ℝ) (hg : ∀ X, g' X = g (X ∘ σ)) {d : ℕ}
    (s : Fin d → MSlot Fi Co N) :
    taylorKernel g' d (fun i => (σ (s i).1, (s i).2)) = taylorKernel g d s := by
  unfold taylorKernel
  congr 2
  refine congrArg (fun F => iteratedFDeriv ℝ d F 0) (funext fun t => ?_)
  rw [hg]
  congr 1
  funext k
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, hσ.eq_iff]

/-- The shift of the mixed slots of `ℤ⁴` by the period `v`: fine links by `L_f v`, coarse links by `L_c v`. -/
def slotShift (b : ℕ) (Lc Lf : ℕ+) (hb : b ∣ (Lf : ℕ)) (v : Pt ℤ) : FineZ b ⊕ Link ℤ → FineZ b ⊕ Link ℤ
  | Sum.inl x => Sum.inl ⟨(x.1.1 + ((Lf : ℕ) : ℤ) • v, x.1.2), fun h => x.2 ((inTree_add_dvd b x.1 _ fun k => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (Int.natCast_dvd_natCast.2 hb).mul_right _).1 h)⟩
  | Sum.inr c => Sum.inr (c.1 + ((Lc : ℕ) : ℤ) • v, c.2)

theorem slotShift_injective (b : ℕ) (Lc Lf : ℕ+) (hb : b ∣ (Lf : ℕ)) (v : Pt ℤ) :
    Function.Injective (slotShift b Lc Lf hb v) := by
  intro p p' h
  rcases p with x | c <;> rcases p' with x' | c' <;> simp only [slotShift, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq] at h
  · congr 1
    apply Subtype.ext
    have h1 := congrArg (fun y : FineZ b => y.1) h
    simp only [Prod.mk.injEq, add_left_inj] at h1
    exact Prod.ext h1.1 h1.2
  · simp only [Prod.mk.injEq, add_left_inj] at h
    exact congrArg Sum.inr (Prod.ext h.1 h.2)

theorem slotShift_neg (b : ℕ) (Lc Lf : ℕ+) (hb : b ∣ (Lf : ℕ)) (v : Pt ℤ) (p : FineZ b ⊕ Link ℤ) :
    slotShift b Lc Lf hb (-v) (slotShift b Lc Lf hb v p) = p := by
  rcases p with x | c
  · simp only [slotShift]
    congr 1
    apply Subtype.ext
    simp
  · simp [slotShift]

/-- The fine links within distance `R₀ b` of `b f` and the coarse link `f`: a finite set containing `depZ K f`. -/
def nearZ (K : Construction N ε) (f : Link ℤ) : Finset (FineZ K.b ⊕ Link ℤ) :=
  ((Fintype.piFinset (fun k => Finset.Icc (coarseZ K.b f.1 k - (K.R₀ * K.b : ℕ))
      (coarseZ K.b f.1 k + (K.R₀ * K.b : ℕ))) ×ˢ (Finset.univ : Finset Dir)).subtype
      (fun e => ¬ inTree K.b e)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr f}

theorem mem_nearZ_of_depZ (K : Construction N ε) (f : Link ℤ) (k : FineZ K.b ⊕ Link ℤ)
    (hk : k ∈ YMFlow.Lib.Taylor.depZ K f) : k ∈ nearZ K f := by
  rcases hk with rfl | ⟨x, rfl, hx⟩
  · simp [nearZ]
  · simp only [nearZ, Finset.mem_union, Finset.mem_map, Finset.mem_subtype, Finset.mem_product,
      Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, and_true, Function.Embedding.coeFn_mk,
      Sum.inl.injEq, exists_eq_right, Finset.mem_singleton, reduceCtorEq, or_false]
    intro j
    have := YMFlow.Lib.Taylor.abs_le_of_pdist_zero hx j
    rw [Pi.sub_apply, abs_le] at this
    push_cast at this ⊢
    constructor <;> linarith [this.1, this.2]

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow Matrix

theorem symbol_smul (c : ℝ) (A : Kern) (q : Dir → ℝ) : (c • A).symbolK q = (c : ℂ) • A.symbolK q := by
  ext i i'
  simp only [symbolK_eq_tser, tser_apply, Matrix.smul_apply, smul_eq_mul, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ}

theorem perInv_shift_eq (b : ℕ) (Lc Lf : ℕ+) (hb : b ∣ (Lf : ℕ)) {d : ℕ} (v : Pt ℤ)
    (s s' : Fin d → MSlot (FineZ b) (Link ℤ) N)
    (h : ∀ k, (s' k).2 = (s k).2 ∧ Sum.map Subtype.val id (s' k).1 =
      Sum.map (fun x : FineZ b => (x.1.1 + (Lf : ℤ) • v, x.1.2)) (fun c : Link ℤ => (c.1 + (Lc : ℤ) • v, c.2))
        (s k).1) :
    s' = fun k => (slotShift b Lc Lf hb v (s k).1, (s k).2) := by
  funext k
  obtain ⟨h1, h2⟩ := h k
  refine Prod.ext ?_ h1
  rcases hs : (s k).1 with x | c <;> rcases hs' : (s' k).1 with x' | c' <;> rw [hs, hs'] at h2 <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, id] at h2
  · simp only [slotShift]
    exact congrArg Sum.inl (Subtype.ext h2)
  · simp only [slotShift]
    exact congrArg Sum.inr h2

/-- The fine links shifted by the period `v`. -/
def fineShift (b : ℕ) (Lc Lf : ℕ+) (hb : b ∣ (Lf : ℕ)) (v : Pt ℤ) : FineZ b ≃ FineZ b where
  toFun x := ((slotShift b Lc Lf hb v (Sum.inl x)).getLeft?).getD x
  invFun x := ((slotShift b Lc Lf hb (-v) (Sum.inl x)).getLeft?).getD x
  left_inv x := by
    apply Subtype.ext
    simp [slotShift]
  right_inv x := by
    apply Subtype.ext
    simp [slotShift]

/-- The coarse links shifted by the period `v`. -/
def coarseShift (Lc : ℕ+) (v : Pt ℤ) : Link ℤ ≃ Link ℤ where
  toFun c := (c.1 + ((Lc : ℕ) : ℤ) • v, c.2)
  invFun c := (c.1 - ((Lc : ℕ) : ℤ) • v, c.2)
  left_inv c := by simp
  right_inv c := by simp

theorem gZ_shift (K : Construction N ε) {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc) (v : Pt ℤ) (f : Link ℤ)
    (X : FineZ K.b ⊕ Link ℤ → Lie N) :
    gZ K (coarseShift Lc v f) X =
      gZ K f (X ∘ slotShift K.b Lc Lf ⟨Lc, hL⟩ v) := by
  unfold gZ
  congr 4
  funext e
  have hc : coarseZ K.b (coarseShift Lc v f).1 = coarseZ K.b f.1 + ((Lf : ℕ) : ℤ) • v := by
    funext k
    simp [coarseShift, coarseZ, hL]
    ring
  simp only [translate, expField, fineFieldZ, hc]
  have hdv : ∀ k, (K.b : ℤ) ∣ (((Lf : ℕ) : ℤ) • v) k := fun k => by
    simp only [Pi.smul_apply, smul_eq_mul, hL]
    push_cast
    exact (dvd_mul_right _ _).mul_right _
  by_cases h : inTree K.b (e.1 + coarseZ K.b f.1, e.2)
  · have h' : inTree K.b (e.1 + (coarseZ K.b f.1 + ((Lf : ℕ) : ℤ) • v), e.2) := by
      rw [← add_assoc]; exact (inTree_add_dvd K.b (e.1 + coarseZ K.b f.1, e.2) _ hdv).2 h
    rw [dif_pos h, dif_pos h']
  · have h' : ¬ inTree K.b (e.1 + (coarseZ K.b f.1 + ((Lf : ℕ) : ℤ) • v), e.2) := by
      rw [← add_assoc]; exact fun hh => h ((inTree_add_dvd K.b (e.1 + coarseZ K.b f.1, e.2) _ hdv).1 hh)
    rw [dif_neg h, dif_neg h']
    simp only [Function.comp_apply, slotShift, add_assoc]

theorem getLeft_slotShift (b : ℕ) (Lc Lf : ℕ+) (hb : b ∣ (Lf : ℕ)) (v : Pt ℤ) (p : FineZ b ⊕ Link ℤ)
    (h : p.isLeft = true) (h' : (slotShift b Lc Lf hb v p).isLeft = true) :
    (slotShift b Lc Lf hb v p).getLeft h' = fineShift b Lc Lf hb v (p.getLeft h) := by
  rcases p with x | c
  · rfl
  · simp at h

theorem isLeft_slotShift (b : ℕ) (Lc Lf : ℕ+) (hb : b ∣ (Lf : ℕ)) (v : Pt ℤ) (p : FineZ b ⊕ Link ℤ) :
    (slotShift b Lc Lf hb v p).isLeft = p.isLeft := by
  rcases p with x | c <;> rfl

theorem fineSlots_shift (b : ℕ) (Lc Lf : ℕ+) (hb : b ∣ (Lf : ℕ)) (v : Pt ℤ) {d : ℕ}
    (F : (Fin d → FineZ b × LieIdx N) → ℝ)
    (hF : ∀ (xs : Fin d → FineZ b) (α : Fin d → LieIdx N),
      F (fun i => (fineShift b Lc Lf hb v (xs i), α i)) = F (fun i => (xs i, α i)))
    (s : Fin d → MSlot (FineZ b) (Link ℤ) N) :
    fineSlots (Co := Link ℤ) F (fun i => (slotShift b Lc Lf hb v (s i).1, (s i).2)) =
      fineSlots (Co := Link ℤ) F s := by
  unfold fineSlots
  by_cases h : ∀ i, (s i).1.isLeft = true
  · have h' : ∀ i, (slotShift b Lc Lf hb v (s i).1).isLeft = true := fun i => by
      rw [isLeft_slotShift]; exact h i
    rw [dif_pos h', dif_pos h]
    simp only [getLeft_slotShift b Lc Lf hb v _ (h _) (h' _)]
    exact hF (fun i => (s i).1.getLeft (h i)) (fun i => (s i).2)
  · have h' : ¬ ∀ i, (slotShift b Lc Lf hb v (s i).1).isLeft = true := fun hh => h fun i => by
      rw [← isLeft_slotShift b Lc Lf hb v]; exact hh i
    rw [dif_neg h', dif_neg h]

theorem perInv_seedZ (K : Construction N ε) (H : HaarChart N) (q n : ℕ) (G : ℕ → (l : ℕ) → Form N l)
    {Lc Lf : ℕ+} (hD : HeatTorusDomain K q n G Lc Lf) (j d : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    YMFlow.M2.PerInv K.b Lc Lf (seedZ K H q G j d) := by
  have hL := hD.1
  have hb : K.b ∣ (Lf : ℕ) := ⟨Lc, hL⟩
  intro v s s' h
  rw [perInv_shift_eq K.b Lc Lf hb v s s' h]
  unfold seedZ heatSeed
  have e1 : ∑' f : Link ℤ, taylorKernel (gZ K f) d (fun k => (slotShift K.b Lc Lf hb v (s k).1, (s k).2)) =
      ∑' f : Link ℤ, taylorKernel (gZ K f) d s := by
    rw [← (coarseShift Lc v).tsum_eq]
    exact tsum_congr fun f => taylorKernel_comp _ (slotShift_injective K.b Lc Lf hb v) _ _
      (gZ_shift K hL v f) s
  have e2 : ∑' x : FineZ K.b, taylorKernel (fun X : FineZ K.b ⊕ Link ℤ → Lie N => logUpsilonNeg H (X (Sum.inl x)))
        d (fun k => (slotShift K.b Lc Lf hb v (s k).1, (s k).2)) =
      ∑' x : FineZ K.b, taylorKernel (fun X : FineZ K.b ⊕ Link ℤ → Lie N => logUpsilonNeg H (X (Sum.inl x)))
        d s := by
    rw [← (fineShift K.b Lc Lf hb v).tsum_eq]
    exact tsum_congr fun x => taylorKernel_comp _ (slotShift_injective K.b Lc Lf hb v)
      (fun X : FineZ K.b ⊕ Link ℤ → Lie N => logUpsilonNeg H (X (Sum.inl x))) _ (fun X => rfl) s
  rw [e1, e2]
  congr 1
  split_ifs with hc
  · congr 1
    refine fineSlots_shift K.b Lc Lf hb v _ (fun xs α => ?_) s
    have hP := (hD.2 ((j + 2 - d) / 2) hc.2.2.2 d hc.1 (by omega) (by omega)).1 v (fun i => (xs i).1)
    exact congrFun (congrArg DFunLike.coe hP) _
  · rfl

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory
open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem measurable_fieldOfCoord (L : ℕ+) :
    Measurable (fieldOfCoord (N := N) (L := L)) :=
  (continuous_pi fun e => continuous_finsetSum _ fun a _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (e, a)).continuous).smul continuous_const).measurable

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open YMFlow YMFlow.M2
variable {N : ℕ} {ε : ℝ} {Lc Lf : ℕ+}

/-- `Q` is a lift of the torus slot `P`. -/
def LiftOf (b : ℕ) (Lc Lf : ℕ+) (Q : FineZ b ⊕ Link ℤ) (P : FreeT b Lf ⊕ Link (Torus Lc)) : Prop :=
  Sum.map (fun x : FineZ b => projLink Lf x.1) (projLink Lc) Q = Sum.map Subtype.val id P

instance  instDecidableLiftOf (b : ℕ) (Lc Lf : ℕ+) (Q : FineZ b ⊕ Link ℤ) (P : FreeT b Lf ⊕ Link (Torus Lc)) :
    Decidable (LiftOf b Lc Lf Q P) := by
  unfold LiftOf; infer_instance

theorem mem_nearZ_ball (K : Construction N ε) (f : Link ℤ) (e : YMFlow.Lib.Taylor.XB K) (hg : ¬ inTree K.b (e.1.1 + coarseZ K.b f.1, e.1.2)) :
    (Sum.inl ⟨(e.1.1 + coarseZ K.b f.1, e.1.2), hg⟩ : FineZ K.b ⊕ Link ℤ) ∈ nearZ K f := by
  have he := e.2
  simp only [YMFlow.Lib.Taylor.XB, ballLinks, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc,
    Finset.mem_univ, and_true] at he
  simp only [nearZ, Finset.mem_union, Finset.mem_map, Finset.mem_subtype, Finset.mem_product,
    Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_univ, and_true, Function.Embedding.coeFn_mk,
    Sum.inl.injEq, exists_eq_right, Finset.mem_singleton, reduceCtorEq, or_false]
  intro k
  have := he k
  simp only [Pi.add_apply]
  push_cast at this ⊢
  constructor <;> linarith [this.1, this.2]

theorem vT_eq_sum (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) (fb : Link (Torus Lc))
    (P : FreeT K.b Lf ⊕ Link (Torus Lc)) (α : LieIdx N) :
    vT K fb (P, α) = ∑ Q ∈ (nearZ K (liftLink fb)).filter (fun Q => LiftOf K.b Lc Lf Q P),
      vZ K (liftLink fb) (Q, α) := by
  have hb : K.b ∣ (Lf : ℕ) := ⟨Lc, hL⟩
  unfold vT vZ pairT
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    funext e
    rw [Finset.sum_apply]
    simp only [ContinuousLinearMap.prod_apply, ellT_apply]
    show fineFieldT K.b _ _ = ∑ Q ∈ _, fineFieldZ K.b _ (e.1.1 + coarseZ K.b (liftPt fb.1), e.1.2)
    by_cases hg : inTree K.b (e.1.1 + coarseZ K.b (liftPt fb.1), e.1.2)
    · have hg' := (inTree_iff_inTreeT hb _).1 hg
      unfold fineFieldT fineFieldZ
      rw [dif_pos hg']
      simp only [dif_pos hg, Finset.sum_const_zero]
    · have hg' : ¬ inTreeT K.b (projLink Lf (e.1.1 + coarseZ K.b (liftPt fb.1), e.1.2)) :=
        fun h => hg ((inTree_iff_inTreeT hb _).2 h)
      unfold fineFieldT fineFieldZ
      rw [dif_neg hg']
      simp only [dif_neg hg, Pi.single_apply]
      rw [Finset.sum_ite_eq]
      have hmem : (Sum.inl ⟨(e.1.1 + coarseZ K.b (liftPt fb.1), e.1.2), hg⟩ : FineZ K.b ⊕ Link ℤ) ∈
          nearZ K (liftLink fb) := mem_nearZ_ball K (liftLink fb) e hg
      simp only [Finset.mem_filter]
      rcases P with x | c
      · simp only [LiftOf, Sum.map_inl, Sum.inl.injEq]
        by_cases hx : x.1 = projLink Lf (e.1.1 + coarseZ K.b (liftPt fb.1), e.1.2)
        · have : (⟨projLink Lf (e.1.1 + coarseZ K.b (liftPt fb.1), e.1.2), hg'⟩ : FreeT K.b Lf) = x :=
            Subtype.ext hx.symm
          rw [if_pos this, if_pos ⟨hmem, hx.symm⟩]
        · have : (⟨projLink Lf (e.1.1 + coarseZ K.b (liftPt fb.1), e.1.2), hg'⟩ : FreeT K.b Lf) ≠ x :=
            fun h => hx (congrArg Subtype.val h).symm
          rw [if_neg this, if_neg fun h => hx h.2.symm]
      · have h1 : ¬ ((Sum.inl ⟨projLink Lf (e.1.1 + coarseZ K.b (liftPt fb.1), e.1.2), hg'⟩ :
            FreeT K.b Lf ⊕ Link (Torus Lc)) = Sum.inr c) := Sum.inl_ne_inr
        have h2 : ¬ ((Sum.inl ⟨(e.1.1 + coarseZ K.b (liftPt fb.1), e.1.2), hg⟩ : FineZ K.b ⊕ Link ℤ) ∈
            nearZ K (liftLink fb) ∧ LiftOf K.b Lc Lf (Sum.inl ⟨(e.1.1 + coarseZ K.b (liftPt fb.1), e.1.2), hg⟩)
              (Sum.inr c)) := fun h => by
          have := h.2
          simp [LiftOf] at this
        rw [if_neg h1, if_neg h2]
  · rw [Prod.snd_sum]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, Pi.single_apply]
    rw [Finset.sum_ite_eq]
    have hmem : (Sum.inr (liftLink fb) : FineZ K.b ⊕ Link ℤ) ∈ nearZ K (liftLink fb) := by simp [nearZ]
    simp only [Finset.mem_filter, hmem, true_and, LiftOf, Sum.map_inr, projLink_liftLink]
    rcases P with x | c
    · simp
    · by_cases h : fb = c
      · subst h; simp
      · have h1 : ¬ (Sum.inr fb : FreeT K.b Lf ⊕ Link (Torus Lc)) = Sum.inr c := fun h' => h (Sum.inr.inj h')
        simp [h, h1]

open Classical in
/-- The lifts of the slot `s i` read by `g_{f'}`, `f'` the standard lift of `f̄`. -/
def liftSet (K : Construction N ε) (fb : Link (Torus Lc)) {d : ℕ}
    (s : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) (i : Fin d) :
    Finset (MSlot (FineZ K.b) (Link ℤ) N) :=
  ((nearZ K (liftLink fb)).filter (fun Q => LiftOf K.b Lc Lf Q (s i).1)).image (fun Q => (Q, (s i).2))

theorem taylorKernel_gT_sum (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) (fb : Link (Torus Lc)) {d : ℕ}
    (s : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) :
    taylorKernel (gT K fb) d s =
      ∑ r ∈ Fintype.piFinset (liftSet K fb s), taylorKernel (gZ K (liftLink fb)) d r := by
  classical
  rw [taylorKernel_gT]
  simp_rw [taylorKernel_gZ, ← Finset.mul_sum]
  congr 1
  have : (fun i => vT K fb (s i)) = fun i => ∑ r ∈ liftSet K fb s i, vZ K (liftLink fb) r := by
    funext i
    rw [liftSet, Finset.sum_image (fun Q _ Q' _ h => by simpa using congrArg Prod.fst h)]
    exact vT_eq_sum K hL fb (s i).1 (s i).2
  rw [this, ContinuousMultilinearMap.map_sum_finset]
  rfl

/-- The tuples of lifts of the torus slots (no slot fixed). -/
def FullLifts (b : ℕ) (Lc Lf : ℕ+) {d : ℕ} (s : Fin d → MSlot (FreeT b Lf) (Link (Torus Lc)) N) : Type :=
  {p : Fin d → MSlot (FineZ b) (Link ℤ) N // ∀ k, LiftOf b Lc Lf (p k).1 (s k).1 ∧ (p k).2 = (s k).2}

theorem taylorKernel_gZ_eq_zero_of_notMem (K : Construction N ε) (fb : Link (Torus Lc)) {d : ℕ}
    (s : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) (p : Fin d → MSlot (FineZ K.b) (Link ℤ) N)
    (hp : ∀ k, LiftOf K.b Lc Lf (p k).1 (s k).1 ∧ (p k).2 = (s k).2)
    (hn : p ∉ Fintype.piFinset (liftSet K fb s)) : taylorKernel (gZ K (liftLink fb)) d p = 0 := by
  classical
  refine YMFlow.Lib.Taylor.taylorKernel_eq_zero_of_dep _ (YMFlow.Lib.Taylor.depZ K (liftLink fb)) (fun X Y h => YMFlow.Lib.Taylor.gZ_dep K _ X Y h) p ?_
  by_contra hall
  push Not at hall
  apply hn
  rw [Fintype.mem_piFinset]
  intro i
  rw [liftSet, Finset.mem_image]
  exact ⟨(p i).1, Finset.mem_filter.2 ⟨mem_nearZ_of_depZ K _ _ (hall i), (hp i).1⟩,
    Prod.ext rfl (hp i).2.symm⟩

theorem tsum_fullLifts_gZ (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) (fb : Link (Torus Lc)) {d : ℕ}
    (s : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) :
    ∑' p : FullLifts K.b Lc Lf s, taylorKernel (gZ K (liftLink fb)) d p.1 = taylorKernel (gT K fb) d s := by
  classical
  rw [taylorKernel_gT_sum K hL fb s]
  have hFL : ∀ p : Fin d → MSlot (FineZ K.b) (Link ℤ) N,
      p ∈ {p | ∀ k, LiftOf K.b Lc Lf (p k).1 (s k).1 ∧ (p k).2 = (s k).2} →
      p ∉ Fintype.piFinset (liftSet K fb s) → taylorKernel (gZ K (liftLink fb)) d p = 0 := by
    intro p hp hn
    refine YMFlow.Lib.Taylor.taylorKernel_eq_zero_of_dep _ (YMFlow.Lib.Taylor.depZ K (liftLink fb)) (fun X Y h => YMFlow.Lib.Taylor.gZ_dep K _ X Y h) p ?_
    by_contra hall
    push Not at hall
    apply hn
    rw [Fintype.mem_piFinset]
    intro i
    rw [liftSet, Finset.mem_image]
    exact ⟨(p i).1, Finset.mem_filter.2 ⟨mem_nearZ_of_depZ K _ _ (hall i), (hp i).1⟩,
      Prod.ext rfl (hp i).2.symm⟩
  have hsub : ∀ p ∈ Fintype.piFinset (liftSet K fb s),
      p ∈ {p | ∀ k, LiftOf K.b Lc Lf (p k).1 (s k).1 ∧ (p k).2 = (s k).2} := by
    intro p hp k
    rw [Fintype.mem_piFinset] at hp
    have := hp k
    rw [liftSet, Finset.mem_image] at this
    obtain ⟨Q, hQ, hQp⟩ := this
    rw [← hQp]
    exact ⟨(Finset.mem_filter.1 hQ).2, rfl⟩
  change ∑' p : ({p | ∀ k, LiftOf K.b Lc Lf (p k).1 (s k).1 ∧ (p k).2 = (s k).2} :
    Set (Fin d → MSlot (FineZ K.b) (Link ℤ) N)), taylorKernel (gZ K (liftLink fb)) d p.1 = _
  rw [tsum_subtype, tsum_eq_sum (s := Fintype.piFinset (liftSet K fb s))]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Set.indicator_of_mem (hsub p hp)]
  · intro p hp
    by_cases h : p ∈ {p | ∀ k, LiftOf K.b Lc Lf (p k).1 (s k).1 ∧ (p k).2 = (s k).2}
    · rw [Set.indicator_of_mem h]; exact hFL p h hp
    · rw [Set.indicator_of_notMem h]

/-- The period of a coarse link: `f = f̄' + L_c v`. -/
def perVec (Lc : ℕ+) (f : Link ℤ) : Pt ℤ := fun k => (f.1 k - liftPt (projLink Lc f).1 k) / ((Lc : ℕ) : ℤ)

theorem perVec_spec (Lc : ℕ+) (f : Link ℤ) : coarseShift Lc (perVec Lc f) (liftLink (projLink Lc f)) = f := by
  obtain ⟨y, i⟩ := f
  simp only [coarseShift, Equiv.coe_fn_mk, liftLink, projLink, Prod.mk.injEq, and_true]
  funext k
  have h := dvd_of_projLink (L := Lc) (e := (y, i)) rfl k
  simp only [perVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, projLink] at h ⊢
  rw [Int.mul_ediv_cancel' h]
  ring

theorem perVec_coarseShift (Lc : ℕ+) (fb : Link (Torus Lc)) (w : Pt ℤ) :
    perVec Lc (coarseShift Lc w (liftLink fb)) = w := by
  funext k
  have hp : projLink Lc (coarseShift Lc w (liftLink fb)) = fb := by
    simp only [coarseShift, Equiv.coe_fn_mk, liftLink, projLink, YMFlow.Lib.Taylor.proj_add_smul]
    exact projLink_liftLink fb
  simp only [perVec, hp]
  simp only [coarseShift, Equiv.coe_fn_mk, liftLink, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_sub_cancel_left]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast Lc.ne_zero)

theorem projLink_coarseShift (Lc : ℕ+) (w : Pt ℤ) (c : Link ℤ) :
    projLink Lc (coarseShift Lc w c) = projLink Lc c := by
  simp only [coarseShift, Equiv.coe_fn_mk, projLink, YMFlow.Lib.Taylor.proj_add_smul]

theorem liftOf_slotShift (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) (v : Pt ℤ) (Q : FineZ K.b ⊕ Link ℤ)
    (P : FreeT K.b Lf ⊕ Link (Torus Lc)) :
    LiftOf K.b Lc Lf (slotShift K.b Lc Lf ⟨Lc, hL⟩ v Q) P ↔ LiftOf K.b Lc Lf Q P := by
  rcases Q with x | c
  · simp only [LiftOf, slotShift, Sum.map_inl, projLink, YMFlow.Lib.Taylor.proj_add_smul]
  · simp only [LiftOf, slotShift, Sum.map_inr, projLink, YMFlow.Lib.Taylor.proj_add_smul]

theorem slotShift_left_inj (b : ℕ) (Lc Lf : ℕ+) (hb : b ∣ (Lf : ℕ)) {v w : Pt ℤ} (Q : FineZ b ⊕ Link ℤ)
    (h : slotShift b Lc Lf hb v Q = slotShift b Lc Lf hb w Q) : v = w := by
  rcases Q with x | c
  · simp only [slotShift, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq, add_right_inj, and_true] at h
    exact smul_right_injective (Pt ℤ) (by exact_mod_cast Lf.ne_zero : ((Lf : ℕ) : ℤ) ≠ 0) h
  · simp only [slotShift, Sum.inr.injEq, Prod.mk.injEq, add_right_inj, and_true] at h
    exact smul_right_injective (Pt ℤ) (by exact_mod_cast Lc.ne_zero : ((Lc : ℕ) : ℤ) ≠ 0) h

/-- The regrouping map. -/
def psiMap (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ}
    (s : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) :
    YMFlow.M2.liftsT K.b Lc Lf s × Link ℤ → Link (Torus Lc) × FullLifts K.b Lc Lf s := fun q =>
  (projLink Lc q.2, ⟨fun k => (slotShift K.b Lc Lf ⟨Lc, hL⟩ (-perVec Lc q.2) (q.1.1 k).1, (q.1.1 k).2),
    fun k => ⟨(liftOf_slotShift K hL _ _ _).2 (congrArg Prod.fst (q.1.2.1 k)), congrArg Prod.snd (q.1.2.1 k)⟩⟩)

theorem slotShift_neg' (b : ℕ) (Lc Lf : ℕ+) (hb : b ∣ (Lf : ℕ)) (v : Pt ℤ) (p : FineZ b ⊕ Link ℤ) :
    slotShift b Lc Lf hb v (slotShift b Lc Lf hb (-v) p) = p := by
  have := slotShift_neg b Lc Lf hb (-v) p
  rwa [neg_neg] at this

theorem psiMap_injective (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ} (hd : 1 ≤ d)
    (s : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) : Function.Injective (psiMap K hL s) := by
  rintro ⟨s₁, f₁⟩ ⟨s₂, f₂⟩ h
  simp only [psiMap, Prod.mk.injEq] at h
  obtain ⟨hf, hs⟩ := h
  have hs' := congrArg Subtype.val hs
  have hk : ∀ k, slotShift K.b Lc Lf ⟨Lc, hL⟩ (-perVec Lc f₁) (s₁.1 k).1 =
      slotShift K.b Lc Lf ⟨Lc, hL⟩ (-perVec Lc f₂) (s₂.1 k).1 := fun k =>
    congrArg Prod.fst (congrFun hs' k)
  let k0 : Fin d := ⟨0, hd⟩
  have h0 : (s₁.1 k0).1 = (s₂.1 k0).1 := by
    have e1 := s₁.2.2 k0 rfl
    have e2 := s₂.2.2 k0 rfl
    rw [← e2] at e1
    exact Sum.map_injective.2 ⟨Subtype.val_injective, fun _ _ h => h⟩ e1
  have hv : perVec Lc f₁ = perVec Lc f₂ := by
    have := hk k0
    rw [h0] at this
    exact neg_injective (slotShift_left_inj K.b Lc Lf ⟨Lc, hL⟩ _ this)
  have hff : f₁ = f₂ := by
    rw [← perVec_spec Lc f₁, ← perVec_spec Lc f₂, hv, hf]
  subst hff
  refine Prod.ext (Subtype.ext (funext fun k => Prod.ext ?_ ?_)) rfl
  · have := congrArg (slotShift K.b Lc Lf ⟨Lc, hL⟩ (perVec Lc f₁)) (hk k)
    simpa only [slotShift_neg'] using this
  · exact (congrArg Prod.snd (s₁.2.1 k)).trans (congrArg Prod.snd (s₂.2.1 k)).symm

/-- The standard lift of a torus slot. -/
def stdLift (b : ℕ) (P : FreeT b Lf ⊕ Link (Torus Lc)) : FineZ b ⊕ Link ℤ :=
  Sum.map (fun x : FreeT b Lf => (⟨liftLink x.1, x.2⟩ : FineZ b)) liftLink P

theorem exists_shift_of_liftOf (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) (Q : FineZ K.b ⊕ Link ℤ)
    (P : FreeT K.b Lf ⊕ Link (Torus Lc)) (h : LiftOf K.b Lc Lf Q P) :
    ∃ u, Q = slotShift K.b Lc Lf ⟨Lc, hL⟩ u (stdLift K.b P) := by
  rcases Q with x' | c' <;> rcases P with x | c <;> simp only [LiftOf, Sum.map_inl, Sum.map_inr,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, id] at h
  · refine ⟨fun k => (x'.1.1 k - liftPt x.1.1 k) / ((Lf : ℕ) : ℤ), ?_⟩
    simp only [stdLift, Sum.map_inl, slotShift, Sum.inl.injEq]
    apply Subtype.ext
    obtain ⟨⟨y, i⟩, hy⟩ := x'
    have hd := dvd_of_projLink (L := Lf) (e := (y, i)) h
    have hi : i = x.1.2 := by rw [← h]; rfl
    simp only [liftLink, Prod.mk.injEq]
    refine ⟨?_, hi⟩
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Int.mul_ediv_cancel' (hd k)]
    ring
  · refine ⟨perVec Lc c', ?_⟩
    simp only [stdLift, Sum.map_inr, slotShift, Sum.inr.injEq]
    have := perVec_spec Lc c'
    rw [h] at this
    exact this.symm

theorem psiMap_surjective (K : Construction N ε) (hL : (Lf : ℕ) = K.b * Lc) {d : ℕ} (hd : 1 ≤ d)
    (s : Fin d → MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) : Function.Surjective (psiMap K hL s) := by
  rintro ⟨fb, p⟩
  let k0 : Fin d := ⟨0, hd⟩
  obtain ⟨u, hu⟩ := exists_shift_of_liftOf K hL _ _ (p.2 k0).1
  let s' : Fin d → MSlot (FineZ K.b) (Link ℤ) N := fun k =>
    (slotShift K.b Lc Lf ⟨Lc, hL⟩ (-u) (p.1 k).1, (p.1 k).2)
  have hs' : s' ∈ {s' : Fin d → MSlot (FineZ K.b) (Link ℤ) N |
      (∀ k, (Sum.map (fun x : FineZ K.b => projLink Lf x.1) (projLink Lc) (s' k).1, (s' k).2) =
        (Sum.map Subtype.val id (s k).1, (s k).2)) ∧
      ∀ k : Fin d, (k : ℕ) = 0 →
        Sum.map Subtype.val id (s' k).1 = Sum.map (fun x : FreeT K.b Lf => liftLink x.1) liftLink (s k).1} := by
    refine ⟨fun k => Prod.ext ((liftOf_slotShift K hL _ _ _).2 (p.2 k).1) (p.2 k).2, fun k hk => ?_⟩
    have hk' : k = k0 := Fin.ext hk
    subst hk'
    show Sum.map Subtype.val id (slotShift K.b Lc Lf ⟨Lc, hL⟩ (-u) (p.1 k0).1) = _
    rw [hu, slotShift_neg]
    rcases (s k0).1 with x | c <;> rfl
  refine ⟨(⟨s', hs'⟩, coarseShift Lc (-u) (liftLink fb)), ?_⟩
  simp only [psiMap, perVec_coarseShift, neg_neg, projLink_coarseShift, projLink_liftLink]
  refine Prod.ext rfl (Subtype.ext (funext fun k => Prod.ext ?_ rfl))
  exact slotShift_neg' K.b Lc Lf ⟨Lc, hL⟩ u (p.1 k).1

end YMFlow.Lib.Torus

namespace YMFlow.Lib.Torus

open scoped ENNReal
open YMFlow
variable {N : ℕ} {L : ℕ+} {c : ℝ} {Cj : ℕ → ℝ}

theorem summable_sum_liftsIn (W : LocalTerms N c Cj) {j : ℕ} (x : Pt (Torus L))
    (es : Fin (j + 1) → Link (Torus L)) (v : Fin (j + 1) → Lie N) :
    Summable fun X => ∑ r : LiftsIn L x X es, derivForm (W.a X) X (j + 1) (fun i => (r i).1.1) v := by
  refine Summable.of_norm_bounded
    ((YMFlow.Lib.Graphs.summable_card_weight W (j + 1) (j + 1)).mul_right (∏ i, ‖v i‖)) fun X => ?_
  have h1 : ∀ r : LiftsIn L x X es, ‖derivForm (W.a X) X (j + 1) (fun i => (r i).1.1) v‖ ≤
      (cNorm (W.a X) X (j + 1)).toReal * ∏ i, ‖v i‖ := fun r =>
    (ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_derivForm_le_w W X _)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => h1 r).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have h2 : (Fintype.card (LiftsIn L x X es) : ℝ) ≤ (X.card : ℝ) ^ (j + 1) := by
    exact_mod_cast card_liftsIn_le x X es
  have h3 : 0 ≤ (cNorm (W.a X) X (j + 1)).toReal * ∏ i, ‖v i‖ :=
    mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  calc _ ≤ (X.card : ℝ) ^ (j + 1) * ((cNorm (W.a X) X (j + 1)).toReal * ∏ i, ‖v i‖) :=
        mul_le_mul_of_nonneg_right h2 h3
    _ = _ := by ring

theorem norm_coverForm_le_tsum (W : LocalTerms N c Cj) {j : ℕ} {es : Fin (j + 1) → Link (Torus L)}
    (e₁ : Link ℤ) (fs : FibreLifts es) :
    ‖coverForm W.a (j + 1) (Nat.le_add_left 1 j) (fs.links e₁)‖ ≤
      ∑' t : Pt ℤ × Finset (Link ℤ), ‖derivForm (W.a t.2) t.2 (j + 1) (chl e₁ fs t.1)‖ := by
  have h3 := part_iii W e₁ fs
  unfold CoverFormSummable at h3
  unfold coverForm
  refine (cmm_norm_tsum_le _ h3).trans (le_of_eq ?_)
  exact tsum_congr fun t => by rw [cover_form]

theorem summable_coverForm_fibre (W : LocalTerms N c Cj) {j : ℕ} (es : Fin (j + 1) → Link (Torus L))
    (e₁ : Link ℤ) :
    Summable fun fs : FibreLifts es => ‖coverForm W.a (j + 1) (Nat.le_add_left 1 j) (fs.links e₁)‖ :=
  Summable.of_nonneg_of_le (fun _ => cmm_norm_nonneg _) (norm_coverForm_le_tsum W e₁)
    (summable_cover_norm W e₁).prod

/-- The lift sums of `Form.perT` of a cover form converge absolutely in norm. -/
theorem summable_perTerm_coverForm (W : LocalTerms N c Cj) {j : ℕ} (es : Fin (j + 1) → Link (Torus L)) :
    Summable fun w => ‖perTerm (coverForm W.a (j + 1) (Nat.le_add_left 1 j)) es w‖ :=
  (summable_perTerm_iff _ es).1 (summable_coverForm_fibre W es (liftLink (es 0)))

end YMFlow.Lib.Torus
