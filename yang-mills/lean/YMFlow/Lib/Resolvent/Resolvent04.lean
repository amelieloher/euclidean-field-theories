module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Group.Tannery
public import YMFlow.M1.Statements.Basics
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.Resolvent.Resolvent02

/-!
# YMFlow.Lib.Resolvent.Resolvent04

Library subject `Resolvent`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CritCoeff.Calc.BD`
- `YMFlow.M2.Proofs.CritField.Gen.Ker`
- `YMFlow.M2.Proofs.KmAll.Inv`
- `YMFlow.M1.Proofs.DerivNorm.Row`
- `YMFlow.M1.Proofs.KForm.Inv`
- `YMFlow.M1.Proofs.Sbar.Restrict`
- `YMFlow.M2.Proofs.CritCoeff.Ker.Log`
- `YMFlow.M2.Proofs.CritCoeff.Ker.Op`
- `YMFlow.M2.Proofs.CritField.Gen.KerOp`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Resolvent

open scoped Topology
open Filter

theorem bd_bilin {D E F G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {c : ℝ} (hB : ‖B‖ ≤ c) {M M' : ℕ → ℝ} {f : D → E} {g : D → F} {s : Set D} (hs : IsOpen s) (hf : BD M f s)
    (hg : BD M' g s) : BD (cB c M M') (fun x => B (f x) (g x)) s := by
  refine ⟨ContDiff.comp_contDiffOn (g := fun p : E × F => B p.1 p.2) B.isBoundedBilinearMap.contDiff
    (hf.smooth.prodMk hg.smooth), fun k x hx => ?_⟩
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear hf.smooth hg.smooth hs.uniqueDiffOn hx (n := k)
    (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen _ hs hx] at h
  refine h.trans (mul_le_mul hB (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_nonneg fun i _ => by positivity)
    ((norm_nonneg B).trans hB))
  rw [iteratedFDerivWithin_of_isOpen _ hs hx, iteratedFDerivWithin_of_isOpen _ hs hx]
  gcongr
  · exact (hf.bound i x hx).trans (le_abs_self _)
  · exact (hg.bound _ x hx).trans (le_abs_self _)

/-- The bounds of a solution of `Df(x) = Φ(f x, x)`: `cO n` bounds all the orders at most `n`. -/
def cO (MΦ : ℕ → ℝ) (R M0 : ℝ) : ℕ → ℝ
  | 0 => |M0|
  | n + 1 => cO MΦ R M0 n + n.factorial * mS MΦ n * (1 + cO MΦ R M0 n + max |R| 1) ^ n

theorem cO_nonneg (MΦ : ℕ → ℝ) (R M0 : ℝ) : ∀ n, 0 ≤ cO MΦ R M0 n
  | 0 => abs_nonneg _
  | n + 1 => by
    have h1 := cO_nonneg MΦ R M0 n
    have h2 := mS_nonneg MΦ n
    have h3 : 0 ≤ max |R| 1 := (abs_nonneg R).trans (le_max_left _ _)
    unfold cO
    positivity

/-- The bounds of an inverse. -/
def cI (κ R : ℝ) (M : ℕ → ℝ) : ℕ → ℝ :=
  cO (fun k => 1 * cB 1 (cB 1 (fun _ => max (κ + 1) 1) fun _ => max (κ + 1) 1) (cC (fun k => M (k + 1)) fun _ => max R 1) k) R κ

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝔏 : Type}
variable [DecidableEq 𝔏]

omit [DecidableEq 𝔏] in
/-- Evaluation at a link. -/
def ev (e : 𝔏) : lp (fun _ : 𝔏 => V) ∞ →L[ℝ] V := lp.evalCLM ℝ (fun _ : 𝔏 => V) ∞ e

/-- The field `X` at the link `e` and `0` elsewhere. -/
def sg (e : 𝔏) : V →L[ℝ] lp (fun _ : 𝔏 => V) ∞ := lp.singleContinuousLinearMap ℝ (fun _ : 𝔏 => V) ∞ e

omit [DecidableEq 𝔏] in
theorem ev_apply (e : 𝔏) (y : lp (fun _ : 𝔏 => V) ∞) : ev e y = y e := rfl

theorem sg_apply (e : 𝔏) (X : V) : sg e X = lp.single ∞ e X := rfl

theorem sg_apply_apply (e e' : 𝔏) (X : V) : (sg e X : lp (fun _ : 𝔏 => V) ∞) e' =
    if e' = e then X else 0 := by
  rw [sg_apply, lp.single_apply, Pi.single_apply]

/-- The entries of an operator. -/
def ent (A : lp (fun _ : 𝔏 => V) ∞ →L[ℝ] lp (fun _ : 𝔏 => V) ∞) (e e' : 𝔏) : V →L[ℝ] V :=
  (ev e).comp (A.comp (sg e'))

theorem ent_apply (A : lp (fun _ : 𝔏 => V) ∞ →L[ℝ] lp (fun _ : 𝔏 => V) ∞) (e e' : 𝔏) (X : V) :
    ent A e e' X = A (sg e' X) e := rfl

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝔏 : Type}

/-- `A` is represented by the kernel `a`, with row sums at most `S`. -/
structure Rep (A : lp (fun _ : 𝔏 => V) ∞ →L[ℝ] lp (fun _ : 𝔏 => V) ∞)
    (a : 𝔏 → 𝔏 → V →L[ℝ] V) (S : ℝ) : Prop where
  summ : ∀ e, Summable fun e' => ‖a e e'‖
  rows : ∀ e, ∑' e', ‖a e e'‖ ≤ S
  apply : ∀ y e, A y e = ∑' e', a e e' (y e')

theorem tsum_single_eq [DecidableEq 𝔏] {a : 𝔏 → V →L[ℝ] V} (e₀ : 𝔏) (X : V) :
    ∑' e', a e' ((sg e₀ X : lp (fun _ : 𝔏 => V) ∞) e') = a e₀ X := by
  rw [tsum_eq_single e₀ fun e' h => by rw [sg_apply_apply, if_neg h, map_zero]]
  rw [sg_apply_apply, if_pos rfl]

/-- Double sums of products of nonnegative reals with bounded rows. -/
theorem double_sum {f : 𝔏 → ℝ} {g : 𝔏 → 𝔏 → ℝ} {S' : ℝ} (hf0 : ∀ e, 0 ≤ f e)
    (hg0 : ∀ e e', 0 ≤ g e e') (hf : Summable f) (hg : ∀ e, Summable (g e))
    (hgS : ∀ e, ∑' e', g e e' ≤ S') :
    Summable (Function.uncurry fun e e' => f e * g e e') ∧
    Summable (fun e'' => ∑' e', f e' * g e' e'') ∧
    ∑' e'', ∑' e', f e' * g e' e'' ≤ (∑' e, f e) * S' := by
  set F : 𝔏 → 𝔏 → ℝ := fun e e' => f e * g e e' with hFdef
  have h0 : 0 ≤ Function.uncurry F := fun p => mul_nonneg (hf0 p.1) (hg0 p.1 p.2)
  have hrow : ∀ e, ∑' e', F e e' ≤ f e * S' := fun e => by
    rw [hFdef]
    simp only
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hgS e) (hf0 e)
  have hp : Summable (Function.uncurry F) := by
    refine (summable_prod_of_nonneg h0).2 ⟨fun e => (hg e).mul_left (f e), ?_⟩
    exact Summable.of_nonneg_of_le (fun e => tsum_nonneg fun e' => h0 (e, e')) hrow
      (hf.mul_right S')
  have hc : ∑' e'', ∑' e', F e' e'' = ∑' e', ∑' e'', F e' e'' := hp.tsum_comm
  refine ⟨hp, hp.prod_symm.prod, ?_⟩
  show ∑' e'', ∑' e', F e' e'' ≤ _
  rw [hc]
  calc ∑' e', ∑' e'', F e' e'' ≤ ∑' e', f e' * S' :=
        Summable.tsum_le_tsum hrow hp.prod (hf.mul_right S')
    _ = (∑' e, f e) * S' := tsum_mul_right

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.Rep

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝔏 : Type}
variable {A B : lp (fun _ : 𝔏 => V) ∞ →L[ℝ] lp (fun _ : 𝔏 => V) ∞} {a b : 𝔏 → 𝔏 → V →L[ℝ] V}
  {S S' : ℝ}

theorem ent_eq [DecidableEq 𝔏] (h : Rep A a S) : ent A = a := by
  funext e e'
  ext X
  rw [ent_apply, h.apply, tsum_single_eq]

theorem summable_apply (h : Rep A a S) (y : lp (fun _ : 𝔏 => V) ∞) (e : 𝔏) :
    Summable fun e' => ‖a e e' (y e')‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun e' => ((a e e').le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm ENNReal.top_ne_zero y e') (norm_nonneg _)))
    ((h.summ e).mul_right ‖y‖)

theorem norm_apply_le (h : Rep A a S) (y : lp (fun _ : 𝔏 => V) ∞) (e : 𝔏) :
    ‖A y e‖ ≤ S * ‖y‖ := by
  rw [h.apply]
  refine (norm_tsum_le_tsum_norm (h.summable_apply y e)).trans ?_
  calc ∑' e', ‖a e e' (y e')‖ ≤ ∑' e', ‖a e e'‖ * ‖y‖ :=
        (h.summable_apply y e).tsum_le_tsum (fun e' => ((a e e').le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero y e')
            (norm_nonneg _))) ((h.summ e).mul_right _)
    _ = (∑' e', ‖a e e'‖) * ‖y‖ := tsum_mul_right
    _ ≤ S * ‖y‖ := mul_le_mul_of_nonneg_right (h.rows e) (norm_nonneg _)

theorem norm_ent_le (h : Rep A a S) (e e' : 𝔏) : ‖a e e'‖ ≤ S :=
  ((h.summ e).le_tsum e' fun _ _ => norm_nonneg _).trans (h.rows e)

end YMFlow.Lib.Resolvent.Rep

namespace YMFlow.Lib.Resolvent.Rep

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝔏 : Type}
variable {A B : lp (fun _ : 𝔏 => V) ∞ →L[ℝ] lp (fun _ : 𝔏 => V) ∞} {a b : 𝔏 → 𝔏 → V →L[ℝ] V}
  {S S' : ℝ}
variable [CompleteSpace V]

theorem summable_apply' (h : Rep A a S) (y : lp (fun _ : 𝔏 => V) ∞) (e : 𝔏) :
    Summable fun e' => a e e' (y e') :=
  (h.summable_apply y e).of_norm

/-- **Products** are represented by the product kernels. -/
theorem comp (hA : Rep A a S) (hB : Rep B b S') (hS' : 0 ≤ S') :
    Rep (A.comp B) (fun e e'' => ∑' e', (a e e').comp (b e' e'')) (S * S') := by
  have hD := fun e => double_sum (f := fun e' => ‖a e e'‖) (g := fun e' e'' => ‖b e' e''‖)
    (fun _ => norm_nonneg _) (fun _ _ => norm_nonneg _) (hA.summ e) hB.summ hB.rows
  have hcol : ∀ e e'', Summable fun e' => ‖a e e'‖ * ‖b e' e''‖ := fun e e'' =>
    (hD e).1.prod_symm.prod_factor e''
  have hsc : ∀ e e'', Summable fun e' => ‖(a e e').comp (b e' e'')‖ := fun e e'' =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun e' => (a e e').opNorm_comp_le _)
      (hcol e e'')
  have hn : ∀ e e'', ‖∑' e', (a e e').comp (b e' e'')‖ ≤ ∑' e', ‖a e e'‖ * ‖b e' e''‖ :=
    fun e e'' => (norm_tsum_le_tsum_norm (hsc e e'')).trans (Summable.tsum_le_tsum
      (fun e' => (a e e').opNorm_comp_le _) (hsc e e'') (hcol e e''))
  have hs : ∀ e, Summable fun e'' => ‖∑' e', (a e e').comp (b e' e'')‖ := fun e =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hn e) (hD e).2.1
  refine ⟨hs, fun e => ((hs e).tsum_le_tsum (hn e) (hD e).2.1).trans
    ((hD e).2.2.trans (mul_le_mul_of_nonneg_right (hA.rows e) hS')), fun y e => ?_⟩
  rw [ContinuousLinearMap.comp_apply, hA.apply]
  simp_rw [hB.apply]
  set F : 𝔏 → 𝔏 → V := fun e' e'' => a e e' (b e' e'' (y e'')) with hFdef
  have hF : Summable fun p : 𝔏 × 𝔏 => ‖Function.uncurry F p‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      ((hD e).1.mul_right ‖y‖)
    show ‖a e p.1 (b p.1 p.2 (y p.2))‖ ≤ ‖a e p.1‖ * ‖b p.1 p.2‖ * ‖y‖
    calc ‖a e p.1 (b p.1 p.2 (y p.2))‖ ≤ ‖a e p.1‖ * ‖b p.1 p.2 (y p.2)‖ := (a e p.1).le_opNorm _
      _ ≤ ‖a e p.1‖ * (‖b p.1 p.2‖ * ‖y‖) := mul_le_mul_of_nonneg_left
          (((b p.1 p.2).le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (lp.norm_apply_le_norm ENNReal.top_ne_zero y p.2) (norm_nonneg _))) (norm_nonneg _)
      _ = ‖a e p.1‖ * ‖b p.1 p.2‖ * ‖y‖ := by ring
  have h1 : ∀ e', a e e' (∑' e'', b e' e'' (y e'')) = ∑' e'', F e' e'' :=
    fun e' => (a e e').map_tsum (hB.summable_apply' y e')
  simp_rw [h1]
  rw [← hF.of_norm.tsum_comm]
  refine tsum_congr fun e'' => ?_
  have := (ContinuousLinearMap.apply ℝ V (y e'')).map_tsum (Summable.of_norm (hsc e e''))
  simp only [ContinuousLinearMap.apply_apply] at this
  rw [this]
  rfl

end YMFlow.Lib.Resolvent.Rep

namespace YMFlow.Lib.Resolvent

open YMFlow MeasureTheory Complex

theorem integrableOn_kbox_of_continuous {f : (Dir → ℝ) → ℂ} (hf : Continuous f) :
    IntegrableOn f kbox :=
  hf.continuousOn.integrableOn_compact isCompact_Icc

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal NNReal
variable {N : ℕ}

/-- The term `(x, X)` of `coverForm` at `es`, its norm in `ℝ≥0∞`. -/
def fterm (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (l : ℕ) (t : Pt ℤ × Finset (Link ℤ))
    (es : Fin l → Link ℤ) : ℝ≥0∞ :=
  (‖derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es‖₊ : ℝ≥0∞)

theorem fterm_eq_zero (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (l : ℕ)
    (t : Pt ℤ × Finset (Link ℤ)) (es : Fin l → Link ℤ) (h : ¬ ∀ i, es i ∈ shiftLinks t.1 t.2) :
    fterm a l t es = 0 := by
  simp only [fterm, derivForm, h, dite_false]
  have h0 : ‖(0 : ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)‖₊ = 0 :=
    NNReal.eq (by exact ContinuousMultilinearMap.opNorm_zero)
  simp [h0]

/-- The constant of (1). -/
def const (ν : ℝ) (l : ℕ) : ℝ :=
  64 ^ (l + 1) * (4 * (l + 1)).factorial * Real.exp (ν / 2) / (ν / 2) ^ (4 * (l + 1))

theorem const_pos {ν : ℝ} (hν : 0 < ν) (l : ℕ) : 0 < const ν l := by
  unfold const
  positivity

theorem pointwise_le {ν : ℝ} (hν : 0 < ν) (l : ℕ) (X : Finset (Link ℤ)) (c : ℝ≥0∞) :
    (X.card : ℝ≥0∞) * ((X.card : ℝ≥0∞) ^ l *
        (ENNReal.ofReal (Real.exp (ν / 2 * dOrigin X)) * c)) ≤
      ENNReal.ofReal (const ν l) * (ENNReal.ofReal (Real.exp (ν * dOrigin X)) * c) := by
  have h1 := YMFlow.Lib.Graphs.card_pow_le_exp (half_pos hν) (l + 1) X
  have h2 : (X.card : ℝ) ^ (l + 1) * Real.exp (ν / 2 * dOrigin X) ≤
      const ν l * Real.exp (ν * dOrigin X) := by
    have h3 : Real.exp (ν * dOrigin X) = Real.exp (ν / 2 * dOrigin X) * Real.exp (ν / 2 * dOrigin X) := by
      rw [← Real.exp_add]; ring_nf
    rw [h3, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h4 := ENNReal.ofReal_le_ofReal h2
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by unfold const; positivity),
    ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at h4
  calc _ = (X.card : ℝ≥0∞) ^ (l + 1) * ENNReal.ofReal (Real.exp (ν / 2 * dOrigin X)) * c := by
        ring
    _ ≤ ENNReal.ofReal (const ν l) * ENNReal.ofReal (Real.exp (ν * dOrigin X)) * c :=
        mul_le_mul_left h4 _
    _ = _ := by ring

theorem norm_le_kEuc (k : Dir → ℝ) : ‖k‖ ≤ kEuc k := by
  refine (pi_norm_le_iff_of_nonneg (show 0 ≤ kEuc k from Real.sqrt_nonneg _)).2 fun a => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun a => k a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {R : Type} [DecidableEq R]

/-- The restriction of a field on `Y` to a subset `X`. -/
def restrictL {X Y : Finset (Link R)} (h : X ⊆ Y) : (Y → Lie N) →L[ℝ] (X → Lie N) :=
  ContinuousLinearMap.pi fun e : X => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Lie N) ⟨e.1, h e.2⟩

omit [DecidableEq R] in
theorem restrictL_apply {X Y : Finset (Link R)} (h : X ⊆ Y) (a : Y → Lie N) (e : X) :
    restrictL h a e = a ⟨e.1, h e.2⟩ := rfl

theorem chart_restrict {f : Field R (SU N) → ℝ} {X Y : Finset (Link R)} (h : X ⊆ Y)
    (hf : DependsOn f (X : Set (Link R))) (U : Field R (SU N)) :
    chart f Y U = chart f X U ∘ restrictL h := by
  funext a
  unfold chart
  simp only [Function.comp_apply]
  apply hf
  intro e he
  have he' : e ∈ X := he
  simp only [expMul, extendZero, he', dif_pos, h he', restrictL_apply]

theorem isCk_restrict {f : Field R (SU N) → ℝ} {X Y : Finset (Link R)} {k : WithTop ℕ∞} (h : X ⊆ Y)
    (hf : DependsOn f (X : Set (Link R))) (hk : IsCk k f X) : IsCk k f Y := by
  intro U
  rw [chart_restrict h hf U]
  refine ContDiffAt.comp (0 : Y → Lie N) (g := chart f X U) ?_ (restrictL h).contDiff.contDiffAt
  rw [map_zero]
  exact hk U

theorem derivX_restrict {f : Field R (SU N) → ℝ} {X Y : Finset (Link R)} (h : X ⊆ Y)
    (hf : DependsOn f (X : Set (Link R))) (U : Field R (SU N)) (i : ℕ)
    (hk : ContDiffAt ℝ i (chart f X U) 0) (At : Fin i → (Y → Lie N)) :
    derivX f Y U i At = derivX f X U i (fun l => restrictL h (At l)) := by
  obtain ⟨u, hu, hcd⟩ := hk.contDiffOn (m := i) le_rfl (by simp)
  obtain ⟨s, hsu, hs, h0⟩ := mem_nhds_iff.1 hu
  have hcd' : ContDiffOn ℝ i (chart f X U) s := hcd.mono hsu
  have h1 : (restrictL h) ⁻¹' s ∈ (nhds (0 : Y → Lie N)) := by
    refine (restrictL h).continuous.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact hs.mem_nhds h0
  have hopen : IsOpen ((restrictL h) ⁻¹' s) := hs.preimage (restrictL h).continuous
  have h2 := (restrictL h).iteratedFDerivWithin_comp_right hcd' hs.uniqueDiffOn
    hopen.uniqueDiffOn (x := (0 : Y → Lie N)) (by rw [map_zero]; exact h0) le_rfl
  have h3 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := chart f X U ∘ restrictL h) i hopen
  have h4 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := chart f X U) i hs
  unfold derivX
  rw [chart_restrict h hf U, ← h3 (by rw [Set.mem_preimage, map_zero]; exact h0), h2,
    map_zero, h4 h0]
  rfl

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped Topology
open Filter
variable {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [CompleteSpace 𝔄]

/-- The contour integral. -/
def logI (e : 𝔄 →L[ℂ] ℂ) (A : 𝔄) (c r : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C((c : ℂ), r), Complex.log z * e (resolvent A z)

theorem diff_integrand (e : 𝔄 →L[ℂ] ℂ) (A : 𝔄) :
    DifferentiableOn ℂ (fun z => Complex.log z * e (resolvent A z)) (resolventSet ℂ A ∩ {z | 0 < z.re}) := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  refine (Complex.differentiableAt_log (Or.inl hz.2)).mul ?_
  exact e.differentiableAt.comp z (spectrum.hasDerivAt_resolvent_const_left hz.1).differentiableAt

theorem open_dom (A : 𝔄) : IsOpen (resolventSet ℂ A ∩ {z | 0 < z.re}) :=
  (spectrum.isOpen_resolventSet A).inter (isOpen_lt continuous_const Complex.continuous_re)

theorem re_pos_of_sphere {c r : ℝ} (hrc : r < c) {z : ℂ} (hz : z ∈ Metric.sphere (c : ℂ) r) : 0 < z.re := by
  have h1 : ‖z - c‖ = r := by rwa [← dist_eq_norm]
  have h2 := (Complex.abs_re_le_norm (z - c)).trans h1.le
  rw [Complex.sub_re, Complex.ofReal_re] at h2
  linarith [neg_abs_le (z.re - c)]

theorem cont_integrand (e : 𝔄 →L[ℂ] ℂ) {A : 𝔄} {c r : ℝ} (hrc : r < c)
    (hA : ∀ z ∈ Metric.sphere (c : ℂ) r, z ∈ resolventSet ℂ A) :
    ContinuousOn (fun z => Complex.log z * e (resolvent A z)) (Metric.sphere (c : ℂ) r) :=
  (diff_integrand e A).continuousOn.mono fun z hz => ⟨hA z hz, re_pos_of_sphere hrc hz⟩

theorem norm_logI_sub_le (e : 𝔄 →L[ℂ] ℂ) {A A' : 𝔄} {c r Cl B : ℝ} (hr : 0 < r) (hrc : r < c)
    (hA : ∀ z ∈ Metric.sphere (c : ℂ) r, z ∈ resolventSet ℂ A)
    (hA' : ∀ z ∈ Metric.sphere (c : ℂ) r, z ∈ resolventSet ℂ A')
    (hCl : ∀ z ∈ Metric.sphere (c : ℂ) r, ‖Complex.log z‖ ≤ Cl)
    (hB : ∀ z ∈ Metric.sphere (c : ℂ) r, ‖e (resolvent A z) - e (resolvent A' z)‖ ≤ B) :
    ‖logI e A c r - logI e A' c r‖ ≤ r * (Cl * B) := by
  unfold logI
  rw [← mul_sub, ← circleIntegral.integral_sub ((cont_integrand e hrc hA).circleIntegrable hr.le)
    ((cont_integrand e hrc hA').circleIntegrable hr.le), ← smul_eq_mul]
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le fun z hz => ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (hCl z hz) (hB z hz) (norm_nonneg _) ((norm_nonneg _).trans (hCl z hz))

omit [CompleteSpace 𝔄] in
theorem norm_logI_le (e : 𝔄 →L[ℂ] ℂ) {A : 𝔄} {c r Cl B : ℝ} (hr : 0 < r)
    (hCl : ∀ z ∈ Metric.sphere (c : ℂ) r, ‖Complex.log z‖ ≤ Cl)
    (hB : ∀ z ∈ Metric.sphere (c : ℂ) r, ‖e (resolvent A z)‖ ≤ B) : ‖logI e A c r‖ ≤ r * (Cl * B) := by
  unfold logI
  rw [← smul_eq_mul]
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le fun z hz => ?_
  rw [norm_mul]
  exact mul_le_mul (hCl z hz) (hB z hz) (norm_nonneg _) ((norm_nonneg _).trans (hCl z hz))

theorem exists_log_bound {c r : ℝ} (hrc : r < c) : ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ z ∈ Metric.sphere (c : ℂ) r, ‖Complex.log z‖ ≤ Cl := by
  have hc : ContinuousOn Complex.log (Metric.sphere (c : ℂ) r) := fun z hz =>
    (Complex.differentiableAt_log (Or.inl (re_pos_of_sphere hrc hz))).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (c : ℂ) r).exists_bound_of_continuousOn hc
  exact ⟨max C 0, le_max_right _ _, fun z hz => (hC z hz).trans (le_max_left _ _)⟩

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped Topology
open Filter

theorem bd_const {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : F) (s : Set E) : BD (fun _ => ‖a‖) (fun _ : E => a) s := by
  refine ⟨contDiffOn_const, fun k x _ => ?_⟩
  match k with
  | 0 => rw [norm_iteratedFDeriv_zero]
  | k + 1 => rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; exact norm_nonneg _

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.BD

open scoped Topology
open Filter

theorem add {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M M' : ℕ → ℝ} {f g : E → F} {s : Set E} (hf : BD M f s) (hg : BD M' g s) (hs : IsOpen s) :
    BD (fun k => M k + M' k) (fun x => f x + g x) s := by
  refine ⟨hf.smooth.add hg.smooth, fun k x hx => ?_⟩
  change ‖iteratedFDeriv ℝ k (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.contDiffAt hs hx k) (hg.contDiffAt hs hx k)]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound k x hx) (hg.bound k x hx))

end YMFlow.Lib.Resolvent.BD

namespace YMFlow.Lib.Resolvent

open scoped Topology
open Filter
variable {𝔄 : Type} [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] [CompleteSpace 𝔄] [NormOneClass 𝔄]

/-- The constant functions on the circle. -/
def cstL (c r : ℝ) : 𝔄 →L[ℝ] C(Metric.sphere (c : ℂ) r, 𝔄) :=
  LinearMap.mkContinuous { toFun := fun A => ContinuousMap.const _ A, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 fun A => by
      rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun _ => le_rfl

/-- `z ↦ z 1` on the circle. -/
def idS (𝔄 : Type) [NormedRing 𝔄] [NormedAlgebra ℂ 𝔄] (c r : ℝ) : C(Metric.sphere (c : ℂ) r, 𝔄) :=
  ⟨fun z => algebraMap ℂ 𝔄 z, (continuous_algebraMap ℂ 𝔄).comp continuous_subtype_val⟩

omit [CompleteSpace 𝔄] in
theorem norm_idS_le {c r : ℝ} : ‖idS 𝔄 c r‖ ≤ |c| + |r| := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun z => ?_
  change ‖algebraMap ℂ 𝔄 z‖ ≤ _
  rw [norm_algebraMap']
  have h1 : ‖(z : ℂ) - c‖ = r := by rw [← dist_eq_norm]; exact z.2
  calc ‖(z : ℂ)‖ = ‖(c : ℂ) + (z - c)‖ := by congr 1; ring
    _ ≤ ‖(c : ℂ)‖ + ‖(z : ℂ) - c‖ := norm_add_le _ _
    _ ≤ _ := by rw [h1, Complex.norm_real, Real.norm_eq_abs]; gcongr; exact le_abs_self r

/-- `z ↦ z - A` on the circle. -/
def resS (c r : ℝ) (A : 𝔄) : C(Metric.sphere (c : ℂ) r, 𝔄) := idS 𝔄 c r + (-cstL c r) A

omit [CompleteSpace 𝔄] [NormOneClass 𝔄] in
theorem resS_apply (c r : ℝ) (A : 𝔄) (z : Metric.sphere (c : ℂ) r) :
    resS c r A z = algebraMap ℂ 𝔄 z - A := (sub_eq_add_neg _ _).symm

/-- The resolvents on the circle, as a continuous function. -/
def resF {c r : ℝ} {A : 𝔄} (hA : ∀ z ∈ Metric.sphere (c : ℂ) r, z ∈ resolventSet ℂ A) :
    C(Metric.sphere (c : ℂ) r, 𝔄) :=
  ⟨fun z => resolvent A (z : ℂ), continuous_iff_continuousAt.2 fun z =>
    (spectrum.hasDerivAt_resolvent_const_left (hA z z.2)).continuousAt.comp continuous_subtype_val.continuousAt⟩

omit [NormOneClass 𝔄] in
theorem resF_mul {c r : ℝ} {A : 𝔄} (hA : ∀ z ∈ Metric.sphere (c : ℂ) r, z ∈ resolventSet ℂ A) :
    resF hA * resS c r A = 1 ∧ resS c r A * resF hA = 1 := by
  constructor
  · ext z
    change resolvent A (z : ℂ) * resS c r A z = 1
    rw [resS_apply]; exact Ring.inverse_mul_cancel _ (hA z z.2)
  · ext z
    change resS c r A z * resolvent A (z : ℂ) = 1
    rw [resS_apply]; exact Ring.mul_inverse_cancel _ (hA z z.2)

omit [NormOneClass 𝔄] in
theorem inverse_resS {c r : ℝ} {A : 𝔄} (hA : ∀ z ∈ Metric.sphere (c : ℂ) r, z ∈ resolventSet ℂ A) :
    Ring.inverse (resS c r A) = resF hA :=
  Ring.inverse_unit (⟨resS c r A, resF hA, (resF_mul hA).2, (resF_mul hA).1⟩ : (C(Metric.sphere (c : ℂ) r, 𝔄))ˣ)

/-- The integrand of the functional. -/
def lamF (e : 𝔄 →L[ℂ] ℂ) {c r : ℝ} (hr : 0 ≤ r) (u : C(Metric.sphere (c : ℂ) r, 𝔄)) (θ : ℝ) : ℂ :=
  circleMap 0 r θ * Complex.I * (Complex.log (circleMap (c : ℂ) r θ) * e (u ⟨circleMap (c : ℂ) r θ, circleMap_mem_sphere _ hr θ⟩))

omit [CompleteSpace 𝔄] [NormOneClass 𝔄] in
theorem lamF_cont (e : 𝔄 →L[ℂ] ℂ) {c r : ℝ} (hr : 0 ≤ r) (hrc : r < c) (u : C(Metric.sphere (c : ℂ) r, 𝔄)) :
    Continuous (lamF e hr u) := by
  unfold lamF
  refine ((continuous_circleMap 0 r).mul continuous_const).mul (Continuous.mul ?_ ?_)
  · exact continuous_iff_continuousAt.2 fun θ => (Complex.differentiableAt_log (Or.inl (re_pos_of_sphere hrc
      (circleMap_mem_sphere _ hr θ)))).continuousAt.comp (continuous_circleMap _ _).continuousAt
  · exact e.continuous.comp (u.continuous.comp ((continuous_circleMap _ _).subtype_mk _))

/-- The contour integral as a functional of the resolvents on the circle. -/
def logL (e : 𝔄 →L[ℂ] ℂ) {c r Cl : ℝ} (hr : 0 ≤ r) (hrc : r < c)
    (hCl : ∀ z ∈ Metric.sphere (c : ℂ) r, ‖Complex.log z‖ ≤ Cl) : C(Metric.sphere (c : ℂ) r, 𝔄) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u => (2 * Real.pi * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, lamF e hr u θ
      map_add' := fun u v => by
        rw [← mul_add, ← intervalIntegral.integral_add ((lamF_cont e hr hrc u).intervalIntegrable _ _)
          ((lamF_cont e hr hrc v).intervalIntegrable _ _)]
        congr 2; funext θ
        simp only [lamF, ContinuousMap.add_apply, map_add]; ring
      map_smul' := fun a u => by
        rw [RingHom.id_apply, ← mul_smul_comm a, ← intervalIntegral.integral_smul]
        congr 2; funext θ
        have : e ((a • u) ⟨circleMap (c : ℂ) r θ, circleMap_mem_sphere _ hr θ⟩) =
            (a : ℂ) * e (u ⟨circleMap (c : ℂ) r θ, circleMap_mem_sphere _ hr θ⟩) := by
          rw [ContinuousMap.smul_apply, ← Complex.coe_smul, map_smul, smul_eq_mul]
        simp only [lamF, this, Complex.real_smul]; ring }
    (r * (Cl * ‖e‖)) fun u => by
      have h1 : ∀ θ ∈ Set.uIoc 0 (2 * Real.pi), ‖lamF e hr u θ‖ ≤ r * (Cl * (‖e‖ * ‖u‖)) := fun θ _ => by
        unfold lamF
        rw [norm_mul, norm_mul, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_nonneg hr]
        have h2 := hCl _ (circleMap_mem_sphere (c : ℂ) hr θ)
        have h3 : 0 ≤ Cl := (norm_nonneg _).trans h2
        gcongr
        exact (e.le_opNorm _).trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm u _) (norm_nonneg _))
      have h4 := intervalIntegral.norm_integral_le_of_norm_le_const h1
      have hpi := Real.two_pi_pos
      change ‖(2 * Real.pi * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, lamF e hr u θ‖ ≤ _
      have h5 : ‖(2 * Real.pi * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg hpi.le]
      rw [norm_mul, h5]
      rw [sub_zero, abs_of_pos hpi] at h4
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
      field_simp

omit [CompleteSpace 𝔄] [NormOneClass 𝔄] in
theorem norm_logL_le (e : 𝔄 →L[ℂ] ℂ) (he : ‖e‖ ≤ 1) {c r Cl : ℝ} (hr : 0 ≤ r) (hrc : r < c) (hCl0 : 0 ≤ Cl)
    (hCl : ∀ z ∈ Metric.sphere (c : ℂ) r, ‖Complex.log z‖ ≤ Cl) : ‖logL e hr hrc hCl‖ ≤ r * Cl := by
  refine (LinearMap.mkContinuous_norm_le _ (by positivity) _).trans ?_
  gcongr
  exact mul_le_of_le_one_right hCl0 he

omit [NormOneClass 𝔄] in
theorem logL_resF (e : 𝔄 →L[ℂ] ℂ) {c r Cl : ℝ} (hr : 0 ≤ r) (hrc : r < c)
    (hCl : ∀ z ∈ Metric.sphere (c : ℂ) r, ‖Complex.log z‖ ≤ Cl) {A : 𝔄}
    (hA : ∀ z ∈ Metric.sphere (c : ℂ) r, z ∈ resolventSet ℂ A) : logL e hr hrc hCl (resF hA) = logI e A c r := by
  change (2 * Real.pi * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, lamF e hr (resF hA) θ = _
  unfold logI circleIntegral
  congr 2; funext θ
  rw [deriv_circleMap, smul_eq_mul]
  rfl

/-- The bounds of the logarithm. -/
def cLog (c r Cl κ R : ℝ) (M : ℕ → ℝ) (k : ℕ) : ℝ := r * Cl * cI κ R (fun k => (|c| + |r|) + 1 * M k) k

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter

/-- Bounded complex functions on `ι`. -/
abbrev CE (ι : Type) : Type := lp (fun _ : ι => ℂ) ∞

/-- The bounded operators of `ℓ∞(ι, ℂ)`. -/
abbrev AK (ι : Type) : Type := CE ι →L[ℂ] CE ι

/-- Row sums at most `S`. -/
structure RS {ι : Type} (k : ι → ι → ℂ) (S : ℝ) : Prop where
  nonneg : 0 ≤ S
  summ : ∀ p, Summable fun q => ‖k p q‖
  rows : ∀ p, ∑' q, ‖k p q‖ ≤ S

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.RS

open scoped ENNReal Topology
open Filter
variable {ι : Type}
variable {k : ι → ι → ℂ} {S : ℝ}

theorem summable_apply (h : RS k S) (y : CE ι) (p : ι) : Summable fun q => ‖k p q * y q‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero y q) (norm_nonneg _))
    ((h.summ p).mul_right ‖y‖)

theorem norm_tsum_le (h : RS k S) (y : CE ι) (p : ι) : ‖∑' q, k p q * y q‖ ≤ S * ‖y‖ := by
  refine (norm_tsum_le_tsum_norm (h.summable_apply y p)).trans ?_
  refine ((h.summable_apply y p).tsum_le_tsum (fun q => ?_) ((h.summ p).mul_right ‖y‖)).trans ?_
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero y q) (norm_nonneg _)
  · rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right (h.rows p) (norm_nonneg _)

theorem memℓp (h : RS k S) (y : CE ι) : Memℓp (fun p => ∑' q, k p q * y q) ∞ := memℓp_of_bound (h.norm_tsum_le y)

/-- The operator, as a linear map. -/
def lin (h : RS k S) : CE ι →ₗ[ℂ] CE ι where
  toFun y := lpOf fun p => ∑' q, k p q * y q
  map_add' y y' := by
    rw [lpOf_add (h.memℓp y) (h.memℓp y')]
    congr 1
    funext p
    simp only [Pi.add_apply, lp.coeFn_add, mul_add]
    exact (h.summable_apply y p).of_norm.tsum_add (h.summable_apply y' p).of_norm
  map_smul' c y := by
    apply lp.ext
    funext p
    have e : (RingHom.id ℂ c • lpOf fun p => ∑' q, k p q * y q : CE ι) p =
        c * (lpOf fun p => ∑' q, k p q * y q : CE ι) p := rfl
    rw [lpOf_apply (h.memℓp _), e, lpOf_apply (h.memℓp y), ← tsum_mul_left]
    refine tsum_congr fun q => ?_
    have e' : (c • y : CE ι) q = c * y q := rfl
    rw [e']; ring

/-- The operator. -/
def op (h : RS k S) : AK ι := h.lin.mkContinuous S fun y =>
  norm_lpOf_le (mul_nonneg h.nonneg (norm_nonneg _)) fun p => h.norm_tsum_le y p

theorem op_apply (h : RS k S) (y : CE ι) (p : ι) : h.op y p = ∑' q, k p q * y q := lpOf_apply (h.memℓp y) p

theorem norm_op_le (h : RS k S) : ‖h.op‖ ≤ S := h.lin.mkContinuous_norm_le h.nonneg _

end YMFlow.Lib.Resolvent.RS

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter
variable {ι : Type}

open Classical in
/-- The operator of a kernel (zero if the row sums are not bounded). -/
def opK (k : ι → ι → ℂ) : AK ι := if h : ∃ S, RS k S then h.choose_spec.op else 0

theorem opK_apply {k : ι → ι → ℂ} {S : ℝ} (h : RS k S) (y : CE ι) (p : ι) : opK k y p = ∑' q, k p q * y q := by
  have h' : ∃ S, RS k S := ⟨S, h⟩
  rw [opK, dif_pos h', RS.op_apply]

theorem norm_opK_le {k : ι → ι → ℂ} {S : ℝ} (h : RS k S) : ‖opK k‖ ≤ S := by
  have : opK k = h.op := by
    refine ContinuousLinearMap.ext fun y => lp.ext (funext fun p => ?_)
    rw [opK_apply h, h.op_apply]
  rw [this]; exact h.norm_op_le

open Classical in
/-- The unit vectors. -/
def unitV (q : ι) : CE ι := lp.single ∞ q 1

open Classical in
theorem unitV_apply (q p : ι) : unitV q p = if p = q then 1 else 0 := by
  unfold unitV
  rw [lp.single_apply, Pi.single_apply]

theorem norm_unitV_le (q : ι) : ‖(unitV q : CE ι)‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le zero_le_one fun p => ?_
  rw [unitV_apply]; split_ifs <;> simp

/-- The entry of an operator. -/
def entC (A : AK ι) (p q : ι) : ℂ := A (unitV q) p

theorem norm_entC_le (A : AK ι) (p q : ι) : ‖entC A p q‖ ≤ ‖A‖ :=
  (lp.norm_apply_le_norm ENNReal.top_ne_zero _ p).trans ((A.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_unitV_le q)))

theorem entC_sub (A B : AK ι) (p q : ι) : entC (A - B) p q = entC A p q - entC B p q := rfl

theorem entC_add (A B : AK ι) (p q : ι) : entC (A + B) p q = entC A p q + entC B p q := rfl

/-- The entry as a continuous linear functional. -/
def entL (p q : ι) : AK ι →L[ℂ] ℂ :=
  LinearMap.mkContinuous { toFun := fun A => entC A p q, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    fun A => by rw [one_mul]; exact norm_entC_le A p q

theorem entL_apply (p q : ι) (A : AK ι) : entL p q A = entC A p q := rfl

theorem norm_entL_le (p q : ι) : ‖(entL p q : AK ι →L[ℂ] ℂ)‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem entC_opK {k : ι → ι → ℂ} {S : ℝ} (h : RS k S) (p q : ι) : entC (opK k) p q = k p q := by
  classical
  rw [entC, opK_apply h, tsum_eq_single q fun q' hq => by rw [unitV_apply, if_neg hq, mul_zero], unitV_apply,
    if_pos rfl, mul_one]

/-- Absolutely convergent double sums. -/
theorem tsum_assocC {a : ι → ℂ} {H : ι → ι → ℂ} {C : ι → ℂ} {S G : ℝ} (ha : Summable fun i => ‖a i‖) (hH : RS H S)
    (hC : ∀ j, ‖C j‖ ≤ G) : ∑' i, a i * ∑' j, H i j * C j = ∑' j, (∑' i, a i * H i j) * C j := by
  have h1 := (double_sum (fun i => norm_nonneg (a i)) (fun i j => norm_nonneg (H i j)) ha hH.summ hH.rows).1
  have h2 : Summable (Function.uncurry fun i j => a i * (H i j * C j)) := by
    refine Summable.of_norm_bounded (h1.mul_right G) fun q => ?_
    obtain ⟨i, j⟩ := q
    simp only [Function.uncurry, norm_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC j) (norm_nonneg _)) (norm_nonneg _)
  simp_rw [← tsum_mul_left]
  refine h2.tsum_comm.symm.trans ?_
  refine tsum_congr fun j => ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun i => by ring

theorem opK_mul_apply {k k' : ι → ι → ℂ} {S S' : ℝ} (h : RS k S) (h' : RS k' S') (y : CE ι) (p : ι) :
    (opK k * opK k') y p = ∑' q, (∑' a, k p a * k' a q) * y q := by
  change opK k (opK k' y) p = _
  rw [opK_apply h]
  simp_rw [opK_apply h']
  exact tsum_assocC (h.summ p) h' fun j => lp.norm_apply_le_norm ENNReal.top_ne_zero y j

open Classical in
theorem opK_mul_eq_one {k k' : ι → ι → ℂ} {S S' : ℝ} (h : RS k S) (h' : RS k' S')
    (h1 : ∀ p q, ∑' a, k p a * k' a q = if p = q then 1 else 0) : opK k * opK k' = 1 := by
  refine ContinuousLinearMap.ext fun y => lp.ext (funext fun p => ?_)
  rw [opK_mul_apply h h']
  simp_rw [h1]
  rw [tsum_eq_single p fun q hq => by rw [if_neg hq.symm, zero_mul], if_pos rfl, one_mul]
  rfl

/-- Sums of `exp(-l d)` along the rows. -/
def ERows (d : ι → ι → ℝ) (Sd : ℝ → ℝ) : Prop :=
  ∀ l, 0 < l → 0 ≤ Sd l ∧ ∀ p, Summable (fun q => Real.exp (-(l * d p q))) ∧ ∑' q, Real.exp (-(l * d p q)) ≤ Sd l

/-- Exponential decay with the rate `l`. -/
def KDec (d : ι → ι → ℝ) (k : ι → ι → ℂ) (κ l : ℝ) : Prop := ∀ p q, ‖k p q‖ ≤ κ * Real.exp (-(l * d p q))

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.KDec

open scoped ENNReal Topology
open Filter
variable {ι : Type}

theorem rs {d : ι → ι → ℝ} {Sd : ℝ → ℝ} (hS : ERows d Sd) {k : ι → ι → ℂ} {κ l : ℝ} (h : KDec d k κ l)
    (hκ : 0 ≤ κ) (hl : 0 < l) : RS k (κ * Sd l) := by
  obtain ⟨h0, h1⟩ := hS l hl
  have hs : ∀ p, Summable fun q => ‖k p q‖ := fun p =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (h p) ((h1 p).1.mul_left κ)
  refine ⟨mul_nonneg hκ h0, hs, fun p => ?_⟩
  refine ((hs p).tsum_le_tsum (h p) ((h1 p).1.mul_left κ)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (h1 p).2 hκ

end YMFlow.Lib.Resolvent.KDec

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter
variable {ι : Type}

open Classical in
/-- The kernel of `z - H`. -/
def zH (H : ι → ι → ℝ) (z : ℂ) (p q : ι) : ℂ := (if p = q then z else 0) - (H p q : ℂ)

theorem rs_id : RS (fun p q : ι => open Classical in if p = q then (1 : ℂ) else 0) 1 := by
  classical
  have h : ∀ p : ι, (fun q : ι => ‖(if p = q then (1 : ℂ) else 0)‖) = fun q => if q = p then (1 : ℝ) else 0 := fun p => by
    funext q
    by_cases hq : p = q
    · simp [hq]
    · simp [hq, Ne.symm hq]
  refine ⟨zero_le_one, fun p => ?_, fun p => ?_⟩
  · have := h p
    exact (hasSum_ite_eq p (1 : ℝ)).summable.congr fun q => by
      by_cases hq : p = q
      · simp [hq]
      · simp [hq, Ne.symm hq]
  · refine le_of_eq ((tsum_congr fun q => ?_).trans (tsum_ite_eq p fun _ => (1 : ℝ)))
    by_cases hq : p = q
    · simp [hq]
    · simp [hq, Ne.symm hq]

theorem rs_zH {H : ι → ι → ℝ} {S : ℝ} (hH : RS (fun p q => (H p q : ℂ)) S) (z : ℂ) : RS (zH H z) (‖z‖ + S) := by
  classical
  have hb : ∀ p q, ‖zH H z p q‖ ≤ ‖z‖ * ‖(if p = q then (1 : ℂ) else 0)‖ + ‖(H p q : ℂ)‖ := fun p q => by
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) le_rfl)
    split_ifs <;> simp
  have hi := rs_id (ι := ι)
  have hs : ∀ p, Summable fun q => ‖zH H z p q‖ := fun p =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hb p) (((hi.summ p).mul_left ‖z‖).add (hH.summ p))
  refine ⟨add_nonneg (norm_nonneg _) hH.nonneg, hs, fun p => ?_⟩
  refine ((hs p).tsum_le_tsum (hb p) (((hi.summ p).mul_left ‖z‖).add (hH.summ p))).trans ?_
  rw [((hi.summ p).mul_left ‖z‖).tsum_add (hH.summ p), tsum_mul_left]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hi.rows p)) (hH.rows p)

theorem opK_zH {H : ι → ι → ℝ} {S : ℝ} (hH : RS (fun p q => (H p q : ℂ)) S) (z : ℂ) :
    opK (zH H z) = algebraMap ℂ (AK ι) z - opK fun p q => (H p q : ℂ) := by
  classical
  refine ContinuousLinearMap.ext fun y => lp.ext (funext fun p => ?_)
  rw [opK_apply (rs_zH hH z)]
  have h1 : Summable fun q => (if p = q then z else 0) * y q := summable_of_ne_finset_zero (s := {p}) fun q hq => by
    rw [if_neg (fun h => hq (Finset.mem_singleton.2 h.symm)), zero_mul]
  simp only [zH, sub_mul]
  rw [h1.tsum_sub (hH.summable_apply y p).of_norm, tsum_eq_single p fun q hq => by rw [if_neg hq.symm, zero_mul],
    if_pos rfl, ← opK_apply hH]
  rfl

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝔏 : Type}

/-- A row-summable kernel, with row sums at most `S`. -/
structure RowSum (a : 𝔏 → 𝔏 → V →L[ℝ] V) (S : ℝ) : Prop where
  nonneg : 0 ≤ S
  summ : ∀ e, Summable fun e' => ‖a e e'‖
  rows : ∀ e, ∑' e', ‖a e e'‖ ≤ S

end YMFlow.Lib.Resolvent

namespace YMFlow.Lib.Resolvent.RowSum

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝔏 : Type}
variable {a : 𝔏 → 𝔏 → V →L[ℝ] V} {S : ℝ}

theorem summable_apply (h : RowSum a S) (y : lp (fun _ : 𝔏 => V) ∞) (e : 𝔏) :
    Summable fun e' => ‖a e e' (y e')‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun e' => ((a e e').le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm ENNReal.top_ne_zero y e') (norm_nonneg _)))
    ((h.summ e).mul_right ‖y‖)

theorem norm_tsum_le (h : RowSum a S) (y : lp (fun _ : 𝔏 => V) ∞) (e : 𝔏) :
    ‖∑' e', a e e' (y e')‖ ≤ S * ‖y‖ := by
  refine (norm_tsum_le_tsum_norm (h.summable_apply y e)).trans ?_
  calc ∑' e', ‖a e e' (y e')‖ ≤ ∑' e', ‖a e e'‖ * ‖y‖ :=
        (h.summable_apply y e).tsum_le_tsum (fun e' => ((a e e').le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero y e')
            (norm_nonneg _))) ((h.summ e).mul_right _)
    _ = (∑' e', ‖a e e'‖) * ‖y‖ := tsum_mul_right
    _ ≤ S * ‖y‖ := mul_le_mul_of_nonneg_right (h.rows e) (norm_nonneg _)

theorem memℓp (h : RowSum a S) (y : lp (fun _ : 𝔏 => V) ∞) :
    Memℓp (fun e => ∑' e', a e e' (y e')) ∞ :=
  memℓp_of_bound fun e => h.norm_tsum_le y e

end YMFlow.Lib.Resolvent.RowSum

namespace YMFlow.Lib.Resolvent.RowSum

open scoped ENNReal Topology
open Filter
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {𝔏 : Type}
variable {a : 𝔏 → 𝔏 → V →L[ℝ] V} {S : ℝ}
variable [CompleteSpace V]

/-- The operator of the kernel, as a linear map. -/
def kopLin (h : RowSum a S) : lp (fun _ : 𝔏 => V) ∞ →ₗ[ℝ] lp (fun _ : 𝔏 => V) ∞ where
  toFun y := lpOf fun e => ∑' e', a e e' (y e')
  map_add' y y' := by
    rw [lpOf_add (h.memℓp y) (h.memℓp y')]
    congr 1
    funext e
    simp only [Pi.add_apply, lp.coeFn_add, map_add]
    exact (h.summable_apply y e).of_norm.tsum_add (h.summable_apply y' e).of_norm
  map_smul' c y := by
    rw [RingHom.id_apply, lpOf_smul (h.memℓp y)]
    congr 1
    funext e
    simp only [Pi.smul_apply, lp.coeFn_smul, map_smul]
    exact Summable.tsum_const_smul c (h.summable_apply y e).of_norm

/-- **The operator of a row-summable kernel.** -/
def kop (h : RowSum a S) : lp (fun _ : 𝔏 => V) ∞ →L[ℝ] lp (fun _ : 𝔏 => V) ∞ :=
  h.kopLin.mkContinuous S fun y =>
    norm_lpOf_le (mul_nonneg h.nonneg (norm_nonneg _)) fun e => h.norm_tsum_le y e

theorem kop_apply (h : RowSum a S) (y : lp (fun _ : 𝔏 => V) ∞) (e : 𝔏) :
    h.kop y e = ∑' e', a e e' (y e') :=
  lpOf_apply (h.memℓp y) e

theorem rep (h : RowSum a S) : Rep h.kop a S := ⟨h.summ, h.rows, h.kop_apply⟩

theorem norm_kop_le (h : RowSum a S) : ‖h.kop‖ ≤ S :=
  ContinuousLinearMap.opNorm_le_bound _ h.nonneg fun y =>
    norm_lpOf_le (mul_nonneg h.nonneg (norm_nonneg _)) fun e => h.norm_tsum_le y e

end YMFlow.Lib.Resolvent.RowSum
