module

public import YMFlow.M2.Proofs.CritCoeff.Lat.Loc
public import YMFlow.M2.Proofs.CritCoeff.Lat.Uniq
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Topology.ContinuousMap.Compact
public import YMFlow.Lib.Resolvent.Resolvent06
public import YMFlow.Lib.Critical.Critical01
public import YMFlow.Lib.Critical.Critical02
public import YMFlow.Lib.Critical.Critical03
import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Critical.Critical06
public import YMFlow.Lib.Resolvent.Resolvent04
public import YMFlow.Lib.Resolvent.Resolvent05

/-!
# Locality of the critical field and of the second derivative along it

If two coarse fields differ by at most `m e^{l d(e₀,·)}`, the critical fields differ by at most `C m e^{l d(e₀,·)}`
(`sol_local`), and the second derivatives accordingly (`Hker_local`). The second derivative along the critical field
satisfies the assumptions `HData` of the resolvent calculus.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology
open Filter

namespace YMFlow.M2.Proofs.CritCoeff

/-- A kernel with weighted row sums applied to a field with a profile. -/
theorem ker_prof {𝔏 V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : 𝔏 → ℝ} {g : 𝔏 → ℝ} {g₀ : ℝ} {a : 𝔏 → V →L[ℝ] V}
    {ν l S Y : ℝ} (hd : ∀ e, 0 ≤ d e) (hg : ∀ e, g e ≤ g₀ + d e) (hl : 0 ≤ l) (hlν : l ≤ ν)
    (hs : Summable fun e => ‖a e‖ * Real.exp (ν * d e)) (hS : ∑' e, ‖a e‖ * Real.exp (ν * d e) ≤ S) (hY : 0 ≤ Y)
    {u : 𝔏 → V} (hu : ∀ e, ‖u e‖ ≤ Y * Real.exp (l * g e)) : ‖∑' e, a e (u e)‖ ≤ S * (Y * Real.exp (l * g₀)) := by
  refine (tsum_of_norm_bounded (hs.mul_right (Y * Real.exp (l * g₀))).hasSum fun e => ?_).trans ?_
  · have h1 : Real.exp (l * g e) ≤ Real.exp (ν * d e) * Real.exp (l * g₀) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left (hg e) hl, mul_le_mul_of_nonneg_right hlν (hd e)]
    calc ‖a e (u e)‖ ≤ ‖a e‖ * ‖u e‖ := (a e).le_opNorm _
      _ ≤ ‖a e‖ * (Y * (Real.exp (ν * d e) * Real.exp (l * g₀))) :=
          mul_le_mul_of_nonneg_left ((hu e).trans (mul_le_mul_of_nonneg_left h1 hY)) (ContinuousLinearMap.opNorm_nonneg _)
      _ = _ := by ring
  · rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hS (by positivity)

theorem norm_le_of_inner_self {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ X : V, |inner ℝ v X| ≤ C * ‖X‖) : ‖v‖ ≤ C := by
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]; exact hC
  · have := h v
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at this
    exact le_of_mul_le_mul_right this h0

variable {N : ℕ} {ε : ℝ} {c₁ : ℝ} {R Rc : Type} [CommRing R] [CommRing Rc] [DecidableEq R] {c : ℝ} {Cj : ℕ → ℝ}
  {K : Construction N ε} {W : LocalTerms N c Cj} {h : Lib.Critical.SUFacts N c₁} {D : Lib.Critical.JetC K h}

/-- The weighted bound of the flat inverse. -/
structure FlatW (L : Lib.Critical.Lat R Rc) (G l₀ : ℝ) (Γ : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)) : Prop where
  pos : 0 < l₀
  rep : ∀ y e, Γ y e = ∑' e', Lib.Resolvent.ent Γ e e' (y e')
  summ : ∀ e, Summable fun e' => ‖Lib.Resolvent.ent Γ e e'‖ * Real.exp (l₀ * L.dF e e')
  rows : ∀ e, ∑' e', ‖Lib.Resolvent.ent Γ e e'‖ * Real.exp (l₀ * L.dF e e') ≤ G

/-- The difference of the second derivatives in weighted form. -/
theorem hk_row (L : Lib.Critical.Lat R Rc) {l ρ' Y : ℝ} (hl : 0 ≤ l) (hlc : l ≤ c / 4) {e₀ : Link R} {z : L.ZP N} (hz : z ∈ Metric.ball 0 D.ρ)
    (hzn : ‖z‖ ≤ ρ') (hY : 0 ≤ Y) {y : Lib.Critical.FE L.Fr (Lie N)} (hy : ∀ e : L.Fr, ‖y e‖ ≤ Y * Real.exp (l * L.d e₀ e.1)) (e : L.Fr) :
    ‖Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad z y e - Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad 0 y e‖ ≤
      Lib.Critical.decM K W D.KJ D.CQ 3 * ρ' * (Y * Real.exp (l * L.d e₀ e.1)) := by
  set T := Lib.Critical.latFam K W D.KJ D.CQ L
  have hT : T.Good D.ρ := Lib.Critical.latFam_good K W D L
  have hD := Lib.Critical.latFam_decay K W D L
  have hc := W.c_pos
  have h0 := Lib.Critical.zero_mem D L
  have hρ' : 0 ≤ ρ' := (norm_nonneg z).trans hzn
  have r1 := hT.rep_hk hD hz
  have r2 := hT.rep_hk hD h0
  rw [r1.apply, r2.apply, ← (r1.summable_apply' y e).tsum_sub (r2.summable_apply' y e)]
  obtain ⟨s1, s2⟩ := hD.summable_beta hT 3 e
  have hb : ∀ e', ‖T.hk z e e' - T.hk 0 e e'‖ * Real.exp (c / 2 * L.dF e e') ≤
      T.beta 3 e e' * Real.exp (c / 2 * L.dF e e') * ρ' := fun e' => by
    have := (hT.norm_hk_sub_le hD hz e e').trans (mul_le_mul_of_nonneg_left hzn (hT.beta_nonneg 3 e e'))
    calc _ ≤ T.beta 3 e e' * ρ' * Real.exp (c / 2 * L.dF e e') := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = _ := by ring
  have hs := Summable.of_nonneg_of_le (fun _ => mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (Real.exp_pos _).le) hb
    (s1.mul_right ρ')
  refine ker_prof (a := fun e' => T.hk z e e' - T.hk 0 e e') (d := fun e' => L.dF e e') (g := fun e' => L.d e₀ e'.1)
    (fun e' => L.pdF.nonneg e e') (fun e' => L.pd.tri _ _ _) hl (by linarith : l ≤ c / 2) hs ?_ hY hy
  refine (hs.tsum_le_tsum hb (s1.mul_right ρ')).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right s2 hρ'

/-- Symmetry of the second derivative of a term. -/
theorem D2_symm (L : Lib.Critical.Lat R Rc) (t : (Lib.Critical.latFam K W D.KJ D.CQ L).J) {z : L.ZP N} (hz : z ∈ Metric.ball 0 D.ρ) (v w : L.ZP N) :
    (Lib.Critical.latFam K W D.KJ D.CQ L).D2 t z v w = (Lib.Critical.latFam K W D.KJ D.CQ L).D2 t z w v := by
  have hT := Lib.Critical.latFam_good K W D L
  have hs : ContDiffAt ℝ 3 ((Lib.Critical.latFam K W D.KJ D.CQ L).τ t) z :=
    ((hT.smooth t).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).of_le (WithTop.coe_le_coe.2 le_top)
  have hd : DifferentiableAt ℝ (fderiv ℝ ((Lib.Critical.latFam K W D.KJ D.CQ L).τ t)) z :=
    (hs.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have e : ∀ v w, (Lib.Critical.latFam K W D.KJ D.CQ L).D2 t z v w = fderiv ℝ (fderiv ℝ ((Lib.Critical.latFam K W D.KJ D.CQ L).τ t)) z v w :=
    fun v w => by
      rw [Lib.Critical.LocalFam.D2, fderiv_clm_apply hd (differentiableAt_const _)]
      simp
  rw [e, e]
  exact (hs.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)) v w

theorem hk_symm (L : Lib.Critical.Lat R Rc) {z : L.ZP N} (hz : z ∈ Metric.ball 0 D.ρ) (e e' : L.Fr) (X Y : Lie N) :
    inner ℝ ((Lib.Critical.latFam K W D.KJ D.CQ L).hk z e e' Y) X = inner ℝ ((Lib.Critical.latFam K W D.KJ D.CQ L).hk z e' e X) Y := by
  have hT := Lib.Critical.latFam_good K W D L
  rw [hT.inner_hk hz, hT.inner_hk hz]
  exact tsum_congr fun t => D2_symm L t hz _ _

/-- The distance of the coordinates. -/
def Lat.dFL (L : Lib.Critical.Lat R Rc) (N : ℕ) (p q : L.FL N) : ℝ := L.d p.1.1 q.1.1

omit [DecidableEq R] in
theorem Lat.pdFL (L : Lib.Critical.Lat R Rc) : Lib.Resolvent.PDist ((YMFlow.M2.Proofs.CritCoeff.Lat.dFL L) N) :=
  ⟨fun _ _ => L.pd.nonneg _ _, fun _ => L.pd.self _, fun _ _ => L.pd.symm _ _, fun _ _ _ => L.pd.tri _ _ _⟩

/-- The exponential sums over the coordinates. -/
def SdF (N : ℕ) (Sd : ℝ → ℝ) (l : ℝ) : ℝ := Fintype.card (Lib.Critical.BIdx (Lie N)) * Sd l

omit [DecidableEq R] in
theorem erows_FL (L : Lib.Critical.Lat R Rc) {Sd : ℝ → ℝ} (hS : Lib.Critical.ExpRows L Sd) : Lib.Resolvent.ERows ((YMFlow.M2.Proofs.CritCoeff.Lat.dFL L) N) (SdF N Sd) := fun l hl =>
  ⟨mul_nonneg (Nat.cast_nonneg _) (hS l hl).1, fun p => Lib.Critical.FL_rows L hS hl p⟩

/-- The centre of the circle of the logarithm. -/
def cUp (K : Construction N ε) (W : LocalTerms N c Cj) (D : Lib.Critical.JetC K h) (Sd : ℝ → ℝ) (cM : ℝ) : ℝ :=
  max (Lib.Critical.decM K W D.KJ D.CQ 2 * SdF N Sd (2 * (c / 4))) (cM / 2)

/-- The constant of the locality of the critical field. -/
def cSol (K : Construction N ε) (W : LocalTerms N c Cj) (D : Lib.Critical.JetC K h) (G : ℝ) : ℝ :=
  2 * G * (cEq K c * Lib.Critical.decM K W D.KJ D.CQ 2)

namespace Pack

variable {L : Lib.Critical.Lat R Rc} {Sd : ℝ → ℝ} {G cM r ρB : ℝ} {Γ : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N)}
  {Ψ : Field Rc (SU N) → Field R (SU N) → Field R (SU N) → ℝ}

theorem norm_emb_sol (P : Pack K W D L Sd G cM r ρB Γ Ψ) {B : lp (fun _ : Link Rc => Lie N) ∞} (hB : ‖B‖ < ρB) :
    ‖L.emb N (P.sol B, B)‖ ≤ 2 * r + ρB := by
  rw [Lib.Critical.norm_emb]; exact P.norm_pair ((P.sol_spec hB).1.trans (by linarith [P.hr.r_pos])) hB

/-- The second derivative at the flat field applied to the difference of two critical fields. -/
theorem flat_diff (P : Pack K W D L Sd G cM r ρB Γ Ψ) {l m Y : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l) (hlc : l ≤ c / 4)
    {e₀ : Link R} {B B' : lp (fun _ : Link Rc => Lie N) ∞} (hB : ‖B‖ < ρB) (hB' : ‖B'‖ < ρB)
    (hBB : ∀ f, ‖(B - B') f‖ ≤ m * Real.exp (l * L.d e₀ (L.rdQ f lk1))) (hY : 0 ≤ Y)
    (hy : ∀ e : L.Fr, ‖(P.sol B - P.sol B') e‖ ≤ Y * Real.exp (l * L.d e₀ e.1)) (e : L.Fr) :
    ‖Lib.Critical.dx (Lib.Critical.latFam K W D.KJ D.CQ L).grad 0 (P.sol B - P.sol B') e‖ ≤
      (Lib.Critical.decM K W D.KJ D.CQ 3 * (2 * r + ρB) * Y + m * cEq K c * Lib.Critical.decM K W D.KJ D.CQ 2) * Real.exp (l * L.d e₀ e.1) := by
  set T := Lib.Critical.latFam K W D.KJ D.CQ L
  have hT : T.Good D.ρ := Lib.Critical.latFam_good K W D L
  set y := P.sol B - P.sol B'
  set z := L.emb N (P.sol B, B)
  set z' := L.emb N (P.sol B', B')
  have hzn : ‖z‖ ≤ 2 * r + ρB := P.norm_emb_sol hB
  have hzn' : ‖z'‖ ≤ 2 * r + ρB := P.norm_emb_sol hB'
  have hG1 : T.grad z = 0 := (P.sol_spec hB).2
  have hG2 : T.grad z' = 0 := (P.sol_spec hB').2
  have hM2 := Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 2
  have hM3 := Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 3
  have hE := cEq_pos K c
  have hρ : 0 ≤ 2 * r + ρB := (norm_nonneg _).trans hzn
  set w : L.ZP N := z - z'
  have hw : w = (y, (0, 0)) + ((0, (0, B - B')) : L.ZP N) := by
    show ((P.sol B, ((0 : Lib.Critical.FE L.Fr (Lie N)), B)) : L.ZP N) - (P.sol B', (0, B')) = _
    simp [y]
  have hzs : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖z' + s • w‖ ≤ 2 * r + ρB := fun s hs => by
    have := (convex_closedBall (0 : L.ZP N) (2 * r + ρB)).add_smul_sub_mem (mem_closedBall_zero_iff.2 hzn')
      (mem_closedBall_zero_iff.2 hzn) hs
    exact mem_closedBall_zero_iff.1 this
  have hin : ∀ s ∈ Set.Icc (0 : ℝ) 1, z' + s • w ∈ Metric.ball (0 : L.ZP N) D.ρ := fun s hs =>
    mem_ball_zero_iff.2 ((hzs s hs).trans_lt P.hr.lt)
  refine norm_le_of_inner_self (by positivity) fun X => ?_
  set g : ℝ → ℝ := fun s => inner ℝ (T.grad (z' + s • w) e) X - s * inner ℝ (Lib.Critical.dx T.grad 0 y e) X
  have hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (inner ℝ ((fderiv ℝ T.grad (z' + s • w) w) e) X -
      inner ℝ (Lib.Critical.dx T.grad 0 y e) X) s := fun s hs => by
    have h1 : HasFDerivAt T.grad (fderiv ℝ T.grad (z' + s • w)) (z' + s • w) :=
      ((hT.grad_smooth.1.contDiffAt (Metric.isOpen_ball.mem_nhds (hin s hs))).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => z' + s • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add z'
    have h3 := (innerSL ℝ X).hasFDerivAt.comp_hasDerivAt s
      ((Lib.Resolvent.ev (V := Lie N) e).hasFDerivAt.comp_hasDerivAt s (h1.comp_hasDerivAt s h2))
    have h4 : HasDerivAt (fun s : ℝ => inner ℝ (T.grad (z' + s • w) e) X)
        (inner ℝ ((fderiv ℝ T.grad (z' + s • w) w) e) X) s := by
      have h5 : HasDerivAt (fun s : ℝ => inner ℝ X (T.grad (z' + s • w) e))
          (inner ℝ X ((fderiv ℝ T.grad (z' + s • w) w) e)) s := h3
      rw [real_inner_comm]
      exact h5.congr_of_eventuallyEq (Eventually.of_forall fun s => real_inner_comm _ _)
    have h6 := h4.sub ((hasDerivAt_id s).mul_const (inner ℝ (Lib.Critical.dx T.grad 0 y e) X))
    rw [one_mul] at h6
    exact h6
  have hp : Prof L l m e₀ ((0, (0, B - B')) : L.ZP N) :=
    ⟨fun e => by change ‖(0 : Lie N)‖ ≤ _; rw [norm_zero]; positivity,
      fun e => by change ‖(0 : Lie N)‖ ≤ _; rw [norm_zero]; positivity, hBB⟩
  set C := (Lib.Critical.decM K W D.KJ D.CQ 3 * (2 * r + ρB) * Y + m * cEq K c * Lib.Critical.decM K W D.KJ D.CQ 2) * Real.exp (l * L.d e₀ e.1)
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖inner ℝ ((fderiv ℝ T.grad (z' + s • w) w) e) X -
      inner ℝ (Lib.Critical.dx T.grad 0 y e) X‖ ≤ C * ‖X‖ := fun s hs => by
    have e1 : (fderiv ℝ T.grad (z' + s • w) w) e =
        Lib.Critical.dx T.grad (z' + s • w) y e + (fderiv ℝ T.grad (z' + s • w) (0, (0, B - B'))) e := by
      have : ∀ A : L.ZP N →L[ℝ] Lib.Critical.FE L.Fr (Lie N), A w = A (y, (0, 0)) + A (0, (0, B - B')) := fun A => by
        rw [hw, map_add]
      rw [this]; rfl
    rw [e1, inner_add_left, Real.norm_eq_abs, add_sub_right_comm, ← inner_sub_left]
    refine (abs_add_le _ _).trans ?_
    have b1 := (abs_real_inner_le_norm (Lib.Critical.dx T.grad (z' + s • w) y e - Lib.Critical.dx T.grad 0 y e) X).trans
      (mul_le_mul_of_nonneg_right (hk_row (W := W) (D := D) L hl hlc (hin s hs) (hzs s hs) hY hy e) (norm_nonneg X))
    have b2 := dgrad_local (W := W) (D := D) hm hl hlc (hin s hs) hp e X
    refine (add_le_add b1 b2).trans (le_of_eq ?_)
    simp only [C]; ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g)
    (fun s hs => (hg s hs).hasDerivWithinAt) fun s hs => hbd s ⟨hs.1, hs.2.le⟩
  have e0 : g 1 - g 0 = -inner ℝ (Lib.Critical.dx T.grad 0 y e) X := by
    simp only [g]
    rw [one_smul, zero_smul, add_zero, show z' + w = z by simp [w], hG1, hG2]
    simp
  rw [e0, norm_neg, Real.norm_eq_abs] at hmv
  exact hmv

/-- **Locality of the critical field.** -/
theorem sol_local (P : Pack K W D L Sd G cM r ρB Γ Ψ) {l₀ : ℝ} (F : FlatW L G l₀ Γ) {l m : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hlc : l ≤ c / 4) (hl0 : l ≤ l₀) {e₀ : Link R} {B B' : lp (fun _ : Link Rc => Lie N) ∞} (hB : ‖B‖ < ρB)
    (hB' : ‖B'‖ < ρB) (hBB : ∀ f, ‖(B - B') f‖ ≤ m * Real.exp (l * L.d e₀ (L.rdQ f lk1))) (e : L.Fr) :
    ‖(P.sol B - P.sol B') e‖ ≤ cSol K W D G * m * Real.exp (l * L.d e₀ e.1) := by
  set y := P.sol B - P.sol B'
  set T := Lib.Critical.latFam K W D.KJ D.CQ L
  have hG : 0 ≤ G := P.F.G_nonneg
  set φ : L.Fr → ℝ := fun e => Real.exp (-(l * L.d e₀ e.1)) * ‖y e‖
  have hφ0 : ∀ e, 0 ≤ φ e := fun e => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hbdd : BddAbove (Set.range φ) := ⟨‖y‖, by
    rintro _ ⟨e, rfl⟩
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
      (neg_nonpos.2 (mul_nonneg hl (L.pd.nonneg _ _))))).trans (Lib.Critical.norm_coord_le y e)⟩
  set Y := sSup (Set.range φ)
  have hφY : ∀ e, φ e ≤ Y := fun e => le_csSup hbdd ⟨e, rfl⟩
  have hY : 0 ≤ Y := (hφ0 e).trans (hφY e)
  have hexp : ∀ e : L.Fr, Real.exp (-(l * L.d e₀ e.1)) * Real.exp (l * L.d e₀ e.1) = 1 := fun e => by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hy : ∀ e : L.Fr, ‖y e‖ ≤ Y * Real.exp (l * L.d e₀ e.1) := fun e => by
    have h1 := mul_le_mul_of_nonneg_right (hφY e) (Real.exp_pos (l * L.d e₀ e.1)).le
    have h2 : φ e * Real.exp (l * L.d e₀ e.1) = ‖y e‖ := by
      simp only [φ]
      calc _ = (Real.exp (-(l * L.d e₀ e.1)) * Real.exp (l * L.d e₀ e.1)) * ‖y e‖ := by ring
        _ = _ := by rw [hexp, one_mul]
    rwa [h2] at h1
  set θ := Lib.Critical.decM K W D.KJ D.CQ 3 * (2 * r + ρB)
  set A := m * cEq K c * Lib.Critical.decM K W D.KJ D.CQ 2
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hm (cEq_pos K c).le) (Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 2)
  have hθ : 0 ≤ θ := mul_nonneg (Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 3)
    (by linarith [P.hr.r_pos, P.hr.ρB_pos])
  have hfl : ∀ e : L.Fr, ‖Lib.Critical.dx T.grad 0 y e‖ ≤ (θ * Y + A) * Real.exp (l * L.d e₀ e.1) :=
    P.flat_diff hm hl hlc hB hB' hBB hY hy
  have hyΓ : y = Γ (Lib.Critical.dx T.grad 0 y) := by
    have := congrArg (fun F : Lib.Critical.FE L.Fr (Lie N) →L[ℝ] Lib.Critical.FE L.Fr (Lie N) => F y) P.F.left
    exact this.symm
  have hstep : ∀ e, φ e ≤ G * (θ * Y + A) := fun e => by
    have h1 : ‖y e‖ ≤ G * ((θ * Y + A) * Real.exp (l * L.d e₀ e.1)) := by
      conv_lhs => rw [hyΓ, F.rep]
      exact ker_prof (d := fun e' => L.dF e e') (g := fun e' => L.d e₀ e'.1) (fun e' => L.pdF.nonneg e e')
        (fun e' => L.pd.tri _ _ _) hl hl0 (F.summ e) (F.rows e) (by positivity) hfl
    calc φ e ≤ Real.exp (-(l * L.d e₀ e.1)) * (G * ((θ * Y + A) * Real.exp (l * L.d e₀ e.1))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = (Real.exp (-(l * L.d e₀ e.1)) * Real.exp (l * L.d e₀ e.1)) * (G * (θ * Y + A)) := by ring
      _ = _ := by rw [hexp, one_mul]
  have hY2 : Y ≤ G * (θ * Y + A) := csSup_le ⟨_, e, rfl⟩ (by rintro _ ⟨e, rfl⟩; exact hstep e)
  have h3 : G * θ ≤ 1 / 2 := P.hr.contr3
  have hY3 : Y ≤ 2 * (G * A) := by nlinarith [mul_le_mul_of_nonneg_right h3 hY]
  refine (hy e).trans (mul_le_mul_of_nonneg_right (hY3.trans (le_of_eq ?_)) (Real.exp_pos _).le)
  simp only [A, cSol]; ring

theorem cSol_nonneg (hG : 0 ≤ G) : 0 ≤ cSol K W D G :=
  mul_nonneg (by positivity) (mul_nonneg (cEq_pos K c).le (Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 2))

theorem zs_mem (P : Pack K W D L Sd G cM r ρB Γ Ψ) {B : lp (fun _ : Link Rc => Lie N) ∞} (hB : ‖B‖ < ρB) :
    P.zs B ∈ Metric.ball (0 : L.ZP N) D.ρ := mem_ball_zero_iff.2 ((P.norm_zs hB).trans_lt P.hr.lt)

theorem Hker_symm (P : Pack K W D L Sd G cM r ρB Γ Ψ) {z : L.ZP N} (hz : z ∈ Metric.ball 0 D.ρ) (p p' : L.FL N) :
    P.Hker z p p' = P.Hker z p' p := hk_symm L hz _ _ _ _

/-- **Locality of the second derivative along the critical field.** -/
theorem Hker_local (P : Pack K W D L Sd G cM r ρB Γ Ψ) {l₀ : ℝ} (F : FlatW L G l₀ Γ) {l m : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hlc : l ≤ c / 4) (hl0 : l ≤ l₀) {e₀ : Link R} {B B' : lp (fun _ : Link Rc => Lie N) ∞} (hB : ‖B‖ < ρB)
    (hB' : ‖B'‖ < ρB) (hBB : ∀ f, ‖(B - B') f‖ ≤ m * Real.exp (l * L.d e₀ (L.rdQ f lk1))) (p p' : L.FL N) :
    |P.Hker (P.zs B) p p' - P.Hker (P.zs B') p p'| ≤ (1 + cSol K W D G) * m * cEq K c * Lib.Critical.decM K W D.KJ D.CQ 3 *
      Real.exp (l * L.d e₀ p.1.1) * Real.exp (-(l * (YMFlow.M2.Proofs.CritCoeff.Lat.dFL L) N p p')) := by
  have hc0 : 0 ≤ cSol K W D G := cSol_nonneg P.F.G_nonneg
  have hsol := P.sol_local F hm hl hlc hl0 hB hB' hBB
  have hp : Prof L l ((1 + cSol K W D G) * m) e₀ (P.zs B - P.zs B') := by
    refine ⟨fun e => ?_, fun e => ?_, fun f => ?_⟩
    · change ‖((0 : Lib.Critical.FE L.Fr (Lie N)) - 0) e‖ ≤ _
      rw [sub_zero]; change ‖(0 : Lie N)‖ ≤ _
      rw [norm_zero]; positivity
    · refine (hsol e).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      nlinarith
    · refine (hBB f).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      nlinarith [mul_nonneg hc0 hm]
  have h1 := hk_local (W := W) (D := D) (by positivity) hl hlc (P.zs_mem hB) (P.zs_mem hB') hp (L.fl p).1 (L.fl p').1
  rw [P.Hker_symm (P.zs_mem hB), P.Hker_symm (P.zs_mem hB')]
  unfold Hker Lib.Critical.kmat
  rw [← inner_sub_left, ← sub_apply]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [(Lib.Critical.bas (Lie N)).norm_eq_one, mul_one]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_).trans h1
  rw [(Lib.Critical.bas (Lie N)).norm_eq_one, mul_one]

/-- **The second derivative along the critical field** satisfies the assumptions of the resolvent calculus. -/
theorem hdata (P : Pack K W D L Sd G cM r ρB Γ Ψ) {B : lp (fun _ : Link Rc => Lie N) ∞} (hB : ‖B‖ < ρB) :
    Lib.Resolvent.HData ((YMFlow.M2.Proofs.CritCoeff.Lat.dFL L) N) (SdF N Sd) (P.Hker (P.zs B)) (Lib.Critical.decM K W D.KJ D.CQ 2) (c / 4) (cM / 2) (cUp K W D Sd cM) where
  hd := (YMFlow.M2.Proofs.CritCoeff.Lat.pdFL L)
  hS := erows_FL L P.hS
  symm := P.Hker_symm (P.zs_mem hB)
  hM := Lib.Critical.decM_nonneg K W D.KJ_nonneg D.CQ_nonneg 2
  hν := by linarith [W.c_pos]
  dec p q := (P.Hker_le (P.norm_zs hB) p q).trans (le_of_eq (by rw [show 2 * (c / 4) = c / 2 by ring]; rfl))
  hc := half_pos P.hcM
  low := P.form_lower (P.norm_zs hB)
  up := le_max_left _ _
  hcc := le_max_right _ _

end Pack

end YMFlow.M2.Proofs.CritCoeff
