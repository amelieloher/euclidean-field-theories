module

public import YMFlow.M2.Proofs.FormalTorus.PU.Rec
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Statements.Laws
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Projection
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.M2.Statements.Heat
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.M1.Defs.Nodes
public import YMFlow.Paper.Defs.S8Heat
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import YMFlow.Paper.Defs.S8
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Defs.GaussStep
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Majorant.Majorant01
public import YMFlow.Lib.Majorant.Majorant04
public import YMFlow.Lib.Torus.Torus10
import YMFlow.Lib.Torus.Torus11
public import YMFlow.Lib.Torus.Torus14

/-!
# x.formaltorus, helper: the kernels of the torus as period sums, and the period error

`Γ_per = perGammaZ` is `gammaT` read on `ℤ⁴`; `Γ, J` project to `gammaT, jmapT` (`Proj`); `Γ_per` is bounded and
`|Γ_per - Γ|(x, y) ≤ C e^{-κ L_f} e^{κ(|x| + |y|)}`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.FormalTorus.TB

open YMFlow YMFlow.M2 FZ PU

variable {N : ℕ} {ε : ℝ}

theorem tsum_pk {S : Type} (P : S → Prop) (F : S → ℝ) : ∑' s, pk (P s) (F s) = ∑' s : {s // P s}, F s.1 := by
  classical
  rw [show (∑' s : {s // P s}, F s.1) = ∑' s : ({s | P s} : Set S), F s from rfl, tsum_subtype]
  refine tsum_congr fun s => ?_
  by_cases h : P s
  · rw [pk_pos h, Set.indicator_of_mem (show s ∈ {s | P s} from h)]
  · rw [pk_neg h, Set.indicator_of_notMem (show s ∉ {s | P s} from h)]

/-- The projection of the free fine links of `ℤ⁴` to the fine links of the torus. -/
def qFi (b : ℕ) (Lf : ℕ+) (x : FineZ b) : Link (Torus Lf) := projLink Lf x.1

theorem exists_shift (L : ℕ+) {e e' : Link ℤ} (h : projLink L e' = projLink L e) :
    ∃ v : Pt ℤ, e' = (e.1 + (L : ℤ) • v, e.2) := by
  have hd : ∀ k, ((L : ℕ) : ℤ) ∣ e'.1 k - e.1 k := fun k => by
    have h1 : ((e'.1 k : ℤ) : ZMod L) = ((e.1 k : ℤ) : ZMod L) := congrFun (congrArg Prod.fst h) k
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1.symm
  choose v hv using hd
  have h2 : e'.2 = e.2 := by
    have h3 := congrArg Prod.snd h
    exact h3
  refine ⟨v, Prod.ext (funext fun k => ?_) h2⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [hv k]

theorem shift_injective (L : ℕ+) (e : Link ℤ) :
    Injective fun v : Pt ℤ => ((e.1 + (L : ℤ) • v, e.2) : Link ℤ) := by
  intro v v' h
  funext k
  have h1 := congrFun (congrArg Prod.fst h) k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at h1
  exact mul_left_cancel₀ (Int.natCast_ne_zero.2 (PNat.ne_zero L)) h1

/-- The free links over the link of `y` are its translates by the periods. -/
def overE (b : ℕ) (Lc Lf : ℕ+) (hb : b ∣ (Lf : ℕ)) (y : FineZ b) :
    Pt ℤ ≃ {y' : FineZ b // projLink Lf y'.1 = projLink Lf y.1} :=
  Equiv.ofBijective (fun v => ⟨Lib.Torus.fineShift b Lc Lf hb v y, Lib.Torus.TB.projLink_add Lf y.1 v⟩)
    ⟨fun _ _ h => shift_injective Lf y.1 (congrArg (fun z => z.1.1) h), fun y' => by
      obtain ⟨v, hv⟩ := exists_shift Lf y'.2
      exact ⟨v, Subtype.ext (Subtype.ext hv.symm)⟩⟩

section Kernels

variable (K : Construction N ε) (Kq : Kern) {Lc Lf : ℕ+} (hL : (Lf : ℕ) = K.b * Lc)
  (hΓT : ∀ e e' : Link ℤ, gammaT K.params Lc Lf Kq (projLink Lf e) (projLink Lf e') =
    ∑' v : Pt ℤ, Kq.gamma K.params e (e'.1 + (Lf : ℤ) • v, e'.2))
include hL hΓT

theorem perGamma_eq (x y : FineZ K.b) :
    perGammaZ K Kq Lf x y = gammaT K.params Lc Lf Kq (qFi K.b Lf x) (qFi K.b Lf y) := by
  have hb : K.b ∣ (Lf : ℕ) := ⟨Lc, hL⟩
  unfold perGammaZ qFi
  rw [hΓT, ← (overE K.b Lc Lf hb y).tsum_eq]
  rfl

theorem proj_K (hJT : ∀ e f : Link ℤ, jmapT K.params Lc Lf Kq (projLink Lf e) (projLink Lc f) =
      ∑' v : Pt ℤ, Kq.jmap K.params e (f.1 + (Lc : ℤ) • v, f.2)) :
    Proj (qFi K.b Lf) (projLink Lc) (gammaZ K Kq) (perGammaZ K Kq Lf) (jZ K Kq) (gammaT K.params Lc Lf Kq)
      (jmapT K.params Lc Lf Kq) where
  hΓe := perGamma_eq K Kq hL hΓT
  hΓ x y' := by
    have hb : K.b ∣ (Lf : ℕ) := ⟨Lc, hL⟩
    by_cases ht : inTreeT K.b y'
    · have h0 : ∀ y : FineZ K.b, ¬ qFi K.b Lf y = y' := fun y h =>
        y.2 ((Lib.Torus.inTree_iff_inTreeT hb y.1).2 (by rw [show projLink Lf y.1 = y' from h]; exact ht))
      simp only [pk_neg (h0 _), tsum_zero]
      unfold gammaT
      rw [dif_neg fun h => h.2 ht]
    · obtain ⟨y0, rfl⟩ : ∃ y0 : FineZ K.b, qFi K.b Lf y0 = y' :=
        ⟨⟨liftLink y', ht⟩, Prod.ext (Lib.Torus.proj_liftPt y'.1) rfl⟩
      rw [tsum_pk]
      exact perGamma_eq K Kq hL hΓT x y0
  hJ x c' := by
    rw [tsum_pk, show (∑' c : {c // projLink Lc c = c'}, jZ K Kq x c.1) =
      ∑' c : (projLink Lc ⁻¹' {c'}), jZ K Kq x c.1 from rfl, ← (fibreEquiv Lc c').tsum_eq]
    have hy : projLink Lc (liftLink c') = c' := Prod.ext (Lib.Torus.proj_liftPt c'.1) rfl
    have e := hJT x.1 (liftLink c')
    rw [hy] at e
    exact e.symm

end Kernels

section Bounds

variable (K : Construction N ε) (Kq : Kern) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
  (hΓ : ∀ e e', |Kq.gamma K.params e e'| ≤ C * Real.exp (-(c * ldist e e')))
include hc hC hΓ

theorem gamma_row (x : FineZ K.b) (P : FineZ K.b → Prop) :
    ∑' y : {y // P y}, ‖gammaZ K Kq x y.1‖ₑ ≤ Lib.Majorant.mGc c C := by
  have h := Lib.Majorant.rowG (b := K.b) (ν := 0) hc hC (by linarith) x
  refine le_trans (ENNReal.tsum_le_tsum fun y => Lib.Majorant.gam_dom K Kq hΓ x y.1) (le_trans ?_ h)
  refine le_trans (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (Lib.Majorant.Gm K.b c C x)) ?_
  exact le_of_eq (tsum_congr fun y => by simp)

theorem per_summable (Lf : ℕ+) (x y : FineZ K.b) :
    Summable fun y' : {y' : FineZ K.b // projLink Lf y'.1 = projLink Lf y.1} => |gammaZ K Kq x y'.1| :=
  Lib.Majorant.summable_abs_of_enorm _ _ (fun _ => le_rfl) (ne_top_of_le_ne_top (Lib.Majorant.mGc_ne_top c C) (gamma_row K Kq hc hC hΓ x _))

theorem per_bound (Lf : ℕ+) (x y : FineZ K.b) : |perGammaZ K Kq Lf x y| ≤ (Lib.Majorant.mGc c C).toReal := by
  rw [← Real.norm_eq_abs, ← Lib.Majorant.enorm_le_iff_norm_le_toReal (Lib.Majorant.mGc_ne_top c C)]
  exact (Lib.Majorant.enorm_tsum_le_of fun _ => le_rfl).trans (gamma_row K Kq hc hC hΓ x _)

omit hc hC hΓ in
/-- Two different links over the same link of the torus have distance at least the period. -/
theorem per_dist (Lf : ℕ+) {y y' : Link ℤ} (h : projLink Lf y' = projLink Lf y) (hne : y' ≠ y) :
    (Lf : ℕ) ≤ pdist y'.1 y.1 := by
  obtain ⟨v, rfl⟩ := exists_shift Lf h
  have hv : ∃ k, v k ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hne (Prod.ext (funext fun k => by simp [h0 k]) rfl)
  obtain ⟨k, hk⟩ := hv
  refine le_trans ?_ (Lib.LatticeSym.natAbs_le_pdist _ _ k)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 hk)

/-- The period error. -/
theorem per_err (Lf : ℕ+) {κ : ℝ} (hκ : 0 ≤ κ) (hκc : κ ≤ c / 2) (x y : FineZ K.b) :
    ‖perGammaZ K Kq Lf x y - gammaZ K Kq x y‖ₑ ≤ Lib.Majorant.mGc c C * ENNReal.ofReal (Real.exp (-(κ * (Lf : ℝ)))) *
      ENNReal.ofReal (Real.exp (κ * ((pdist x.1.1 0 + pdist y.1.1 0 : ℕ) : ℝ))) := by
  classical
  let O := {y' : FineZ K.b // projLink Lf y'.1 = projLink Lf y.1}
  let y0 : O := ⟨y, rfl⟩
  have hs := (per_summable K Kq hc hC hΓ Lf x y).of_abs
  have e1 : perGammaZ K Kq Lf x y - gammaZ K Kq x y = ∑' y' : O, if y' = y0 then 0 else gammaZ K Kq x y'.1 := by
    unfold perGammaZ
    rw [hs.tsum_eq_add_tsum_ite y0]
    simp [y0, O]
  set E := ENNReal.ofReal (Real.exp (-(κ * (Lf : ℝ)))) *
    ENNReal.ofReal (Real.exp (κ * ((pdist x.1.1 0 + pdist y.1.1 0 : ℕ) : ℝ)))
  have h1 : ∀ y' : O, ‖(if y' = y0 then 0 else gammaZ K Kq x y'.1 : ℝ)‖ₑ ≤
      E * (ENNReal.ofReal (Real.exp (κ * pdist x.1.1 y'.1.1.1)) * Lib.Majorant.Gm K.b c C x y'.1) := fun y' => by
    split_ifs with hy
    · simp
    · have hne : y'.1.1 ≠ y.1 := fun h => hy (Subtype.ext (Subtype.ext h))
      have d1 := per_dist Lf y'.2 hne
      have d2 := pdist_triangle y'.1.1.1 x.1.1 y.1.1
      have d3 := pdist_triangle x.1.1 0 y.1.1
      rw [Lib.LatticeSym.pdist_comm' y'.1.1.1 x.1.1] at d2
      rw [Lib.LatticeSym.pdist_comm' 0 y.1.1] at d3
      have hone : 1 ≤ E * ENNReal.ofReal (Real.exp (κ * pdist x.1.1 y'.1.1.1)) := by
        show 1 ≤ ENNReal.ofReal (Real.exp (-(κ * (Lf : ℝ)))) *
          ENNReal.ofReal (Real.exp (κ * ((pdist x.1.1 0 + pdist y.1.1 0 : ℕ) : ℝ))) *
            ENNReal.ofReal (Real.exp (κ * pdist x.1.1 y'.1.1.1))
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add,
          ← Real.exp_add, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
        have : (Lf : ℝ) ≤ ((pdist x.1.1 0 + pdist y.1.1 0 : ℕ) : ℝ) + pdist x.1.1 y'.1.1.1 := by
          exact_mod_cast (by omega : (Lf : ℕ) ≤ pdist x.1.1 0 + pdist y.1.1 0 + pdist x.1.1 y'.1.1.1)
        nlinarith
      rw [← mul_assoc]
      exact (Lib.Majorant.gam_dom K Kq hΓ x y'.1).trans (le_mul_of_one_le_left zero_le hone)
  rw [e1]
  refine (Lib.Majorant.enorm_tsum_le_of h1).trans ?_
  rw [ENNReal.tsum_mul_left, mul_assoc (Lib.Majorant.mGc c C), mul_comm (Lib.Majorant.mGc c C)]
  refine mul_le_mul_right ?_ E
  refine le_trans ?_ (Lib.Majorant.rowG (b := K.b) (ν := κ) hc hC hκc x)
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun y' : O => y'.1) Subtype.val_injective
    fun y' : FineZ K.b => ENNReal.ofReal (Real.exp (κ * pdist x.1.1 y'.1.1)) * Lib.Majorant.Gm K.b c C x y'

end Bounds

end YMFlow.M2.Proofs.FormalTorus.TB
