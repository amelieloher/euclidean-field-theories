module

public import YMFlow.M2.Proofs.Remainder.RemG
public import YMFlow.Paper.Defs.Perturbative
public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import YMFlow.Defs.Deriv
public import YMFlow.Defs.Symmetry
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.Lattice
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Tactic.Ring
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import YMFlow.Paper.Defs.S9
public import YMFlow.M2.Proofs.Remainder.EvLocal
public import YMFlow.Lib.OneStep.XU1
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exponential
import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs07
public import YMFlow.Lib.OneStep.XS1
import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.OneStep.OneStep06
import YMFlow.Lib.OneStep.OneStep12
public import YMFlow.Defs.LocalTerms
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.PJ3
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.OneStep.OneStep04

/-!
# The differences `g_i(V) - g_i(U)` at finitely different fields are summable

If every link `e` lies in the supports of terms whose sups `‖g_i‖_∞` have a finite sum, the differences
at fields which differ on a finite set `D` are summable: a term which does not read `D` has difference
`0`, the others are bounded by `2 Σ_{e ∈ D} [e ∈ Z_i] ‖g_i‖_∞`. For the local blocks the sum over the
terms containing `e` is at most `|κ| Σ_Y |Y| ‖a_Y‖_∞` (M1 `swap_shift`), for the E-block it is bounded
by the count of `ECount` and `E_bound` at `j = 0`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Remainder

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `‖f‖_∞` in `[0, ∞]`. -/
def S0 {R : Type} (f : Field R (SU N) → ℝ) : ℝ≥0∞ := ⨆ U, (‖f U‖₊ : ℝ≥0∞)

theorem le_S0 {R : Type} (f : Field R (SU N) → ℝ) (U : Field R (SU N)) :
    (‖f U‖₊ : ℝ≥0∞) ≤ S0 f :=
  le_iSup (fun U => (‖f U‖₊ : ℝ≥0∞)) U

theorem S0_le_supDeriv {R : Type} [CommRing R] [DecidableEq R] (f : Field R (SU N) → ℝ)
    (Z : Finset (Link R)) : S0 f ≤ supDeriv f Z 0 := by
  refine iSup_le fun U => ?_
  refine le_trans (le_of_eq ?_) (le_iSup (fun U => (‖derivX f Z U 0‖₊ : ℝ≥0∞)) U)
  congr 1
  ext
  simp only [coe_nnnorm, derivX, norm_iteratedFDeriv_zero, Lib.Graphs.chart_zero]

theorem S0_const_mul_le {R : Type} (f : Field R (SU N) → ℝ) (κ : ℝ) :
    S0 (fun V => κ * f V) ≤ ENNReal.ofReal |κ| * S0 f := by
  refine iSup_le fun U => ?_
  have e1 : ((‖κ‖₊ : ℝ≥0∞)) = ENNReal.ofReal |κ| := Real.enorm_eq_ofReal_abs κ
  rw [nnnorm_mul, ENNReal.coe_mul, e1]
  exact mul_le_mul' le_rfl (le_S0 f U)

theorem S0_comp_le {R R' : Type} (f : Field R (SU N) → ℝ) (φ : Field R' (SU N) → Field R (SU N)) :
    S0 (fun V => f (φ V)) ≤ S0 f :=
  iSup_le fun U => le_S0 f (φ U)

/-- Summability of the differences from the local finiteness of the sups. -/
theorem summable_diff {ι : Type} (g : ι → Field ℤ (SU N) → ℝ) (Z : ι → Finset (Link ℤ))
    (hdep : ∀ i, DependsOn (g i) (Z i : Set (Link ℤ)))
    (hloc : ∀ e, ∑' i, (if e ∈ Z i then S0 (g i) else 0) ≠ ⊤) {U V : Field ℤ (SU N)}
    (hUV : FinDiff U V) : Summable fun i => g i V - g i U := by
  classical
  set D := hUV.toFinset
  set B : ι → ℝ≥0∞ := fun i => 2 * ∑ e ∈ D, (if e ∈ Z i then S0 (g i) else 0)
  have hB : ∀ i, ENNReal.ofReal |g i V - g i U| ≤ B i := by
    intro i
    by_cases h : ∃ e ∈ D, e ∈ Z i
    · obtain ⟨e, heD, heZ⟩ := h
      have h1 : ENNReal.ofReal |g i V - g i U| ≤ 2 * S0 (g i) := by
        rw [← Real.enorm_eq_ofReal_abs]
        refine (enorm_sub_le).trans ?_
        rw [two_mul]
        exact add_le_add (le_S0 _ V) (le_S0 _ U)
      refine h1.trans (mul_le_mul' le_rfl ?_)
      have := Finset.single_le_sum (f := fun e => if e ∈ Z i then S0 (g i) else 0)
        (fun _ _ => bot_le) heD
      simpa only [if_pos heZ] using this
    · push Not at h
      have : g i V = g i U := hdep i V U fun e he => by
        by_contra hne
        exact h e ((Set.Finite.mem_toFinset hUV).2 (Ne.symm hne)) he
      rw [this, sub_self, abs_zero, ENNReal.ofReal_zero]
      exact bot_le
  have hfin : ∑' i, B i ≠ ⊤ := by
    simp only [B]
    rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact ENNReal.mul_ne_top (by norm_num) (ENNReal.sum_ne_top.2 fun e _ => hloc e)
  refine Summable.of_norm_bounded (ENNReal.summable_toReal hfin) fun i => ?_
  rw [Real.norm_eq_abs]
  have := hB i
  rwa [← ENNReal.ofReal_toReal (ENNReal.ne_top_of_tsum_ne_top hfin i),
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at this

/-- Local finiteness for a local block `κ a_Y ∘ θ_x`. -/
theorem locFin_W {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) (κ : ℝ) (e : Link ℤ) :
    ∑' t : Pt ℤ × Finset (Link ℤ), (if e ∈ shiftLinks t.1 t.2 then
      S0 (fun V => κ * W.a t.2 (translate t.1 V)) else 0) ≠ ⊤ := by
  set Ψ : Finset (Link ℤ) → ℝ≥0∞ := fun Y => ENNReal.ofReal |κ| * cNorm (W.a Y) Y 0
  have h1 : ∀ t : Pt ℤ × Finset (Link ℤ), (if e ∈ shiftLinks t.1 t.2 then
      S0 (fun V => κ * W.a t.2 (translate t.1 V)) else 0) ≤
      if e ∈ shiftLinks t.1 t.2 then Ψ t.2 else 0 := by
    intro t
    split_ifs
    · refine (S0_const_mul_le _ κ).trans (mul_le_mul' le_rfl ?_)
      refine (S0_comp_le (W.a t.2) (translate t.1)).trans ((S0_le_supDeriv _ t.2).trans ?_)
      exact le_iSup₂ (f := fun i (_ : i ∈ Finset.range 1) => supDeriv (W.a t.2) t.2 i) 0
        (by simp)
    · exact le_rfl
  refine ne_top_of_le_ne_top ?_ ((ENNReal.tsum_le_tsum h1).trans
    ((ENNReal.tsum_prod' (f := fun t : Pt ℤ × Finset (Link ℤ) =>
      if e ∈ shiftLinks t.1 t.2 then Ψ t.2 else 0)).le.trans (Lib.OneStep.swap_shift e Ψ)))
  have hs := Lib.Graphs.summable_card_pow_mul W 1 0
  have e1 : ∀ Y : Finset (Link ℤ), (Y.card : ℝ≥0∞) * Ψ Y =
      ENNReal.ofReal |κ| * ENNReal.ofReal ((Y.card : ℝ) ^ 1 * (cNorm (W.a Y) Y 0).toReal) := by
    intro Y
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (Lib.OneStep.cNorm_ne_top W Y 0), pow_one,
      ENNReal.ofReal_natCast]
    ring
  simp only [e1, ENNReal.tsum_mul_left]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun Y => by positivity) hs]
  exact ENNReal.ofReal_ne_top

/-- Local finiteness for the E-block. -/
theorem locFin_E (F : Flow K) (m : ℕ) (hm : F.Def m) (e : Link ℤ) :
    ∑' i : Lib.Misc.EIdx F m, (if e ∈ Lib.Misc.eT F m i then S0 (Lib.Misc.eG F m hm i) else 0) ≠ ⊤ := by
  have hβ := (F.adm m hm).three_le
  set w : Finset (Link (Torus (F.side m))) → ℝ≥0∞ := fun X => S0 ((F.adm m hm).E X)
  have h1 : ∀ i : Lib.Misc.EIdx F m, (if e ∈ Lib.Misc.eT F m i then S0 (Lib.Misc.eG F m hm i) else 0) ≤
      ENNReal.ofReal (Lib.Misc.eCoef F m i) * (if e ∈ Lib.Misc.eT F m i then w i.1.2.1 else 0) := by
    intro i
    split_ifs
    · refine (S0_const_mul_le _ _).trans ?_
      rw [abs_of_nonneg (Lib.Misc.eCoef_nonneg F m i)]
      exact mul_le_mul' le_rfl (S0_comp_le ((F.adm m hm).E i.1.2.1)
        (fun V => ((i.1.1.toSym : Sym ℤ).pull V) ∘ Lib.Misc.phiL i.2.1 i.2.2))
    · simp
  have hB : ∀ e' : Link (Torus (F.side m)),
      ∑ X ∈ Finset.univ.filter (fun X => e' ∈ X), w X ≤ ENNReal.ofReal (F.βs m ^ (-1 - K.c)) := by
    intro e'
    refine le_trans (Finset.sum_le_sum fun X _ => ?_) ((F.adm m hm).E_bound e' 0 (by norm_num))
    refine (S0_le_supDeriv _ X).trans (le_mul_of_one_le_left bot_le ?_)
    rw [pow_zero, mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by
      have := (F.adm m hm).W.c_pos
      positivity))
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
    ((ENNReal.tsum_le_tsum h1).trans (Lib.Misc.e_count F m e w _ hB))

/-- Local finiteness for the terms of `𝓡_m`. -/
theorem locFin_rem (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') (e : Link ℤ) :
    ∑' i, (if e ∈ remZ F m q i then S0 (remG F m hm q W i) else 0) ≠ ⊤ := by
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable]
  refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.add_ne_top.2 ⟨locFin_E F m hm e, ?_⟩⟩
  · have := locFin_W (wLT F m hm) (F.βs m) e
    rwa [wLT_a] at this
  rw [ENNReal.tsum_prod', tsum_fintype]
  refine ENNReal.sum_ne_top.2 fun h _ => ?_
  have := locFin_W (W h).toLocalTerms (-(F.βs m ^ ((1 : ℝ) - h))) e
  simp only [neg_mul] at this
  exact this

theorem summable_rem (F : Flow K) (m : ℕ) (hm : F.Def m) {c' : ℝ} {Cj' : ℕ → ℝ} (q : ℕ)
    (W : Fin (q + 1) → LocalAction N c' Cj') {U V : Field ℤ (SU N)} (hUV : FinDiff U V) :
    Summable fun i => remG F m hm q W i V - remG F m hm q W i U :=
  summable_diff _ _ (remG_dep F m hm q W) (locFin_rem F m hm q W) hUV

end YMFlow.M2.Proofs.Remainder
