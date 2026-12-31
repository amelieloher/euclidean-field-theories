module

public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Basics
public import YMFlow.M2.Proofs.Actions.Mono
public import YMFlow.M1.Defs.Common
public import YMFlow.M1.Defs.Family
public import YMFlow.Defs.Field
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import YMFlow.Defs.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YMFlow.Defs.LocalTerms
public import YMFlow.M1.Defs.Nodes
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import YMFlow.Paper.Defs.Perturbative
public import YMFlow.Paper.Defs.S6
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.Haar.Haar06
import YMFlow.Lib.LatticeSym.LatticeSym04
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.Misc.Misc32
public import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.OneStep.OneStep05
import YMFlow.Lib.OneStep.OneStep07
import YMFlow.Lib.OneStep.OneStep09
import YMFlow.Lib.OneStep.OneStep10
import YMFlow.Lib.OneStep.OneStep11
import YMFlow.Lib.SUChart.SUChart04

/-!
# l.actions (Lemma 8.1)

The local action is built degree by degree (08:53-55): `G 2 = 0` and
`G (k+1) = G k + normalize(A_k(F_k - D^k G k))`, with `A_k` the linear map of l.completion, `normalize`
M1's normalization (centering and averaging over the point symmetries, which keeps the cover forms of
invariant forms and makes the family point-symmetric, so that the sum is a `LocalAction`), and `D^k` a linear
extension of the cover form (`Lin.lean`). `Φ = G (n+1)`. For admissible `F` the stage `G k F` is a family of
local terms with a rate `ν_k` and the constants `C_k j · max_l ‖F_l‖_ν`, and its cover forms of the orders
`2 ≤ m < k` are `F_m`. In the step, `F_k - D^k G k F` vanishes on gradients by x.gaugeobs (PartObs at the order
`k`, with the gauge invariance of `(0, F_2, …)` up to the order `k` from that up to `n`, `Mono.lean`, and that of
the cover forms from PartLocal), and its norm with the rate `min(ν, ν_k/2)` is bounded by M1 (e.derivnorm).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Actions

open YMFlow
open scoped ENNReal

variable {N : ℕ}

/-! ## The construction -/

/-- The map of l.completion in the degree `k` (`0` below `2`). -/
def compMap (hC : _root_.YMFlow.M2.Completion.Stmt N) (k : ℕ) : Form N k →ₗ[ℝ] Lib.OneStep.Fam N :=
  if h : 2 ≤ k then Classical.choose (hC k h) else 0

/-- The linear cover form of the order `k` (`0` in the order `0`). -/
def cfz (N k : ℕ) : Lib.OneStep.Fam N →ₗ[ℝ] Form N k := if h : 1 ≤ k then Lib.Misc.cf N k h else 0

/-- The stages `G k` of the construction. -/
def stage (hC : _root_.YMFlow.M2.Completion.Stmt N) : ℕ → (((l : ℕ) → Form N l) →ₗ[ℝ] Lib.OneStep.Fam N)
  | 0 => 0
  | k + 1 => stage hC k + Lib.OneStep.normL ∘ₗ compMap hC k ∘ₗ
      (LinearMap.proj (R := ℝ) (φ := fun l => Form N l) k - cfz N k ∘ₗ stage hC k)

theorem stage_succ (hC : _root_.YMFlow.M2.Completion.Stmt N) (k : ℕ) (F : (l : ℕ) → Form N l) :
    stage hC (k + 1) F = stage hC k F + normalizeFamily (compMap hC k (F k - cfz N k (stage hC k F))) := by
  simp only [stage, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.proj_apply]
  rfl

theorem normalize_zero : normalizeFamily (0 : Lib.OneStep.Fam N) = 0 := (Lib.OneStep.normL (N := N)).map_zero

theorem stage_two (hC : _root_.YMFlow.M2.Completion.Stmt N) (F : (l : ℕ) → Form N l) :
    stage hC 2 F = 0 := by
  rw [stage_succ, stage_succ]
  simp [compMap, stage, normalize_zero]

theorem stage_congr (hC : _root_.YMFlow.M2.Completion.Stmt N) {n : ℕ} {F F' : (l : ℕ) → Form N l}
    (h : ∀ l, 2 ≤ l → l ≤ n → F l = F' l) : ∀ k, k ≤ n + 1 → stage hC k F = stage hC k F'
  | 0, _ => rfl
  | k + 1, hk => by
    rw [stage_succ, stage_succ, stage_congr hC h k (by omega)]
    by_cases h2 : 2 ≤ k
    · rw [h k h2 (by omega)]
    · simp [compMap, h2]

/-! ## The invariant of the induction -/

/-- The hypotheses of l.actions on `F` for the order `n` and the rate `ν`. -/
def Adm (n : ℕ) (ν : ℝ) (F : (l : ℕ) → Form N l) : Prop :=
  (∀ l, 2 ≤ l → l ≤ n → (F l).IsSymm ∧ (F l).TransInv ∧ (F l).SymInv ∧ (F l).ConjInv ∧
    (F l).wnorm ν ≠ ⊤) ∧ GaugeInvUpTo n (fun l => if l = 1 then 0 else F l)

/-- `max_{2 ≤ l ≤ n} ‖F_l‖_ν`. -/
def Mx (n : ℕ) (ν : ℝ) (F : (l : ℕ) → Form N l) : ℝ :=
  (⨆ l ∈ Finset.Icc 2 n, (F l).wnorm ν).toReal

/-- The stage `k`: local terms with the rate `ν'` and the constants `C j · Mx`, point-symmetric, vanishing at
`1`, with the cover forms `F_m` for `2 ≤ m < k`. -/
def Inv (hC : _root_.YMFlow.M2.Completion.Stmt N) (n : ℕ) (ν : ℝ) (k : ℕ) (ν' : ℝ) (C : ℕ → ℝ) :
    Prop :=
  ∀ F : (l : ℕ) → Form N l, Adm n ν F →
    ∃ W : LocalTerms N ν' (fun j => C j * Mx n ν F), W.a = stage hC k F ∧ Lib.OneStep.PtSym W.a ∧
      (∀ X, W.a X 1 = 0) ∧ ∀ (m : ℕ) (hm : 1 ≤ m), 2 ≤ m → m < k → coverForm W.a m hm = F m

theorem wnorm_le_Mx {n : ℕ} {ν : ℝ} {F : (l : ℕ) → Form N l} (hF : Adm n ν F) {l : ℕ} (h2 : 2 ≤ l)
    (hln : l ≤ n) : (F l).wnorm ν ≤ ENNReal.ofReal (Mx n ν F) := by
  have hfin : (⨆ l ∈ Finset.Icc 2 n, (F l).wnorm ν) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun l hl => ?_)
      (iSup₂_le fun l hl => Finset.single_le_sum (f := fun l => (F l).wnorm ν)
        (fun _ _ => bot_le) hl)
    rw [Finset.mem_Icc] at hl
    exact (hF.1 l hl.1 hl.2).2.2.2.2
  rw [Mx, ENNReal.ofReal_toReal hfin]
  exact le_iSup₂ (f := fun l (_ : l ∈ Finset.Icc 2 n) => (F l).wnorm ν) l
    (Finset.mem_Icc.2 ⟨h2, hln⟩)

theorem inv_two (hC : _root_.YMFlow.M2.Completion.Stmt N) (n : ℕ) {ν : ℝ} (hν : 0 < ν) :
    Inv hC n ν 2 ν (fun _ => 0) := by
  intro F _
  refine ⟨Lib.Misc.lowerLT (Lib.Misc.zeroLT (N := N) hν) _ hν le_rfl (fun j => by simp), ?_, fun _ _ _ => rfl,
    fun _ => rfl, fun m _ h2 h3 => absurd h3 (by omega)⟩
  rw [stage_two]
  rfl

/-! ## The step -/

/-- The bound of `F_k - D^k a` with the rate `min(ν, ν_k/2)` (M1 (e.derivnorm)). -/
theorem diff_bound {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {ν νk : ℝ} {Ck : ℕ → ℝ} (hCk : ∀ j, 0 ≤ Ck j) {D : ℝ} (hDpos : 0 < D)
    (hDb : ∀ a : Lib.OneStep.Fam N, (∀ X, DependsOn (a X) (X : Set (Link ℤ))) →
      (∀ X, IsCk (k : WithTop ℕ∞) (a X) X) → _root_.YMFlow.DerivNorm.weight a νk k ≠ ⊤ →
      (∀ es, CoverFormSummable a k es) ∧
        (coverForm a k (by omega)).wnorm (νk / 2) ≤
          ENNReal.ofReal D * _root_.YMFlow.DerivNorm.weight a νk k)
    {F : (l : ℕ) → Form N l} (hF : Adm n ν F) (W : LocalTerms N νk (fun j => Ck j * Mx n ν F)) :
    (F k - coverForm W.a k (by omega)).wnorm (min ν (νk / 2)) ≤
      ENNReal.ofReal ((1 + D * Ck k) * Mx n ν F) := by
  have hM0 : 0 ≤ Mx n ν F := ENNReal.toReal_nonneg
  have hw : _root_.YMFlow.DerivNorm.weight W.a νk k ≤ ENNReal.ofReal (Ck k * Mx n ν F) :=
    W.summable k
  have hcov := (hDb W.a W.dep (fun X U => (W.smooth X U).of_le (by exact_mod_cast le_top))
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw)).2
  have h1 : (F k).wnorm (min ν (νk / 2)) ≤ ENNReal.ofReal (Mx n ν F) :=
    (Lib.OneStep.wnorm_mono_Actions (F k) (min_le_left _ _)).trans (wnorm_le_Mx hF hk hkn)
  have h2 : (coverForm W.a k (by omega)).wnorm (min ν (νk / 2)) ≤
      ENNReal.ofReal (D * (Ck k * Mx n ν F)) := by
    refine (Lib.OneStep.wnorm_mono_Actions _ (min_le_right _ _)).trans (hcov.trans ?_)
    rw [ENNReal.ofReal_mul hDpos.le]
    gcongr
  have hC0 : 0 ≤ D * (Ck k * Mx n ν F) := mul_nonneg hDpos.le (mul_nonneg (hCk k) hM0)
  refine (Lib.OneStep.wnorm_sub_le _ _ _).trans ((add_le_add h1 h2).trans ?_)
  rw [← ENNReal.ofReal_add hM0 hC0]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- `F_k - D^k a` vanishes on gradients (x.gaugeobs at the order `k`, 08:53). -/
theorem diff_vanishes (hG : _root_.YMFlow.M2.GaugeDiff.Stmt N) (hD : _root_.YMFlow.DerivNorm.Stmt N)
    {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {ν c : ℝ} {Cj : ℕ → ℝ} {F : (l : ℕ) → Form N l}
    (hF : Adm n ν F) (W : LocalTerms N c Cj)
    (hW : ∀ (m : ℕ) (hm : 1 ≤ m), 2 ≤ m → m < k → coverForm W.a m hm = F m) :
    (F k - coverForm W.a k (by omega)).VanishesOnGrad := by
  have h := hG.2 k (by omega) (fun l => if l = 1 then 0 else F l)
    (fun l => if hl : 1 ≤ l then coverForm W.a l hl else 0)
    (gaugeInvUpTo_mono hF.2 (by omega) hkn) (hG.1 c Cj W k (by omega)) (fun l hl1 hlk => by
      by_cases h1 : l = 1
      · subst h1
        rw [if_pos rfl, dif_pos le_rfl]
        exact ((hD.2 W.a W.dep (fun X U => (W.smooth X U).of_le (by exact_mod_cast le_top))
          W.gauge).1).symm
      · rw [if_neg h1, dif_pos hl1, hW l hl1 (by omega) hlk])
  have e1 : (if k = 1 then (0 : Form N k) else F k) = F k := if_neg (by omega)
  have e2 : (if hl : 1 ≤ k then coverForm W.a k hl else 0) = coverForm W.a k (by omega) :=
    dif_pos (by omega)
  rw [e1, e2] at h
  exact h

theorem compMap_eq (hC : _root_.YMFlow.M2.Completion.Stmt N) {k : ℕ} (hk : 2 ≤ k) :
    compMap hC k = Classical.choose (hC k hk) := dif_pos hk

theorem cfz_eq {k : ℕ} (hk : 1 ≤ k) : cfz N k = Lib.Misc.cf N k hk := dif_pos hk

/-- The constants of the step: `C_k j M + 2 e^{ν₂} Cs_j h ≤ (C_k j + 2 e^{ν₂} Cs_j (1 + D C_k k)) M`. -/
theorem step_const {Ckj Cskj e D Ckk M h : ℝ} (he : 0 ≤ e) (hCs : 0 ≤ Cskj)
    (hh : h ≤ (1 + D * Ckk) * M) : Ckj * M + 2 * e * (Cskj * h) ≤
      (Ckj + 2 * e * (Cskj * (1 + D * Ckk))) * M := by
  have := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * e * Cskj by positivity)
  nlinarith

/-- The cover forms of the next stage. -/
theorem step_cover {k : ℕ} (hk1 : 1 ≤ k) {c₁ c₂ : ℝ} {C₁ C₂ : ℕ → ℝ} (W : LocalTerms N c₁ C₁)
    (W2 : LocalTerms N c₂ C₂) {F : (l : ℕ) → Form N l}
    (hWcov : ∀ (m : ℕ) (hm : 1 ≤ m), 2 ≤ m → m < k → coverForm W.a m hm = F m)
    (hW2low : ∀ (m : ℕ) (hm : 1 ≤ m), m < k → coverForm W2.a m hm = 0)
    (hW2top : coverForm W2.a k hk1 = F k - coverForm W.a k hk1)
    (hS : (F k - coverForm W.a k hk1).SymInv) :
    ∀ (m : ℕ) (hm : 1 ≤ m), 2 ≤ m → m < k + 1 →
      coverForm (W.a + normalizeFamily W2.a) m hm = F m := by
  intro m hm h2 hmk
  rw [← Lib.OneStep.normLT_a, Lib.OneStep.coverForm_add hm (Lib.OneStep.mem_coverSub W hm) (Lib.OneStep.mem_coverSub _ hm), Lib.OneStep.normLT_a,
    Lib.OneStep.coverForm_normalize_avg W2 m hm]
  rcases Nat.lt_or_ge m k with hlt | hge
  · rw [hWcov m hm h2 hlt, hW2low m hm hlt, Lib.OneStep.avgForm_zero, add_zero]
  · obtain rfl : m = k := by omega
    rw [hW2top, Lib.OneStep.avgForm_eq _ hS, add_sub_cancel]

/-- **The step** `k → k + 1` (08:53-55). -/
theorem inv_step (hC : _root_.YMFlow.M2.Completion.Stmt N) (hG : _root_.YMFlow.M2.GaugeDiff.Stmt N)
    (hD : _root_.YMFlow.DerivNorm.Stmt N) {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) {ν νk : ℝ}
    (hν : 0 < ν) (hνk : 0 < νk) {Ck : ℕ → ℝ} (hCk : ∀ j, 0 ≤ Ck j) (hI : Inv hC n ν k νk Ck) :
    ∃ ν' : ℝ, 0 < ν' ∧ ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ Inv hC n ν (k + 1) ν' C := by
  obtain ⟨D, hDpos, hDb⟩ := hD.1 k (by omega) νk hνk
  have hμ : 0 < min ν (νk / 2) := lt_min hν (by positivity)
  obtain ⟨ν₂, hν₂, Cs, hCs, hA⟩ := Classical.choose_spec (hC k hk) (min ν (νk / 2)) hμ
  refine ⟨min νk ν₂, lt_min hνk hν₂, fun j => Ck j + 2 * Real.exp ν₂ * (Cs j * (1 + D * Ck k)),
    fun j => by have := hCk j; have := (hCs j).le; have := hCk k; positivity, fun F hF => ?_⟩
  obtain ⟨W, hWa, hWP, hWflat, hWcov⟩ := hI F hF
  have hk1 : 1 ≤ k := by omega
  have hb := diff_bound hk hkn hCk hDpos hDb hF W
  have hM0 : 0 ≤ Mx n ν F := ENNReal.toReal_nonneg
  have hHr : ((F k - coverForm W.a k hk1).wnorm (min ν (νk / 2))).toReal ≤ (1 + D * Ck k) * Mx n ν F :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by have := hCk k; positivity) hM0) hb
  obtain ⟨hF1, hF2, hF3, hF4, -⟩ := hF.1 k hk hkn
  have hS : (F k - coverForm W.a k hk1).SymInv := Lib.Misc.symInv_sub hF3 (Lib.OneStep.coverForm_symInv W hWP hWflat hk1)
  have hsymm : (coverForm W.a k hk1).IsSymm := by
    have := (hG.1 _ _ W k hk1).2.1 k hk1 le_rfl
    have e : (fun l => if hl : 1 ≤ l then coverForm W.a l hl else 0) k = coverForm W.a k hk1 :=
      dif_pos hk1
    rwa [e] at this
  obtain ⟨W2, hW2a, -, hW2low, hW2top⟩ := hA (F k - coverForm W.a k hk1) (Lib.Misc.isSymm_sub hF1 hsymm)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb) (diff_vanishes hG hD hk hkn hF W hWcov)
    (Lib.Misc.transInv_sub hF2 (Lib.OneStep.coverForm_transInv W.a W.dep k hk1)) hS
    (Lib.Haar.conjInv_sub hF4 (Lib.Haar.coverForm_conjInv W hk1))
  have hpos2 : ∀ j, 0 ≤ 2 * Real.exp ν₂ *
      (Cs j * ((F k - coverForm W.a k hk1).wnorm (min ν (νk / 2))).toReal) :=
    fun j => by have := (hCs j).le; positivity
  refine ⟨Lib.Misc.lowerLT (Lib.SUChart.addLT W (Lib.OneStep.normLT W2.toLocalTerms) (fun j => mul_nonneg (hCk j) hM0) hpos2) _
    (lt_min hνk hν₂) le_rfl (fun j => step_const (Real.exp_pos ν₂).le (hCs j).le hHr), ?_,
    Lib.OneStep.ptSym_add hWP (Lib.OneStep.ptSym_normalize _), fun X => ?_,
    step_cover hk1 W W2.toLocalTerms hWcov hW2low hW2top hS⟩
  · show W.a + normalizeFamily W2.a = stage hC (k + 1) F
    rw [stage_succ, ← hWa, cfz_eq hk1, Lib.Misc.cf_eq hk1 (Lib.OneStep.mem_coverSub W hk1), compMap_eq hC hk, ← hW2a]
  · show W.a X 1 + normalizeFamily W2.a X 1 = 0
    rw [hWflat, Lib.LatticeSym.normalize_one, add_zero]

/-- The stages `2 ≤ k ≤ n + 1`. -/
theorem exists_inv (hC : _root_.YMFlow.M2.Completion.Stmt N) (hG : _root_.YMFlow.M2.GaugeDiff.Stmt N)
    (hD : _root_.YMFlow.DerivNorm.Stmt N) {n : ℕ} {ν : ℝ} (hν : 0 < ν) :
    ∀ k, 2 ≤ k → k ≤ n + 1 → ∃ ν' : ℝ, 0 < ν' ∧ ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ Inv hC n ν k ν' C := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact fun _ => ⟨ν, hν, fun _ => 0, fun _ => le_rfl, inv_two hC n hν⟩
  | succ k hk ih =>
    intro hkn
    obtain ⟨νk, hνk, Ck, hCk, hI⟩ := ih (by omega)
    exact inv_step hC hG hD hk (by omega) hν hνk hCk hI

/-- **l.actions** (Lemma 8.1, 08:42-56). -/
theorem proof : ∀ (N : ℕ), (_root_.YMFlow.M2.Completion.Stmt N) → (_root_.YMFlow.M2.GaugeDiff.Stmt N) →
    (_root_.YMFlow.M2.NormEquiv.Stmt N) → (_root_.YMFlow.DerivNorm.Stmt N) →
    _root_.YMFlow.M2.Actions.Stmt N := by
  intro N hC hG _ hD n hn
  refine ⟨stage hC (n + 1), fun F F' h => stage_congr hC h (n + 1) le_rfl, fun ν hν => ?_⟩
  obtain ⟨ν', hν', C, -, hI⟩ := exists_inv hC hG hD (n := n) hν (n + 1) (by omega) le_rfl
  refine ⟨ν', hν', C, fun F hF1 hF2 => ?_⟩
  obtain ⟨W, hWa, hWP, hWflat, hWcov⟩ := hI F ⟨hF1, hF2⟩
  refine ⟨⟨Lib.OneStep.toLA W hWP hWflat, hWa⟩, fun l hl h2 hln => ?_⟩
  rw [← hWa]
  exact hWcov l hl h2 (by omega)

end YMFlow.M2.Proofs.Actions
