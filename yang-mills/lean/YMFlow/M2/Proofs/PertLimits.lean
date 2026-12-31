module

public import YMFlow.M2.Statements.Flow
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Basics
public import YMFlow.M2.Proofs.PertLimits.One
public import YMFlow.M2.Proofs.PertLimits.KmB
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.OneStep.OneStep07
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# x.pertlimits (08:390-398, Step 7 of the proof of p.perturbative)

`W'_{m,h}`, `m ≥ 1`, and `W_{∞,h}` are the actions which l.actions assigns to the forms `D^lW_{m,h}(1)`,
`2 ≤ l ≤ 2q+3-2h`, and to their limits (x.pertconv); `W'_{0,h} = W_{0,h}` with lowered bounds. The helper files:
* `Same`: the forms `D^lW(1)` of a local action satisfy the hypotheses of l.actions;
* `Limit`: these hypotheses pass to limits and differences;
* `One`: the assigned actions for one `h`, their common bounds and the convergence of all derivatives;
* `KmB`: the bounds of part (ii) of d.admissible for `K_m` with one constant;
* `Act`, `Symm`, `Lin`, `Lin2`, `SymLA`, `Normal/`, `Gd/`, `Jf/`, `Su/`: lemmas copied from proofs of M1 and M2.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.PertLimits

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ}

/-- A common positive lower bound of finitely many positive numbers and a given one. -/
private theorem exists_rate {q : ℕ} (c₀ : ℝ) (hc₀ : 0 < c₀) (f : Fin (q + 1) → ℝ) (hf : ∀ h, 0 < f h) :
    ∃ c, 0 < c ∧ c ≤ c₀ ∧ ∀ h, c ≤ f h := by
  obtain ⟨h₀, hh⟩ := Finite.exists_min f
  exact ⟨min c₀ (f h₀), lt_min hc₀ (hf h₀), min_le_left _ _, fun h => (min_le_right _ _).trans (hh h)⟩

/-- The actions assigned to the forms and to their limits, for every `h`. -/
private theorem assigned {K : Construction N ε} (hAc : M2.Actions.Stmt N) (hDN : DerivNorm.Stmt N) {q : ℕ}
    {c : ℕ → ℝ} {Cj : ℕ → ℕ → ℝ} (W : (m : ℕ) → Fin (q + 1) → LocalAction N (c m) (Cj m)) {c₁ ν C : ℝ}
    (hc₁ : 0 < c₁) (hν : 0 < ν)
    (hconv : ∀ h l : ℕ, 1 ≤ l → l + 2 * h ≤ 2 * q + 3 → ∃ Ginf : Form N l, ∀ m : ℕ,
      Form.wnorm ν (actionForms (W m) h l) ≤ ENNReal.ofReal C ∧
        Form.wnorm ν (actionForms (W m) h l - Ginf) ≤ ENNReal.ofReal (C * Real.exp (-(c₁ * m))))
    (h : Fin (q + 1)) :
    ∃ ν' : ℝ, 0 < ν' ∧ ∃ (B : ℕ → ℝ) (V : ℕ → LocalAction N ν' B) (Vinf : LocalAction N ν' B),
      (∀ m l (hl : 1 ≤ l), l + 2 * h ≤ 2 * q + 3 → coverForm (V m).a l hl = coverForm (W m h).a l hl) ∧
      ∀ l (hl : 1 ≤ l), ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ,
        (coverForm (V m).a l hl - coverForm Vinf.a l hl).wnorm (ν' / 2) ≤
          ENNReal.ofReal (D * Real.exp (-(c₁ * m))) := by
  have hN := K.two_le_N
  have hh := h.isLt
  have hGe : ∀ m l (hl : 1 ≤ l), actionForms (W m) h l = coverForm (W m h).a l hl := fun m l hl =>
    Lib.Misc.actionForms_eq (W m) hh hl
  choose! Gi hGi using fun (l : ℕ) (x : 1 ≤ l ∧ l + 2 * (h : ℕ) ≤ 2 * q + 3) => hconv h l x.1 x.2
  have hle : C ≤ max C 0 := le_max_left _ _
  obtain ⟨ν', hν', B, V, Vinf, h1, h2⟩ := one_h hN hDN hAc (n := 2 * q + 3 - 2 * h) (by omega) hν
    (G := fun m l => actionForms (W m) h l) (Ginf := fun l => if l = 1 then 0 else Gi l)
    (C := max C 0) (c := c₁) (le_max_right _ _) hc₁
    (fun m l a b => by rw [hGe m l (by omega)]; exact coverForm_inv4 hN (W m h) l (by omega))
    (fun m => Lib.Misc.gaugeInvUpTo_congr (partLocal_of_two_le hN _ _ (W m h).toLocalTerms _ (by omega)) fun l hl _ => by
      rw [dif_pos hl, hGe m l hl])
    (fun m => by rw [hGe m 1 le_rfl]; exact Lib.OneStep.coverForm_one hDN (W m h).toLocalTerms le_rfl)
    (if_pos rfl)
    (fun m l a b => ((hGi l ⟨by omega, by omega⟩ m).1).trans (ENNReal.ofReal_le_ofReal hle))
    (fun m l a b => by
      rw [if_neg (by omega)]
      exact ((hGi l ⟨by omega, by omega⟩ m).2).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)))
  exact ⟨ν', hν', B, V, Vinf, fun m l hl hq => by rw [h1 m l hl (by omega), hGe m l hl], h2⟩

/-- (ii) depends only on `D²W_h(1)`. -/
private theorem pertLevel_congr {K : Construction N ε} {q m : ℕ} {c c' : ℝ} {Cj Cj' : ℕ → ℝ}
    {W : Fin (q + 1) → LocalAction N c Cj} {W' : Fin (q + 1) → LocalAction N c' Cj'} (hL : M2.PertLevel K q m W)
    (h : ∀ h, coverForm (W' h).a 2 one_le_two = coverForm (W h).a 2 one_le_two)
    (hS : ∃ C : ℝ, SecondDerivBounds (W' 0).toLocalTerms C) : M2.PertLevel K q m W' := by
  have hk : ∀ i, (W' i).kernel = (W i).kernel := fun i => kernel_congr _ _ (h i)
  refine ⟨fun e e' X Y => ?_, ?_, fun i hi => ?_, hS⟩
  · rw [hessian_congr (W' 0).toLocalTerms (W 0).toLocalTerms (h 0)]
    exact hL.1 e e' X Y
  · show (W' 0).kernel.HasMaxwell 1
    rw [hk 0]
    exact hL.2.1
  · show (W' i).kernel.HasMaxwell 0
    rw [hk i]
    exact hL.2.2.1 i hi

/-- **x.pertlimits** (08:390-398). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.PertConv.Stmt N ε K) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) → (_root_.YMFlow.M2.LiftAll.Stmt N ε K) → (_root_.YMFlow.M2.Actions.Stmt N) → (_root_.YMFlow.DerivNorm.Stmt N) → _root_.YMFlow.M2.PertLimits.Stmt N ε K := by
  intro N ε K hPC hKm _ hAc hDN q hq c Cj W a hL hR
  obtain ⟨c₁, ν, C, hc₁, hν, hconv, ha⟩ := hPC q hq c Cj W a hL hR
  obtain ⟨cK, CS, hcK, hS⟩ := sdb_uniform hKm
  choose f hf B V Vinf hV hD using assigned (K := K) hAc hDN W hc₁ hν hconv
  obtain ⟨c', hc', hc'0, hc'f⟩ := exists_rate (min (c 0) cK) (lt_min (W 0 0).c_pos hcK) f hf
  set Cj' : ℕ → ℝ := fun j => |Cj 0 j| + ∑ h, |B h j|
  have hB0 : ∀ j, Cj 0 j ≤ Cj' j := fun j => (le_abs_self _).trans
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hBh : ∀ h j, B h j ≤ Cj' j := fun h j => (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun h => |B h j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ h)).trans
      (le_add_of_nonneg_left (abs_nonneg _)))
  let W' : ℕ → Fin (q + 1) → LocalAction N c' Cj' := fun m h =>
    if m = 0 then Lib.Misc.lowerLA (W 0 h) Cj' hc' (hc'0.trans (min_le_left _ _)) hB0
    else Lib.Misc.lowerLA (V h m) Cj' hc' (hc'f h) (hBh h)
  let Wi : Fin (q + 1) → LocalAction N c' Cj' := fun h => Lib.Misc.lowerLA (Vinf h) Cj' hc' (hc'f h) (hBh h)
  have hW0 : ∀ h, (W' 0 h).a = (W 0 h).a := fun h => rfl
  have hWm : ∀ m h, m ≠ 0 → (W' m h).a = (V h m).a := fun m h hm => by
    simp only [W', if_neg hm]
    rfl
  have hcov : ∀ m (h : Fin (q + 1)) l (hl : 1 ≤ l), l + 2 * h ≤ 2 * q + 3 →
      coverForm (W' m h).a l hl = coverForm (W m h).a l hl := fun m h l hl hq => by
    by_cases hm : m = 0
    · subst hm; rw [hW0]
    · rw [hWm m h hm, hV h m l hl hq]
  have hcov2 : ∀ m h, coverForm (W' m h).a 2 one_le_two = coverForm (W m h).a 2 one_le_two := fun m h =>
    hcov m h 2 one_le_two (by have := h.isLt; omega)
  have hSD : ∀ m, SecondDerivBounds (W' m 0).toLocalTerms CS := fun m =>
    hS m c' Cj' (W' m 0).toLocalTerms ((kernel_congr _ _ (hcov2 m 0)).trans
      (Lib.Resolvent.kernel_eq_of_hessian K.two_le_N (W m 0).toLocalTerms _ (hL m).1)) (hc'0.trans (min_le_right _ _))
  choose! ai hai using ha
  refine ⟨c', Cj', W', Wi, ai, fun h U V _ => ?_, fun m h l hl hq' => ?_,
    fun m => pertLevel_congr (hL m) (hcov2 m) ⟨CS, hSD m⟩, ⟨CS, hSD⟩, c₁, c' / 2, hc₁, half_pos hc',
    ⟨C, fun m h h1 h2 => hai h h1 h2 m⟩, fun l hl => ?_⟩
  · unfold LocalTerms.diff
    rw [hW0]
  · by_cases hh : h < q + 1
    · rw [Lib.Misc.actionForms_eq _ hh hl, Lib.Misc.actionForms_eq _ hh hl]
      exact hcov m ⟨h, hh⟩ l hl hq'
    · unfold actionForms
      simp only [dif_neg hh]
  · choose D hD0 hD using fun h => hD h l hl
    have hfin : ∀ h, ((coverForm (W' 0 h).a l hl - coverForm (Wi h).a l hl).wnorm (c' / 2)) ≠ ⊤ := fun h =>
      ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨Lib.OneStep.wnorm_cover_ne_top hDN (W' 0 h).toLocalTerms l hl,
        Lib.OneStep.wnorm_cover_ne_top hDN (Wi h).toLocalTerms l hl⟩) (Lib.OneStep.wnorm_sub_le _ _ _)
    set T : Fin (q + 1) → ℝ := fun h => ((coverForm (W' 0 h).a l hl - coverForm (Wi h).a l hl).wnorm (c' / 2)).toReal
    have hT : ∀ h, 0 ≤ D h + T h := fun h => add_nonneg (hD0 h) ENNReal.toReal_nonneg
    refine ⟨∑ h, (D h + T h), fun m h => ?_⟩
    have hs : D h + T h ≤ ∑ h, (D h + T h) :=
      Finset.single_le_sum (f := fun h => D h + T h) (fun h _ => hT h) (Finset.mem_univ h)
    by_cases hm : m = 0
    · subst hm
      rw [← ENNReal.ofReal_toReal (hfin h)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact (le_add_of_nonneg_left (hD0 h)).trans hs
    · rw [hWm m h hm]
      refine (Lib.OneStep.wnorm_mono_Actions _ (by linarith [hc'f h])).trans ((hD h m).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)))
      exact (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hs

end YMFlow.M2.Proofs.PertLimits
