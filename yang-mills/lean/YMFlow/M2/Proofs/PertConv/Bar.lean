module

public import YMFlow.M2.Proofs.PertConv.Base
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.OneStep.OneStep07
import YMFlow.Lib.OneStep.OneStep09
import YMFlow.Lib.SUChart.SUChart04

/-!
# x.pertconv, helper: the forms `Ḡ_m` (08:348-352)

For `l ≥ 3`, `Ḡ_m = D^lW̄_m(1)` with `W̄_m = Φ(G_{m,h,2},…,G_{m,h,l-1})` the local action of l.actions
(`n = l - 1`, linear in the forms). It converges with `G_{m,h,l'}`, `l' < l` (l.actions, M1 DerivNorm (1),
linearity of `Φ`), it is symmetric and translation invariant, and `G_{m,h,l} - Ḡ_m` vanishes on gradients
(x.gaugeobs).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ} {ε : ℝ}

namespace Setup

variable {K : Construction N ε} (S : Setup N ε K)

/-- The differences of two levels are gauge invariant up to every order (the local terms
`W_{n,h} - W_{m,h}`). -/
theorem G_gauge_sub (n m h k : ℕ) (hk : 1 ≤ k) :
    GaugeInvUpTo k fun l => S.G n h l - S.G m h l := by
  by_cases hh : h < S.q + 1
  · set A := Lib.Misc.posLT (S.W n ⟨h, hh⟩).toLocalTerms
    set B := Lib.Misc.smulLT (Lib.Misc.posLT (S.W m ⟨h, hh⟩).toLocalTerms) (-1)
    have hA : ∀ j, 0 ≤ max (S.Cj n j) 0 := fun j => le_max_right _ _
    have hB : ∀ j, 0 ≤ ‖(-1 : ℝ)‖ * max (S.Cj m j) 0 := fun j => by positivity
    refine Lib.Misc.gaugeInvUpTo_congr (S.hGD.1 _ _ (Lib.SUChart.addLT A B hA hB) k hk) fun l hl _ => ?_
    simp only [dif_pos hl]
    have e : (Lib.SUChart.addLT A B hA hB).a = A.a + B.a := rfl
    rw [e, Lib.OneStep.coverForm_add hl (Lib.OneStep.mem_coverSub A hl) (Lib.OneStep.mem_coverSub B hl)]
    have eB : B.a = (-1 : ℝ) • (S.W m ⟨h, hh⟩).a := rfl
    rw [eB, Lib.OneStep.coverForm_smul hl (-1) (Lib.OneStep.mem_coverSub (S.W m ⟨h, hh⟩).toLocalTerms hl)]
    rw [G, G, Lib.Misc.actionForms_eq _ hh hl, Lib.Misc.actionForms_eq _ hh hl]
    show coverForm (S.W n ⟨h, hh⟩).a l hl + (-1 : ℝ) • _ = _
    rw [neg_one_smul ℝ (coverForm (S.W m ⟨h, hh⟩).a l hl), ← sub_eq_add_neg]
  · refine Lib.Misc.gaugeInvUpTo_congr (zero_gauge S.hGD.1 k hk) fun l hl _ => ?_
    rw [S.G_big n h l hh, S.G_big m h l hh, sub_zero]

end Setup

/-- What l.actions and M1 DerivNorm give for one family. -/
theorem actions_one (hDN : DerivNorm.Stmt N) (hPL : M2.GaugeDiff.PartLocal N) {n : ℕ} (hn : 2 ≤ n) (Φ : ((l : ℕ) → Form N l) →ₗ[ℝ] (Finset (Link ℤ) → Field ℤ (SU N) → ℝ))
    {ν ν' : ℝ} {Cφ : ℕ → ℝ} {CD : ℝ} (hCD : 0 < CD)
    (hD : ∀ a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ,
      (∀ X, DependsOn (a X) (X : Set (Link ℤ))) → (∀ X, IsCk ((n + 1 : ℕ) : WithTop ℕ∞) (a X) X) →
      DerivNorm.weight a ν' (n + 1) ≠ ⊤ →
      (∀ es, CoverFormSummable a (n + 1) es) ∧
        (coverForm a (n + 1) (by omega)).wnorm (ν' / 2) ≤ ENNReal.ofReal CD * DerivNorm.weight a ν' (n + 1))
    (hA : ∀ F : (l : ℕ) → Form N l,
      (∀ l, 2 ≤ l → l ≤ n → (F l).IsSymm ∧ (F l).TransInv ∧ (F l).SymInv ∧ (F l).ConjInv ∧
        (F l).wnorm ν ≠ ⊤) →
      GaugeInvUpTo n (fun l => if l = 1 then 0 else F l) →
      (∃ W : LocalAction N ν' (fun j => Cφ j * (⨆ l ∈ Finset.Icc 2 n, (F l).wnorm ν).toReal),
          W.a = Φ F) ∧
        ∀ (l : ℕ) (hl : 1 ≤ l), 2 ≤ l → l ≤ n → coverForm (Φ F) l hl = F l)
    (F : (l : ℕ) → Form N l)
    (hF : ∀ l, 2 ≤ l → l ≤ n → (F l).IsSymm ∧ (F l).TransInv ∧ (F l).SymInv ∧ (F l).ConjInv)
    (hg : GaugeInvUpTo n (fun l => if l = 1 then 0 else F l)) {B : ℝ} (hB : 0 ≤ B)
    (hFB : ∀ l, 2 ≤ l → l ≤ n → (F l).wnorm ν ≤ ENNReal.ofReal B) :
    (coverForm (Φ F) (n + 1) (by omega)).wnorm (ν' / 2) ≤
        ENNReal.ofReal (CD * |Cφ (n + 1)| * B) ∧
      Φ F ∈ Lib.OneStep.coverSub N (n + 1) ∧ (∀ (l : ℕ) (hl : 1 ≤ l), 2 ≤ l → l ≤ n → coverForm (Φ F) l hl = F l) ∧
      GaugeInvUpTo (n + 1) (fun l => if hl : 1 ≤ l then coverForm (Φ F) l hl else 0) ∧
      (coverForm (Φ F) (n + 1) (by omega)).TransInv ∧ coverForm (Φ F) 1 le_rfl = 0 := by
  obtain ⟨⟨W, hW⟩, heq⟩ := hA F (fun l h1 h2 => ⟨(hF l h1 h2).1, (hF l h1 h2).2.1, (hF l h1 h2).2.2.1,
    (hF l h1 h2).2.2.2, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFB l h1 h2)⟩) hg
  have hw : DerivNorm.weight W.a ν' (n + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (W.summable (n + 1))
  have hb := (hD W.a W.dep (fun X U => (W.smooth X U).of_le (by exact_mod_cast le_top)) hw).2
  have hsup : (⨆ l ∈ Finset.Icc 2 n, (F l).wnorm ν).toReal ≤ B :=
    ENNReal.toReal_le_of_le_ofReal hB (iSup₂_le fun l hl => by
      rw [Finset.mem_Icc] at hl; exact hFB l hl.1 hl.2)
  rw [← hW]
  refine ⟨hb.trans ?_, Lib.OneStep.mem_coverSub W.toLocalTerms (by omega), fun l hl h2 hn' => ?_,
    hPL _ _ W.toLocalTerms (n + 1) (by omega), Lib.OneStep.coverForm_transInv _ W.dep _ _,
    Lib.OneStep.coverForm_one hDN W.toLocalTerms le_rfl⟩
  · refine (mul_le_mul_right (W.summable (n + 1)) _).trans ?_
    rw [← ENNReal.ofReal_mul hCD.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hs0 : 0 ≤ (⨆ l ∈ Finset.Icc 2 n, (F l).wnorm ν).toReal := ENNReal.toReal_nonneg
    have h1 : Cφ (n + 1) * (⨆ l ∈ Finset.Icc 2 n, (F l).wnorm ν).toReal ≤ |Cφ (n + 1)| * B :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hs0).trans
        (mul_le_mul_of_nonneg_left hsup (abs_nonneg _))
    calc CD * (Cφ (n + 1) * (⨆ l ∈ Finset.Icc 2 n, (F l).wnorm ν).toReal) ≤ CD * (|Cφ (n + 1)| * B) :=
          mul_le_mul_of_nonneg_left h1 hCD.le
      _ = _ := by ring
  · rw [hW]; exact heq l hl h2 hn'

end YMFlow.M2.Proofs.PertConv
