module

public import YMFlow.M2.Proofs.PertConv.Bar
import YMFlow.Lib.Haar.Haar02
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.OneStep.OneStep07

/-!
# x.pertconv, helper: `Ḡ_m` converges, and `G_{m,h,l} - Ḡ_m` vanishes on gradients (08:348-352)
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ} {ε : ℝ}

namespace Setup

variable {K : Construction N ε} (S : Setup N ε K)

theorem G_gauge' (m h n : ℕ) (hn : 1 ≤ n) : GaugeInvUpTo n fun l => if l = 1 then 0 else S.G m h l :=
  Lib.Misc.gaugeInvUpTo_congr (S.G_gauge m h n hn) fun l _ _ => by
    split_ifs with h1
    · subst h1; exact S.G_one m h
    · rfl

theorem G_gauge_sub' (n' m h n : ℕ) (hn : 1 ≤ n) :
    GaugeInvUpTo n fun l => if l = 1 then 0 else S.G n' h l - S.G m h l :=
  Lib.Misc.gaugeInvUpTo_congr (S.G_gauge_sub n' m h n hn) fun l _ _ => by
    split_ifs with h1
    · subst h1; rw [S.G_one, S.G_one, sub_self]
    · rfl

/-- **The forms `Ḡ_m`** for the degree `n + 1 ≥ 3`. -/
theorem bar_three (h n : ℕ) (hn : 2 ≤ n) {ν : ℝ} (hν : 0 < ν)
    (hIH : ∀ l, 2 ≤ l → l ≤ n → ConvF ν fun m => S.G m h l) :
    ∃ Gb : ℕ → (l : ℕ) → Form N l, (∃ ν', 0 < ν' ∧ ConvF ν' fun m => Gb m (n + 1)) ∧
      (∀ m, (Gb m (n + 1)).IsSymm ∧ (Gb m (n + 1)).TransInv) ∧
      ∀ m, (S.G m h (n + 1) - Gb m (n + 1)).VanishesOnGrad := by
  obtain ⟨Φ, -, hΦ⟩ := S.hAc n hn
  obtain ⟨ν', hν', Cφ, hA⟩ := hΦ ν hν
  obtain ⟨CD, hCD, hD⟩ := S.hDN.1 (n + 1) (by omega) ν' hν'
  obtain ⟨Cg, cg, hCg, hcg, hgood⟩ := common_goodF (Finset.Icc 2 n) (d := fun l => l)
    (fun l m => S.G m h l) fun l hl => by rw [Finset.mem_Icc] at hl; exact hIH l hl.1 hl.2
  have hg : ∀ l, 2 ≤ l → l ≤ n → GoodF ν Cg cg fun m => S.G m h l := fun l h1 h2 =>
    hgood l (Finset.mem_Icc.2 ⟨h1, h2⟩)
  have key := fun F hF hgau B hB hFB =>
    actions_one S.hDN S.hGD.1 hn Φ hCD hD hA F hF hgau (B := B) hB hFB
  have hprop : ∀ m l, 2 ≤ l → l ≤ n →
      (S.G m h l).IsSymm ∧ (S.G m h l).TransInv ∧ (S.G m h l).SymInv ∧ (S.G m h l).ConjInv :=
    fun m l _ _ => ⟨S.G_symm m h l, S.G_transInv m h l, S.G_symInv m h l, S.G_conjInv m h l⟩
  have k1 := fun m => key (fun l => S.G m h l) (hprop m) (S.G_gauge' m h n (by omega)) Cg hCg
    fun l h1 h2 => (hg l h1 h2).2.1 m
  have k2 := fun m n' (hmn : m ≤ n') => key (fun l => S.G n' h l - S.G m h l)
    (fun l h1 h2 => ⟨Lib.Misc.isSymm_sub (hprop n' l h1 h2).1 (hprop m l h1 h2).1,
      Lib.Misc.transInv_sub (hprop n' l h1 h2).2.1 (hprop m l h1 h2).2.1,
      Lib.Misc.symInv_sub (hprop n' l h1 h2).2.2.1 (hprop m l h1 h2).2.2.1,
      Lib.Haar.conjInv_sub (hprop n' l h1 h2).2.2.2 (hprop m l h1 h2).2.2.2⟩)
    (S.G_gauge_sub' n' m h n (by omega)) (Cg * Real.exp (-(cg * m))) (mul_nonneg hCg (Real.exp_pos (-(cg * m))).le)
    fun l h1 h2 => (hg l h1 h2).2.2 m n' hmn
  set Fm : ℕ → (l : ℕ) → Form N l := fun m l => S.G m h l
  refine ⟨fun m l => if hl : 1 ≤ l then coverForm (Φ (Fm m)) l hl else 0, ⟨ν' / 2, by linarith,
    CD * |Cφ (n + 1)| * Cg, cg, hcg, by positivity, fun m => ?_, fun m n' hmn => ?_⟩, fun m => ?_,
    fun m => ?_⟩
  · simp only [dif_pos (show 1 ≤ n + 1 by omega)]
    exact (k1 m).1
  · simp only [dif_pos (show 1 ≤ n + 1 by omega)]
    rw [← Lib.OneStep.coverForm_sub (show 1 ≤ n + 1 by omega) (k1 n').2.1 (k1 m).2.1, ← map_sub]
    refine (k2 m n' hmn).1.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring
  · simp only [dif_pos (show 1 ≤ n + 1 by omega)]
    refine ⟨?_, (k1 m).2.2.2.2.1⟩
    have := (k1 m).2.2.2.1.2.1 (n + 1) (by omega) le_rfl
    simpa only [dif_pos (show 1 ≤ n + 1 by omega)] using this
  · have := S.hGD.2 (n + 1) (by omega) (fun l => S.G m h l)
      (fun l => if hl : 1 ≤ l then coverForm (Φ (Fm m)) l hl else 0)
      (S.G_gauge m h (n + 1) (by omega)) (k1 m).2.2.2.1 fun l h1 h2 => by
        simp only [dif_pos h1]
        by_cases hl1 : l = 1
        · subst hl1
          rw [S.G_one, (k1 m).2.2.2.2.2]
        · exact ((k1 m).2.2.1 l h1 (by omega) (by omega)).symm
    simpa using this

end Setup

end YMFlow.M2.Proofs.PertConv
