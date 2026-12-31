module

public import YMFlow.M2.Proofs.PertLimits.Limit
public import YMFlow.M2.Statements.Flow
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.OneStep.OneStep07

/-!
# x.pertlimits, helper: the local actions assigned to a convergent sequence of forms (08:390-396)

For one `h`: the actions which l.actions assigns to the forms `G_m` and to their limits have common bounds, and their
derivatives of every order converge exponentially fast, by the linearity of the assignment and M1 DerivNorm (1).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.PertLimits

open YMFlow Filter Topology
open scoped ENNReal NNReal

variable {N : ℕ}

/-- The conclusion of l.actions for one degree `n`, one map `Φ` and the rates `ν`, `ν'`. -/
def ActConcl (n : ℕ) (Φ : ((l : ℕ) → Form N l) →ₗ[ℝ] (Finset (Link ℤ) → Field ℤ (SU N) → ℝ)) (ν ν' : ℝ)
    (Cφ : ℕ → ℝ) : Prop :=
  ∀ F : (l : ℕ) → Form N l,
    (∀ l, 2 ≤ l → l ≤ n → (F l).IsSymm ∧ (F l).TransInv ∧ (F l).SymInv ∧ (F l).ConjInv ∧ (F l).wnorm ν ≠ ⊤) →
    GaugeInvUpTo n (fun l => if l = 1 then 0 else F l) →
    (∃ W : LocalAction N ν' (fun j => Cφ j * (⨆ l ∈ Finset.Icc 2 n, (F l).wnorm ν).toReal), W.a = Φ F) ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), 2 ≤ l → l ≤ n → coverForm (Φ F) l hl = F l

/-- l.actions for forms of norm at most `B`, with constants linear in `B`. -/
theorem act_bound {n : ℕ} {Φ : ((l : ℕ) → Form N l) →ₗ[ℝ] (Finset (Link ℤ) → Field ℤ (SU N) → ℝ)} {ν ν' : ℝ}
    {Cφ : ℕ → ℝ} (hν' : 0 < ν') (hA : ActConcl n Φ ν ν' Cφ) (F : (l : ℕ) → Form N l)
    (hF : ∀ l, 2 ≤ l → l ≤ n → Inv4 (F l)) (hg : GaugeInvUpTo n F) (h1 : F 1 = 0) {B : ℝ} (hB : 0 ≤ B)
    (hFB : ∀ l, 2 ≤ l → l ≤ n → (F l).wnorm ν ≤ ENNReal.ofReal B) :
    (∃ W : LocalAction N ν' (fun j => |Cφ j| * B), W.a = Φ F) ∧
      ∀ (l : ℕ) (hl : 1 ≤ l), 2 ≤ l → l ≤ n → coverForm (Φ F) l hl = F l := by
  obtain ⟨⟨W, hW⟩, heq⟩ := hA F (fun l a b => ⟨(hF l a b).1, (hF l a b).2.1, (hF l a b).2.2.1, (hF l a b).2.2.2,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hFB l a b)⟩) (Lib.Misc.gaugeInvUpTo_congr hg fun l _ _ => by
      split_ifs with h
      · subst h; exact h1
      · rfl)
  have hsup : (⨆ l ∈ Finset.Icc 2 n, (F l).wnorm ν).toReal ≤ B :=
    ENNReal.toReal_le_of_le_ofReal hB (iSup₂_le fun l hl => by
      rw [Finset.mem_Icc] at hl; exact hFB l hl.1 hl.2)
  refine ⟨⟨Lib.Misc.lowerLA W _ hν' le_rfl fun j => ?_, hW⟩, heq⟩
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) ENNReal.toReal_nonneg).trans
    (mul_le_mul_of_nonneg_left hsup (abs_nonneg _))

/-- M1 DerivNorm (1) for a local action. -/
theorem wnorm_cover_le (hDN : DerivNorm.Stmt N) (l : ℕ) (hl : 1 ≤ l) {ν : ℝ} (hν : 0 < ν) :
    ∃ CD : ℝ, 0 < CD ∧ ∀ (Cj : ℕ → ℝ) (W : LocalAction N ν Cj),
      (coverForm W.a l hl).wnorm (ν / 2) ≤ ENNReal.ofReal (CD * Cj l) := by
  obtain ⟨CD, hCD, hD⟩ := hDN.1 l hl ν hν
  refine ⟨CD, hCD, fun Cj W => ?_⟩
  have hw : DerivNorm.weight W.a ν l ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (W.summable l)
  refine (hD W.a W.dep (fun X U => (W.smooth X U).of_le (by exact_mod_cast le_top)) hw).2.trans ?_
  rw [ENNReal.ofReal_mul hCD.le]
  gcongr
  exact W.summable l

/-- **One `h`.** -/
theorem one_h (hN : 2 ≤ N) (hDN : DerivNorm.Stmt N) (hAc : M2.Actions.Stmt N) {n : ℕ} (hn : 2 ≤ n) {ν : ℝ}
    (hν : 0 < ν) {G : ℕ → (l : ℕ) → Form N l} {Ginf : (l : ℕ) → Form N l} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hG : ∀ m l, 2 ≤ l → l ≤ n → Inv4 (G m l)) (hg : ∀ m, GaugeInvUpTo n (G m)) (hG1 : ∀ m, G m 1 = 0)
    (hi1 : Ginf 1 = 0) (hb : ∀ m l, 2 ≤ l → l ≤ n → (G m l).wnorm ν ≤ ENNReal.ofReal C)
    (hr : ∀ (m l : ℕ), 2 ≤ l → l ≤ n → (G m l - Ginf l).wnorm ν ≤ ENNReal.ofReal (C * Real.exp (-(c * m)))) :
    ∃ ν' : ℝ, 0 < ν' ∧ ∃ (B : ℕ → ℝ) (V : ℕ → LocalAction N ν' B) (Vinf : LocalAction N ν' B),
      (∀ m l (hl : 1 ≤ l), l ≤ n → coverForm (V m).a l hl = G m l) ∧
      ∀ l (hl : 1 ≤ l), ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ,
        (coverForm (V m).a l hl - coverForm Vinf.a l hl).wnorm (ν' / 2) ≤
          ENNReal.ofReal (D * Real.exp (-(c * m))) := by
  obtain ⟨Φ, -, hΦ⟩ := hAc n hn
  obtain ⟨ν', hν', Cφ, hA⟩ := hΦ ν hν
  have hA : ActConcl n Φ ν ν' Cφ := hA
  have htend : ∀ l, 1 ≤ l → l ≤ n → FTends (fun m => G m l) (Ginf l) := fun l h1 h2 => by
    by_cases hl : l = 1
    · subst hl
      intro es
      simp only [hG1, hi1]
      exact tendsto_const_nhds
    · exact fTends_of_wnorm (by omega) hc hC fun m => hr m l (by omega) h2
  have hgi : GaugeInvUpTo n Ginf := gaugeInv_lim hN hg htend
  have hGi : ∀ l, 2 ≤ l → l ≤ n → Inv4 (Ginf l) := fun l h1 h2 =>
    (htend l (by omega) h2).inv4 fun m => hG m l h1 h2
  have hbi : ∀ l, 2 ≤ l → l ≤ n → (Ginf l).wnorm ν ≤ ENNReal.ofReal (2 * C) := fun l h1 h2 => by
    have e : Ginf l = G 0 l - (G 0 l - Ginf l) := by abel
    rw [e, two_mul, ENNReal.ofReal_add hC hC]
    refine (Lib.OneStep.wnorm_sub_le _ _ ν).trans (add_le_add (hb 0 l h1 h2) ((hr 0 l h1 h2).trans ?_))
    simp
  have k1 := fun m => act_bound hν' hA (G m) (hG m) (hg m) (hG1 m) (B := 2 * C) (by positivity)
    fun l h1 h2 => (hb m l h1 h2).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have k2 := act_bound hν' hA Ginf hGi hgi hi1 (B := 2 * C) (by positivity) hbi
  have k3 := fun m : ℕ => act_bound hν' hA (G m - Ginf) (fun l h1 h2 => (hG m l h1 h2).sub (hGi l h1 h2))
    (gaugeInv_sub hN (hg m) hgi) (by simp [hG1, hi1]) (B := C * Real.exp (-(c * m))) (by positivity)
    fun l h1 h2 => hr m l h1 h2
  choose V hV using fun m => (k1 m).1
  obtain ⟨Vinf, hVi⟩ := k2.1
  refine ⟨ν', hν', _, V, Vinf, fun m l hl h2 => ?_, fun l hl => ?_⟩
  · by_cases h1 : l = 1
    · subst h1
      rw [Lib.OneStep.coverForm_one hDN (V m).toLocalTerms, hG1]
    · rw [hV]
      exact (k1 m).2 l hl (by omega) h2
  · obtain ⟨CD, hCD, hD⟩ := wnorm_cover_le hDN l hl hν'
    refine ⟨CD * (|Cφ l| * C), by positivity, fun m => ?_⟩
    obtain ⟨R, hR⟩ := (k3 m).1
    rw [← Lib.OneStep.coverForm_sub hl (Lib.OneStep.mem_coverSub (V m).toLocalTerms hl) (Lib.OneStep.mem_coverSub Vinf.toLocalTerms hl), hV, hVi,
      ← map_sub, ← hR]
    refine (hD _ R).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    ring

end YMFlow.M2.Proofs.PertLimits
