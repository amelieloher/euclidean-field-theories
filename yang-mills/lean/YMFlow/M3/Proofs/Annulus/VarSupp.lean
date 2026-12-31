module

public import YMFlow.M3.Proofs.Annulus.VarSum
public import YMFlow.M3.Proofs.Annulus.MainLines
public import YMFlow.M3.Proofs.Annulus.Zero

/-!
# l.annulus, helper: the support of the varied line (B:952)

`V_x(e,f) = 0` if `|x| < R`, `|m_e - m_f| ≤ R - 1` or `|x| > 2R`, `|m_e - m_f| ≥ 2R + 1` (the cutoff and the last
clause of l.insert). Hence the support clause of `LineHyp` for the varied graphs with `κ = 2048`.
-/

@[expose] public section

noncomputable section

open Finset

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {χ : ℝ → ℝ} {R : ℝ}

/-- The last clause of l.insert at one `R`. -/
def InsSupp (χ : ℝ → ℝ) (X : Lie N) (R : ℝ) : Prop :=
  ∀ (n : Fin 3) (e e' : Link ℤ),
    (enorm4 (midpt e - midpt e') ≤ R - 1 ∨ 2 * R + 1 ≤ enorm4 (midpt e - midpt e')) →
    ((Dker0 X).mul ((MdotKer X).cutoff ptSites linkSites (chiR χ R)) -
      ((Dker0 X).mul (MdotKer X)).cutoff linkSites linkSites (chiR χ R)) n e e' = 0

lemma GchiKer_zero {X : Lie N} (hA : InsSupp χ X R) {n : Fin 3} {e f : Link ℤ}
    (h : enorm4 (midpt e - midpt f) ≤ R - 1 ∨ 2 * R + 1 ≤ enorm4 (midpt e - midpt f)) : GchiKer χ X R n e f = 0 := by
  have h' : enorm4 (midpt f - midpt e) ≤ R - 1 ∨ 2 * R + 1 ≤ enorm4 (midpt f - midpt e) := by
    rw [← neg_sub, YMFlow.Lib.Taylor.enorm4_neg]; exact h
  have e1 := hA n e f h
  have e2 := hA n f e h'
  simp only [GchiKer, Pi.add_apply, TKer.adj, e1, e2, Matrix.transpose_zero, add_zero]

/-- **Where the varied line vanishes.** -/
lemma Vk_zero (hχ : IsCutoff χ) {X : Lie N} (hR : 2 ≤ R) (hA : InsSupp χ X R) {x : Dir → ℝ} {e f : Link ℤ}
    (h : (enorm4 x < R ∧ enorm4 (midpt e - midpt f) ≤ R - 1) ∨
      (2 * R < enorm4 x ∧ 2 * R + 1 ≤ enorm4 (midpt e - midpt f))) (n : Fin 3) : Vk χ X R x n e f = 0 := by
  have hR0 : 0 < R := by linarith
  unfold Vk
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [chiR_in hχ hR0 h1, chiR_in hχ hR0 (by linarith), GchiKer_zero hA (Or.inl h2)]
    simp
  · rw [chiR_out hχ hR0 h1, chiR_out hχ hR0 (by linarith), GchiKer_zero hA (Or.inr h2)]
    simp

/-- A product of lines vanishes if one line vanishes at its links. -/
lemma lineH_zero (X : Lie N) (G : Fin 3 → TKer N (Link ℤ) (Link ℤ)) (e f : Fin 3 → Link ℤ) (q r : Fin 3 → LieIdx N)
    (b : Fin 3) (h : ∀ n, G b n (e b) (f b) = 0) : lineH X G e f q r = 0 := by
  unfold lineH
  refine prod_eq_zero (mem_univ b) (sum_eq_zero fun γ _ => ?_)
  have h0 : (fun t => (G b).frame X linkSites linkSites t (e b) (f b) γ (r b)) = fun _ => 0 := by
    funext t
    simp [TKer.frame, TKer.eval, h]
  rw [h0, Lib.Ward.tT_const, zero_smul, mul_zero]

/-- **The support clause of `LineHyp` for the varied graphs.** -/
lemma supp_var (hχ : IsCutoff χ) {X : Lie N} (hR : 2 ≤ R) (hA : InsSupp χ X R) (b : Fin 3)
    (G : TKer N (Link ℤ) (Link ℤ)) (q r : Fin 3 → LieIdx N) (n : Fin 3) (w : WCfg)
    (hL : lineP X (fun _ => 1) (fun x => lst b (Vk χ X R x) G) q r n w ≠ 0) :
    ‖(pOf w).1‖ ≤ 2048 * (R + vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2) ∧
    (cutF χ R (pOf w) ≠ 1 → R ≤ 2048 * (vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2)) := by
  have hR0 : 0 < R := by linarith
  have hne : ¬ ∀ m, Vk χ X R (pOf w).1 m (lnkE (cfgOf w) b) (lnkF (cfgOf w) b) = 0 := by
    intro h0
    apply hL
    have : lineH X (lst b (Vk χ X R (sepL (cfgOf w))) G) (lnkE (cfgOf w)) (lnkF (cfgOf w)) q r = 0 :=
      lineH_zero X _ _ _ q r b fun m => by rw [lst_self]; exact h0 m
    simp only [lineP, this]
    show 1 * (0 : Lib.Ward.T3) n = 0
    rw [Lib.Ward.T3.zero_apply, mul_zero]
  have hnot : ¬ ((enorm4 (pOf w).1 < R ∧ enorm4 (midpt (lnkE (cfgOf w) b) - midpt (lnkF (cfgOf w) b)) ≤ R - 1) ∨
      (2 * R < enorm4 (pOf w).1 ∧ 2 * R + 1 ≤ enorm4 (midpt (lnkE (cfgOf w) b) - midpt (lnkF (cfgOf w) b)))) :=
    fun h => hne fun m => Vk_zero hχ (by linarith) hA h m
  rw [disp_eq] at hnot
  set x := (pOf w).1
  set D := vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2
  have hd := vdS_nonneg w.1.1 w.2.1.1
  have hd' := vdS_nonneg w.1.2 w.2.1.2
  have hU : enorm4 ((pOf w).2.1 b - (pOf w).2.2 b) ≤ 2 * D := by
    refine (Lib.Poly.enorm4_le _).trans ?_
    have a1 := norm_U_le w
    have a2 := norm_U'_le w
    have b1 := norm_le_pi_norm (pOf w).2.1 b
    have b2 := norm_le_pi_norm (pOf w).2.2 b
    have := norm_sub_le ((pOf w).2.1 b) ((pOf w).2.2 b)
    linarith
  have hy1 : enorm4 (x + (pOf w).2.1 b - (pOf w).2.2 b) ≤ enorm4 x + 2 * D := by
    rw [add_sub_assoc]; exact (YMFlow.Lib.Taylor.enorm4_add_le _ _).trans (by linarith)
  have hy2 : enorm4 x ≤ enorm4 (x + (pOf w).2.1 b - (pOf w).2.2 b) + 2 * D := by
    have := YMFlow.Lib.Taylor.enorm4_add_le (x + (pOf w).2.1 b - (pOf w).2.2 b)
      (-((pOf w).2.1 b - (pOf w).2.2 b))
    rw [YMFlow.Lib.Taylor.enorm4_neg] at this
    have e : x + (pOf w).2.1 b - (pOf w).2.2 b + -((pOf w).2.1 b - (pOf w).2.2 b) = x := by abel
    rw [e] at this; linarith
  have hx0 := YMFlow.Lib.Misc.enorm4_nonneg x
  have hxn := YMFlow.Lib.Poly.norm_le_enorm4 x
  refine ⟨?_, fun hcut => ?_⟩
  · by_cases h2 : 2 * R < enorm4 x
    · have : enorm4 (x + (pOf w).2.1 b - (pOf w).2.2 b) < 2 * R + 1 := by
        by_contra h3; exact hnot (Or.inr ⟨h2, not_lt.1 h3⟩)
      nlinarith
    · nlinarith
  · by_cases h1 : R / 4 ≤ enorm4 x
    · by_cases h2 : enorm4 x ≤ 4 * R
      · exact large_of_cutF_ne hχ hR0 h1 h2 hcut
      · have : enorm4 (x + (pOf w).2.1 b - (pOf w).2.2 b) < 2 * R + 1 := by
          by_contra h3; exact hnot (Or.inr ⟨by linarith, not_lt.1 h3⟩)
        linarith
    · have : R - 1 < enorm4 (x + (pOf w).2.1 b - (pOf w).2.2 b) := by
        by_contra h3; exact hnot (Or.inl ⟨by linarith, not_lt.1 h3⟩)
      linarith

end YMFlow.M3.Proofs.Annulus
