module

public import YMFlow.M3.Proofs.Reduction.Mm
public import YMFlow.Lib.Ward.PH1

/-!
# l.reduction, helper: the lines of the fundamental solutions

`𝒟` and `𝒦` are the vertices of `vZ` (`vD_eq`, `vK_eq`), hence decay faster than every power; products with `𝒟*`
converge (`nn_adj`), and the lines `𝒢_R`, `𝒩_R` are affine in `log R` with the slopes `𝒢̇`, `𝒩̇`
(`g_aff`, `n_aff`) and of polynomial growth.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

theorem vK_eq (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (X : Lie N) :
    (Lib.Ward.vZ W0 W1 X).K = Lib.Ward.tl (Kker W0 X).lab := by
  funext i j
  refine Lib.Ward.T3.ext fun n => ?_
  show Lib.Ward.tT (Lib.Ward.PhL W0 X [i, j]) n = (Kker W0 X).entFF i j n
  rw [congrFun (Lib.Ward.Kker_fun W0 X i j) n, Lib.Ward.tT_apply]
  rfl

theorem decK (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁) (X : Lie N) :
    Lib.Ward.DecL (fun p : FLab N => midpt p.1) (fun p : FLab N => midpt p.1) (Lib.Ward.tl (Kker W0 X).lab) := by
  have h := str_zero W0 W1 X
  rw [← vK_eq W0 W1 X]
  exact Lib.Ward.decL_of_dec h.wF h.K

theorem contDiff_sdot (X : Lie N) (x : Dir → ℝ) (γ β : LieIdx N) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t => Sdot X t x γ β) := by
  simp only [Sdot, zfrak, smul_mul_smul, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem mm_smul_left {α β γ : Type} (c : ℝ) (A : α → β → Lib.Ward.T3) (B : β → γ → Lib.Ward.T3) :
    Lib.Ward.mm (fun a b => c • A a b) B = fun a c' => c • Lib.Ward.mm A B a c' := by
  funext a c'; unfold Lib.Ward.mm
  simp only [smul_mul_assoc]
  exact tsum_const_smul'' c

section Fund

variable {W0 : LocalTerms N c₀ Cj₀} {X : Lie N} {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)}
  (hF : IsFundSol W0 X G S)
include hF

/-- **`𝒢_R = 𝒢_2 + log(R/2)𝒢̇`.** -/
theorem g_aff {R : ℝ} (hR : 2 ≤ R) :
    Lib.Ward.tl (G R).labFF = fun a b => Lib.Ward.tl (G 2).labFF a b + Real.log (R / 2) • Lib.Ward.tl (GdotKer X).labFF a b := by
  funext a b
  exact Lib.Ward.mk_aff X linkSites linkSites G (fun t e e' => Gdot X t e.2 e'.2 (midpt e - midpt e'))
    (fun _ _ _ _ => (Lib.Ward.contDiff_gdot _ _ _ _ _ _).contDiffAt) (fun R hR j s s' α β => (hF.2.2 R hR j).1 s s' α β) hR
    a.1 b.1 a.2 b.2

theorem s_aff {R : ℝ} (hR : 2 ≤ R) :
    Lib.Ward.tl (S R).lab = fun a b => Lib.Ward.tl (S 2).lab a b +
      Real.log (R / 2) • Lib.Ward.tl (TKer.ofFrame X ptSites ptSites fun t x x' => Sdot X t (ptR x - ptR x')).lab a b := by
  funext a b
  exact Lib.Ward.mk_aff X ptSites ptSites S (fun t x x' => Sdot X t (ptR x - ptR x'))
    (fun _ _ _ _ => (contDiff_sdot _ _ _ _).contDiffAt) (fun R hR j s s' α β => (hF.2.2 R hR j).2 s s' α β) hR
    a.1 b.1 a.2 b.2

/-- **`𝒩_R = 𝒩_2 + log(R/2)𝒩̇`.** -/
theorem n_aff {R : ℝ} (hR : 2 ≤ R) :
    Lib.Ward.tl (nOf X (S R)).labGF = fun a b => Lib.Ward.tl (nOf X (S 2)).labGF a b + Real.log (R / 2) • Lib.Ward.tl (NdotKer X).labGF a b := by
  have e : Lib.Ward.tl (NdotKer X).labGF = Lib.Ward.mm (Lib.Ward.tl (TKer.ofFrame X ptSites ptSites fun t x x' => Sdot X t (ptR x - ptR x')).lab)
      (Lib.Ward.tl (Dker0 X).adj.lab) := (Lib.Ward.nn_adj _ X).mul_lab
  rw [Lib.Ward.nOf_lab, Lib.Ward.nOf_lab, e, s_aff hF hR, Lib.Ward.mm_add_left (fun a c => Lib.Ward.Sm.of_le ((Lib.Ward.nn_adj _ X) a c) fun b => Lib.Ward.n3_mul_le _ _)
    fun a c => Sm.congr' ((Lib.Ward.Sm.of_le ((Lib.Ward.nn_adj (TKer.ofFrame X ptSites ptSites fun t x x' => Sdot X t (ptR x - ptR x')) X)
      a c) fun b => Lib.Ward.n3_mul_le _ _).smul (Real.log (R / 2))) fun b => (smul_mul_assoc _ _ _).symm, mm_smul_left]

end Fund

end YMFlow.M3.Proofs.Reduction
