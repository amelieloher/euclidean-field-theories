module

public import YMFlow.M3.Proofs.Annulus.LineMain
public import YMFlow.Lib.Ward.Ward08
public import YMFlow.Lib.Ward.Ward09
public import YMFlow.Lib.Majorant.Majorant02

/-!
# l.annulus, helper: polynomial bounds of the lines in transport frames (B:974)

The coefficients of `F.frame` are those of the kernel transported by `Υ`, whose coefficients grow like
`(1 + |x| + |y|)⁸`: kernels of polynomial growth have frames of polynomial growth. `𝒢_R = 𝒢_2 + log(R/2)𝒢̇`
entrywise (`Lib.Ward.mk_aff`), so the frames of `𝒢_R` grow polynomially, uniformly in `R` up to `log R`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace YMFlow.M3.Proofs.Annulus

open YMFlow.Lib.Ward

variable {N : ℕ} {S S' : Type}

/-- The coefficients of the frame from those of the kernel. -/
lemma tT_frame_eq (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') (s : S) (s' : S')
    (γ β : LieIdx N) : tT (fun t => F.frame X dS dS' t s s' γ β) =
      ∑ δ, tT (fun t => Upsilon X t (dS'.pos s') (dS.pos s) γ δ) * T3.mk (fun n => F n s s' δ β) := by
  have e : (fun t => F.frame X dS dS' t s s' γ β) =
      fun t => ∑ δ, Upsilon X t (dS'.pos s') (dS.pos s) γ δ * F.eval t s s' δ β := funext fun t => Matrix.mul_apply
  rw [e, tT_sum _ _ fun δ => ((contDiff_Ups X _ _ γ δ).mul (contDiff_eval F s s' δ β)).contDiffAt]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [tT_mul (contDiff_Ups X _ _ γ δ).contDiffAt (contDiff_eval F s s' δ β).contDiffAt, tT_eval]

lemma n3_tT_Ups_le (X : Lie N) (x y : Dir → ℝ) (γ δ : LieIdx N) :
    n3 (tT fun t => Upsilon X t x y γ δ) ≤ 3 * YMFlow.Lib.Taylor.cA (adMat X) * (1 + enorm4 x + enorm4 y) ^ 8 := by
  simp only [YMFlow.Lib.SUChart.Upsilon_eq]
  refine (n3_tT_ex _ _ _ _).trans ?_
  have hx := YMFlow.Lib.Misc.enorm4_nonneg x
  have hy := YMFlow.Lib.Misc.enorm4_nonneg y
  have h1 := abs_kU_le' x y
  have h2 : (1 + enorm4 x) * (1 + enorm4 y) ≤ (1 + enorm4 x + enorm4 y) ^ 2 := by nlinarith
  have h3 : 1 + |YMFlow.Lib.Misc.kU x y| ≤ (1 + enorm4 x + enorm4 y) ^ 4 := by
    calc _ ≤ ((1 + enorm4 x) * (1 + enorm4 y)) ^ 2 := h1
      _ ≤ ((1 + enorm4 x + enorm4 y) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      _ = _ := by ring
  have h4 := pow_le_pow_left₀ (by positivity) h3 2
  have hc := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  calc 3 * (1 + |YMFlow.Lib.Misc.kU x y|) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X)
      ≤ 3 * ((1 + enorm4 x + enorm4 y) ^ 4) ^ 2 * YMFlow.Lib.Taylor.cA (adMat X) := by gcongr
    _ = _ := by ring

/-- **Frames of kernels of polynomial growth.** -/
lemma n3_frame_le (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (F : TKer N S S') {C : ℝ} {K : ℕ}
    (hF : ∀ (n : Fin 3) s s' α β, |F n s s' α β| ≤ C * (1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')) ^ K)
    (s : S) (s' : S') (γ β : LieIdx N) :
    n3 (tT fun t => F.frame X dS dS' t s s' γ β) ≤
      Fintype.card (LieIdx N) * (9 * YMFlow.Lib.Taylor.cA (adMat X) * C) *
        (1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')) ^ (K + 8) := by
  rw [tT_frame_eq]
  set P := 1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')
  have hc := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  have hb : ∀ δ, n3 (tT (fun t => Upsilon X t (dS'.pos s') (dS.pos s) γ δ) * T3.mk (fun n => F n s s' δ β)) ≤
      9 * YMFlow.Lib.Taylor.cA (adMat X) * C * P ^ (K + 8) := fun δ => by
    refine (n3_mul_le _ _).trans ?_
    have h1 := n3_tT_Ups_le X (dS'.pos s') (dS.pos s) γ δ
    have h2 : n3 (T3.mk fun n => F n s s' δ β) ≤ 3 * (C * P ^ K) := n3_le_of _ _ fun n => hF n s s' δ β
    have e : 1 + enorm4 (dS'.pos s') + enorm4 (dS.pos s) = P := by simp only [P]; ring
    rw [e] at h1
    calc _ ≤ 3 * YMFlow.Lib.Taylor.cA (adMat X) * P ^ 8 * (3 * (C * P ^ K)) :=
          mul_le_mul h1 h2 (n3_nonneg _) (by positivity)
      _ = _ := by ring
  refine (n3_sum_le _ _).trans ((Finset.sum_le_sum fun δ _ => hb δ).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Frames of an affine combination of kernels. -/
lemma tT_frame_aff (X : Lie N) (dS : SiteData S) (dS' : SiteData S') {F F₁ F₂ : TKer N S S'} (c : ℝ) (s : S)
    (s' : S') (h : ∀ α β, T3.mk (fun n => F n s s' α β) = T3.mk (fun n => F₁ n s s' α β) +
      c • T3.mk (fun n => F₂ n s s' α β)) (γ β : LieIdx N) :
    tT (fun t => F.frame X dS dS' t s s' γ β) =
      tT (fun t => F₁.frame X dS dS' t s s' γ β) + c • tT (fun t => F₂.frame X dS dS' t s s' γ β) := by
  rw [tT_frame_eq, tT_frame_eq, tT_frame_eq, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [h, mul_add, mul_smul_comm]

end YMFlow.M3.Proofs.Annulus
