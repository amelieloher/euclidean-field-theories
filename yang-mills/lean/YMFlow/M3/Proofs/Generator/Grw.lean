module

public import YMFlow.M3.Proofs.Generator.Mn

/-!
# l.generator, helper: polynomial growth of the kernels given in transport frames
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Generator

open YMFlow YMFlow.Lib.Ward YMFlow.M3

variable {N b : ℕ} {S S' : Type}

/-- The coefficients of `oF Λ` are those of `Λ` up to the transports. -/
theorem lab_oF (X : Lie N) (dS : SiteData S) (dS' : SiteData S') (Λ : TKer N S S') (p : S × LieIdx N) (q : S' × LieIdx N) :
    tl (oF X dS dS' Λ).lab p q =
      ∑ γ, tT (fun t => Upsilon X t (dS.pos p.1) (dS'.pos q.1) p.2 γ) * tl Λ.lab (p.1, γ) q := by
  have hU : ∀ a b', ContDiffAt ℝ 2 (fun t => Upsilon X t (dS.pos p.1) (dS'.pos q.1) a b') 0 := fun a b' => by
    simp only [YMFlow.Lib.SUChart.Upsilon_eq]
    exact (YMFlow.Lib.Taylor.contDiff_ex_entry _ _ a b').contDiffAt
  have hE : ∀ γ, ContDiffAt ℝ 2 (fun t => Λ.eval t p.1 q.1 γ q.2) 0 := fun γ => (contDiff_eval Λ p.1 q.1 γ q.2).contDiffAt
  have e1 : ∀ γ, tl Λ.lab (p.1, γ) q = tT fun t => Λ.eval t p.1 q.1 γ q.2 := fun γ => (tT_eval Λ p.1 q.1 γ q.2).symm
  simp only [e1, ← tT_mul (hU _ _) (hE _)]
  rw [← tT_sum _ _ fun γ => (hU _ _).mul (hE γ)]
  refine T3.ext fun n => ?_
  rw [tT_apply]
  rfl

/-- **The growth of `oF Λ`.** -/
theorem gt_oF (X : Lie N) {κ κ' : JSpace} {Λ : TKer N κ.Ty κ'.Ty} (h : GT b κ κ' Λ) :
    GT b κ κ' (oF X (κ.sites b) (κ'.sites b) Λ) := by
  obtain ⟨m, C, hC, h1⟩ := h
  have hcA := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  refine ⟨4 + m, Fintype.card (LieIdx N) * (3 * YMFlow.Lib.Taylor.cA (adMat X) * C), by positivity, fun p q => ?_⟩
  rw [lab_oF]
  have hp := wS_one_le (κ.sites b) p
  have hq := wS_one_le (κ'.sites b) q
  have b2 : ∀ γ, n3 (tT fun t => Upsilon X t ((κ.sites b).pos p.1) ((κ'.sites b).pos q.1) p.2 γ) ≤
      3 * YMFlow.Lib.Taylor.cA (adMat X) * (wS (κ.sites b) p * wS (κ'.sites b) q) ^ 4 := fun γ => by
    simp only [YMFlow.Lib.SUChart.Upsilon_eq]
    refine (n3_tT_ex _ _ _ _).trans ?_
    have h2 := pow_le_pow_left₀ (by positivity) (abs_kU_le' ((κ.sites b).pos p.1) ((κ'.sites b).pos q.1)) 2
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hcA).trans (le_of_eq ?_)
    unfold wS; ring
  calc _ ≤ ∑ γ : LieIdx N, 3 * YMFlow.Lib.Taylor.cA (adMat X) * (wS (κ.sites b) p * wS (κ'.sites b) q) ^ 4 *
        (C * (wS (κ.sites b) p ^ m * wS (κ'.sites b) q ^ m)) :=
        (n3_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => (n3_mul_le _ _).trans
          (mul_le_mul (b2 γ) (h1 (p.1, γ) q) (n3_nonneg _) (by positivity)))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, pow_add, pow_add]; ring

end YMFlow.M3.Proofs.Generator
