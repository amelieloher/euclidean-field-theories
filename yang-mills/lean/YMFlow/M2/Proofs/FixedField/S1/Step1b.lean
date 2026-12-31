module

public import YMFlow.M2.Proofs.FixedField.S1.Step1

/-!
# l.fixedfield, Step 1 on one torus: the assembly
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter Metric

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

variable {K : Construction N ε} {q : ℕ} {W : Fin (q + 1) → LocalAction N c Cj} {Lc : ℕ+}
  {Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N)}
  {H : HaarChart N} {δ C r r' cH : ℝ}

/-- **Step 1 on one torus.** -/
theorem step1 (hN : 0 < N) (hR : Rad K W Lc H δ C) (hT : CritT K (W 0) Lc r r' cH Ustar)
    (hcH : 0 < cH) (hr : 0 < r) (hr' : 0 < r') (hrδ2 : 3 * C ^ 2 * r ≤ δ) (B : Field (Torus Lc) (Lie N)) :
    ContDiffAt ℝ 3 (hfun K W Ustar B) 0 ∧
    ∃ δ₀ > 0, (∀ s, 0 < s → s < δ₀ → 0 < laplaceIntV K W Lc r ((s ^ 2)⁻¹) (Vs B s) ∧
        0 < laplaceIntV K W Lc r ((s ^ 2)⁻¹) (Vs B 0)) ∧
      ∀ η > 0, ∃ δ' > 0, ∀ s, 0 < s → s < δ' →
        |(-Real.log (laplaceIntV K W Lc r ((s ^ 2)⁻¹) (Vs B s)) +
            Real.log (laplaceIntV K W Lc r ((s ^ 2)⁻¹) (Vs B 0))) -
          ((s ^ 2)⁻¹ * (gfun K W Ustar B s - gfun K W Ustar B 0) +
            (hfun K W Ustar B s - hfun K W Ustar B 0))| ≤ η * s ^ 2 := by
  obtain ⟨σ₀, hσ₀, hS, hE⟩ := expData (Ustar := Ustar) hN hR hT hcH hr hr' hrδ2 B
  obtain ⟨Ce, s₂, σ₁, hs₂, hσ₁, hσ₁₀, hexp, hcont, hpos⟩ := expand_of_data hE
  have hz1 : |(0 : ℝ)| ≤ σ₁ := by rw [abs_zero]; exact hσ₁.le
  obtain ⟨δa, hδa, hposI, hlog⟩ := log_diag (a := Iint K W Ustar B H r) hs₂ hσ₁ hexp (hcont 0) (hcont 2)
    (hpos 0 hz1)
  have hco := fun σ (hσ : |σ| ≤ σ₁) => hE.coer0 σ (hσ.trans hσ₁₀)
  have hrδ : 3 * C * r ≤ δ := by
    have := hR.one_le_C
    have : C * r ≤ C ^ 2 * r := mul_le_mul_of_nonneg_right (by nlinarith) hr.le
    linarith
  refine ⟨contDiffAt_hfun hN hR hT hrδ hr hr' (hmat_posDef hE.c_pos (hco 0 hz1)).det_pos,
    min δa σ₁, lt_min hδa hσ₁, fun s hs hsd => ?_, fun η hη => ?_⟩
  · have hsσ : |s| ≤ σ₀ := by
      rw [abs_of_pos hs]; exact (hsd.trans_le (min_le_right _ _)).le.trans hσ₁₀
    exact ⟨((hS s hsσ).log_lap hs (hposI s hs (hsd.trans_le (min_le_left _ _))).1).1,
      ((hS 0 (hz1.trans hσ₁₀)).log_lap hs (hposI s hs (hsd.trans_le (min_le_left _ _))).2).1⟩
  obtain ⟨δb, hδb, hlb⟩ := hlog (η / 2) (by positivity)
  obtain ⟨δc, hδc, htc⟩ := tail_small (B := B) hN hR hT hrδ hr' (half_pos hη)
  refine ⟨min (min δa σ₁) (min δb δc), lt_min (lt_min hδa hσ₁) (lt_min hδb hδc), fun s hs hsd => ?_⟩
  have hsa : s < δa := hsd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs1 : |s| ≤ σ₁ := by
    rw [abs_of_pos hs]; exact (hsd.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hL := hlb s hs (hsd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hTl := htc s hs (hsd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [log_Zf_eq _ _ hE.c_pos (hco s hs1) (hpos s hs1), log_Zf_eq _ _ hE.c_pos (hco 0 hz1) (hpos 0 hz1)] at hL
  rw [tail_sub] at hTl
  rw [log_lap_diff (hS s (hs1.trans hσ₁₀)) (hS 0 (hz1.trans hσ₁₀)) hs (hposI s hs hsa).1 (hposI s hs hsa).2,
    Eexp_split, Eexp_split]
  simp only [hfun]
  set A := Real.log (Iint K W Ustar B H r s s) - Real.log (Iint K W Ustar B H r 0 s)
  have key : ∀ x y : ℝ, |x| ≤ η / 2 * s ^ 2 → |y| ≤ η / 2 * s ^ 2 → |x - y| ≤ η * s ^ 2 := fun x y hx hy => by
    have := abs_sub x y; linarith
  convert key _ _ hTl hL using 2
  ring

end YMFlow.M2.Proofs.FixedField.S1
