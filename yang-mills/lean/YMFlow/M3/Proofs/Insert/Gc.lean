module

public import YMFlow.M3.Proofs.Insert.Gb
public import YMFlow.Lib.Ward.PK1

/-!
# l.insert, helper: the clauses of `𝒢^χ`

`FG R j i i' α β z = (A^j)_{αβ}T_j(i,i',z)` (for `R ≥ 2`, zero otherwise): the equality clause (`Gchi_coef`, `TG_eq`),
smoothness and the bounds (`sc_TG`, with `|(A^j)_{αβ}| ≤ mx(1)(1 + K_A)²` for `‖X‖ ≤ 1`), the vanishing of the
coefficients of `𝒢^χ` for `|z| ≤ R/2` and `|z| ≥ 3R` (`Sg = 0` there) and the support clause (`Ak_zero`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Insert

open YMFlow YMFlow.M3

variable {N : ℕ}

theorem norm_iter_const_mul {f : (Dir → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (m : ℕ) (z : Dir → ℝ) :
    ‖iteratedFDeriv ℝ m (fun z => c * f z) z‖ = |c| * ‖iteratedFDeriv ℝ m f z‖ := by
  have h := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (a := c) (i := m) (x := z)
    (hf.contDiffAt.of_le (le_inf_nat m))
  have h' : iteratedFDeriv ℝ m (fun z => c * f z) z = c • iteratedFDeriv ℝ m f z := h
  rw [h', norm_smul, Real.norm_eq_abs]

theorem Sg_far (χ : ℝ → ℝ) (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) (j : ℕ) (i i' : Dir) {z : Dir → ℝ}
    (hz : enorm4 z ≤ R - 1 ∨ 2 * R + 1 ≤ enorm4 z) : Sg χ R j i i' z = 0 := by
  have h1 := chiR_hv χ hχ hR hz i (s := 1) (Or.inl rfl)
  have h2 := chiR_hv χ hχ hR hz i (s := -1) (Or.inr rfl)
  rw [one_smul] at h1
  rw [neg_one_smul, ← sub_eq_add_neg] at h2
  simp only [Sg, h1, h2, sub_self, zero_mul]

/-- **The clauses of `𝒢^χ`.** -/
theorem G_main (χ : ℝ → ℝ) (hχ : IsCutoff χ) : ∃ Cd : ℕ → ℝ, ∀ X : Lie N, ‖X‖ ≤ 1 →
    ∃ FG : ℝ → Fin 3 → Dir → Dir → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ,
    (∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) (e e' : Link ℤ) (α β : LieIdx N),
      taylorCoeff j (fun t => ((GchiKer χ X R).frame X linkSites linkSites t e e' -
        extZero (GchiCirc χ X t R e.2 e'.2) (midpt e - midpt e')) α β) = FG R j e.2 e'.2 α β (midpt e - midpt e')) ∧
    (∀ R j i i' α β, ContDiff ℝ ∞ (FG R j i i' α β)) ∧
    (∀ (m : ℕ) (R : ℝ), 2 ≤ R → ∀ (j : Fin 3) i i' α β x,
      ‖iteratedFDeriv ℝ m (FG R j i i' α β) x‖ ≤ Cd m * R ^ (-4 + 2 * (j : ℝ) - m)) ∧
    (∀ (R : ℝ), 2 ≤ R → ∀ (j : Fin 3) (e e' : Link ℤ) α β,
      (enorm4 (midpt e - midpt e') ≤ R / 2 ∨ 3 * R ≤ enorm4 (midpt e - midpt e')) →
        taylorCoeff j (fun t => (GchiKer χ X R).frame X linkSites linkSites t e e' α β) = 0) ∧
    ∀ R : ℝ, 2 ≤ R → ∀ (n : Fin 3) (e e' : Link ℤ),
      (enorm4 (midpt e - midpt e') ≤ R - 1 ∨ 2 * R + 1 ≤ enorm4 (midpt e - midpt e')) →
      ((Dker0 X).mul ((MdotKer X).cutoff ptSites linkSites (chiR χ R)) -
        ((Dker0 X).mul (MdotKer X)).cutoff linkSites linkSites (chiR χ R)) n e e' = 0 := by
  have hsc : ∀ j : Fin 3, ∀ ii : Dir × Dir,
      Sc (-4 + 2 * ((j : ℕ) : ℝ)) fun R z => TG χ R j ii.1 ii.2 z :=
    fun j ii => sc_TG hχ (by omega) ii.1 ii.2
  choose B hB using fun (m : ℕ) (j : Fin 3) => sc_uniform (hsc j) m
  refine ⟨fun m => Lib.Ward.KB N * ∑ j : Fin 3, |B m j|, fun X hX => ?_⟩
  refine ⟨fun R j i i' α β z => if 2 ≤ R then (adMat X ^ (j : ℕ)) α β * TG χ R j i i' z else 0,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro R hR j e e' α β
    rw [Gchi_coef χ X (by linarith : R ≠ 0) (by omega : (j : ℕ) ≤ 2), TG_eq hχ hR (by omega)]
    simp only [if_pos hR]
    ring
  · intro R j i i' α β
    by_cases hR : 2 ≤ R
    · simp only [if_pos hR]
      exact contDiff_const.mul ((hsc j (i, i')).1 R hR)
    · simp only [if_neg hR]
      exact contDiff_const
  · intro m R hR j i i' α β x
    simp only [if_pos hR]
    rw [norm_iter_const_mul ((hsc j (i, i')).1 R hR)]
    have h1 := hB m j (i, i') R hR x
    have h2 := Lib.Ward.abs_adMat_pow_le hX (by omega : (j : ℕ) ≤ 2) α β
    have hp : 0 < R ^ (-4 + 2 * ((j : ℕ) : ℝ) - m) := rpow_pos2 hR _
    have h3 : B m j ≤ ∑ j : Fin 3, |B m j| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |B m j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j))
    calc |(adMat X ^ (j : ℕ)) α β| * ‖iteratedFDeriv ℝ m (fun z => TG χ R j i i' z) x‖
        ≤ Lib.Ward.KB N * (B m j * R ^ (-4 + 2 * ((j : ℕ) : ℝ) - m)) :=
          mul_le_mul h2 h1 (norm_nonneg _) Lib.Ward.KB_nonneg
      _ ≤ Lib.Ward.KB N * ((∑ j : Fin 3, |B m j|) * R ^ (-4 + 2 * ((j : ℕ) : ℝ) - m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hp.le) Lib.Ward.KB_nonneg
      _ = _ := by ring
  · intro R hR j e e' α β hz
    have hz' : enorm4 (midpt e - midpt e') ≤ R - 1 ∨ 2 * R + 1 ≤ enorm4 (midpt e - midpt e') := by
      rcases hz with h | h
      · left; linarith
      · right; linarith
    have hz'' : enorm4 (-(midpt e - midpt e')) ≤ R - 1 ∨ 2 * R + 1 ≤ enorm4 (-(midpt e - midpt e')) := by
      rw [Lib.Taylor.enorm4_neg]; exact hz'
    rw [Gchi_frame χ X R (by omega : (j : ℕ) ≤ 2), Sg_far χ hχ hR _ _ _ hz', Sg_far χ hχ hR _ _ _ hz'']
    ring
  · intro R hR n e e' hz
    exact Ak_zero χ hχ X hR n e e' hz

end YMFlow.M3.Proofs.Insert
