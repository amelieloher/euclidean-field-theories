module

public import YMFlow.M3.Proofs.Annulus.Lines

/-!
# l.annulus, helper: the radial cutoff of Step 3 (B:984)

`η_R(x) = χ(|x|²/(16R²))(1 - χ(64|x|²/R²))` is smooth, one for `R/4 ≤ |x| ≤ 4R`, zero for `|x| ≤ R/8` and for
`|x| ≥ 8R`, and its derivatives of order `q` are at most `C_qR^{-q}` (`η_R(x) = η_1(x/R)`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

variable {χ : ℝ → ℝ} {R : ℝ}

/-- The radial cutoff `η_R = χ_{4R}(1 - χ_{R/8})`. -/
def etaR (χ : ℝ → ℝ) (R : ℝ) (x : Dir → ℝ) : ℝ := chiR χ (4 * R) x * (1 - chiR χ (R / 8) x)

lemma cd_etaR (hχ : IsCutoff χ) (R : ℝ) : ContDiff ℝ ∞ (etaR χ R) :=
  (cd_chiR hχ.1 _).mul (contDiff_const.sub (cd_chiR hχ.1 _))

private lemma esq_eq_sq (x : Dir → ℝ) : esq x = enorm4 x ^ 2 :=
  (Real.sq_sqrt (YMFlow.Lib.Misc.esq_nonneg x)).symm

/-- `η_R = 1` on `R/4 ≤ |x| ≤ 4R`. -/
lemma etaR_one (hχ : IsCutoff χ) (hR : 0 < R) {x : Dir → ℝ} (h1 : R / 4 ≤ enorm4 x) (h2 : enorm4 x ≤ 4 * R) :
    etaR χ R x = 1 := by
  have hx0 : 0 ≤ enorm4 x := YMFlow.Lib.Misc.enorm4_nonneg x
  have a1 : chiR χ (4 * R) x = 1 := by
    refine hχ.2.2.1 _ (div_nonneg (YMFlow.Lib.Misc.esq_nonneg x) (by positivity)) ?_
    rw [div_le_one (by positivity), esq_eq_sq]
    nlinarith
  have a2 : chiR χ (R / 8) x = 0 := by
    refine hχ.2.2.2 _ ?_
    rw [le_div_iff₀ (by positivity), esq_eq_sq]
    nlinarith
  rw [etaR, a1, a2]; ring

/-- `η_R = 0` for `|x| ≤ R/8` and for `|x| ≥ 8R`. -/
lemma etaR_zero (hχ : IsCutoff χ) (hR : 0 < R) {x : Dir → ℝ} (h : enorm4 x ≤ R / 8 ∨ 8 * R ≤ enorm4 x) :
    etaR χ R x = 0 := by
  have hx0 : 0 ≤ enorm4 x := YMFlow.Lib.Misc.enorm4_nonneg x
  rcases h with h | h
  · have a2 : chiR χ (R / 8) x = 1 := by
      refine hχ.2.2.1 _ (div_nonneg (YMFlow.Lib.Misc.esq_nonneg x) (by positivity)) ?_
      rw [div_le_one (by positivity), esq_eq_sq]
      nlinarith
    rw [etaR, a2]; ring
  · have a1 : chiR χ (4 * R) x = 0 := by
      refine hχ.2.2.2 _ ?_
      rw [le_div_iff₀ (by positivity), esq_eq_sq]
      nlinarith
    rw [etaR, a1]; ring

/-- `η_R(Rw) = η_1(w)`. -/
lemma etaR_smul (χ : ℝ → ℝ) (hR : 0 < R) (w : Dir → ℝ) : etaR χ R (R • w) = etaR χ 1 w := by
  have h4 : chiR χ (4 * R) (R • w) = chiR χ 4 w := by
    rw [show (4 : ℝ) * R = R * 4 by ring]
    simp only [chiR, YMFlow.Lib.Misc.esq_smul]
    congr 1; field_simp
  have h8 : chiR χ (R / 8) (R • w) = chiR χ (1 / 8) w := by
    simp only [chiR, YMFlow.Lib.Misc.esq_smul]
    congr 1; field_simp
  rw [etaR, etaR, h4, h8, mul_one, one_div]

end YMFlow.M3.Proofs.Annulus
