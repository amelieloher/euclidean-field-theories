module

public import YMFlow.M3.Proofs.Annulus.Lines

/-!
# l.annulus, helper: the lattice lines on the annuli (B:976, l.kernels (i))

The corrections `[tʲ](𝒢_R - G̊_R)`, `[tʲ](𝒩_R - N̊_R)` in transport frames are smooth functions with
`|∂^qF(x)| ≤ C_q|x|^{a+2j-q}log(2+|x|)` for `|x| ≥ 1` (`IsFundSolBound`, `a = -4`, `-5`); on the annulus
`cR ≤ |x| ≤ bR` this is `C R^{a+2j-q} log R`: the corrections gain `R⁻² log R` on the continuum lines (B:996).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

/-- `|y|^e ≤ max(c^e, b^e) R^e` on the annulus `cR ≤ |y| ≤ bR`. -/
lemma rpow_annulus {c b R r e : ℝ} (hc : 0 < c) (hR : 0 < R) (h1 : c * R ≤ r) (h2 : r ≤ b * R) :
    r ^ e ≤ max (c ^ e) (b ^ e) * R ^ e := by
  have hcR : 0 < c * R := mul_pos hc hR
  have hr : 0 < r := hcR.trans_le h1
  have hb : 0 < b := by
    by_contra hb
    have : b * R ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hb) hR.le
    linarith
  rcases le_total 0 e with he | he
  · calc r ^ e ≤ (b * R) ^ e := Real.rpow_le_rpow hr.le h2 he
      _ = b ^ e * R ^ e := Real.mul_rpow hb.le hR.le
      _ ≤ max (c ^ e) (b ^ e) * R ^ e :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hR.le _)
  · calc r ^ e ≤ (c * R) ^ e := Real.rpow_le_rpow_of_nonpos hcR h1 he
      _ = c ^ e * R ^ e := Real.mul_rpow hc.le hR.le
      _ ≤ max (c ^ e) (b ^ e) * R ^ e :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR.le _)

/-- `log(2 + |y|) ≤ K log R` for `|y| ≤ bR`, `R ≥ 2`. -/
lemma log_annulus {b R r : ℝ} (hR : 2 ≤ R) (hr : 0 ≤ r) (h2 : r ≤ b * R) :
    Real.log (2 + r) ≤ (Real.log (2 + |b|) / Real.log 2 + 1) * Real.log R := by
  have hR0 : 0 < R := by linarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lR : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  have h3 : 2 + r ≤ (2 + |b|) * R := by nlinarith [le_abs_self b, abs_nonneg b]
  have h4 : Real.log (2 + r) ≤ Real.log (2 + |b|) + Real.log R := by
    rw [← Real.log_mul (by positivity) hR0.ne']
    exact Real.log_le_log (by linarith) h3
  have h5 : Real.log (2 + |b|) ≤ Real.log (2 + |b|) / Real.log 2 * Real.log R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ l2]
    exact mul_le_mul_of_nonneg_left lR (Real.log_nonneg (by linarith [abs_nonneg b]))
  linarith

/-- **The bound of `l.kernels` (i) on the annulus** `cR ≤ |y| ≤ bR` (`|y| ≥ 1`):
`|∂^qF(y)| ≤ C R^{a+2j-q} log R`. -/
lemma fundBound_annulus {a : ℤ} {j : ℕ} {F : (Dir → ℝ) → ℝ} (hF : IsFundSolBound a j F) {c : ℝ} (hc : 0 < c)
    (b : ℝ) (q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ y : Dir → ℝ, c * R ≤ enorm4 y → enorm4 y ≤ b * R →
      1 ≤ enorm4 y → ‖iteratedFDeriv ℝ q F y‖ ≤ C * R ^ ((a : ℝ) + 2 * j - q) * Real.log R := by
  obtain ⟨C₀, hC₀⟩ := hF.2 q
  set e : ℝ := (a : ℝ) + 2 * j - q
  set K : ℝ := Real.log (2 + |b|) / Real.log 2 + 1
  refine ⟨|C₀| * max (c ^ e) (b ^ e) * K, ?_, fun R hR y h1 h2 h3 => ?_⟩
  · refine mul_nonneg (mul_nonneg (abs_nonneg _) ?_) ?_
    · exact (Real.rpow_nonneg hc.le _).trans (le_max_left _ _)
    · have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have : 0 ≤ Real.log (2 + |b|) := Real.log_nonneg (by linarith [abs_nonneg b])
      have : 0 ≤ Real.log (2 + |b|) / Real.log 2 := div_nonneg this l2.le
      linarith
  have hR0 : 0 < R := by linarith
  have hy0 : 0 ≤ enorm4 y := Real.sqrt_nonneg _
  have hp := rpow_annulus (e := e) hc hR0 h1 h2
  have hl := log_annulus hR hy0 h2
  have hpos1 : 0 ≤ enorm4 y ^ e := Real.rpow_nonneg hy0 _
  have hpos2 : 0 ≤ Real.log (2 + enorm4 y) := Real.log_nonneg (by linarith)
  calc ‖iteratedFDeriv ℝ q F y‖ ≤ C₀ * enorm4 y ^ e * Real.log (2 + enorm4 y) := hC₀ y h3
    _ ≤ |C₀| * enorm4 y ^ e * Real.log (2 + enorm4 y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hpos1) hpos2
    _ ≤ |C₀| * (max (c ^ e) (b ^ e) * R ^ e) * (K * Real.log R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp (abs_nonneg _)) hl hpos2
          (mul_nonneg (abs_nonneg _) ((hpos1.trans hp)))
    _ = |C₀| * max (c ^ e) (b ^ e) * K * R ^ e * Real.log R := by ring

end YMFlow.M3.Proofs.Annulus
