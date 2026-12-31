module

public import YMFlow.M2.Proofs.GaussAverage.Good
public import YMFlow.M2.Statements.OneStep
import YMFlow.Lib.Gaussian.PJ2

/-!
# l.gaussaverage on `ℤ⁴` (09:27-34, 09:37-41)

(e.gaussaverage) for a field `|A| ≤ (log β_m)^D` and a centred Gaussian field `X` with `E|X_e|² ≤ D`:
the terms of `𝓡` from x.remainder (terms, every field) and the norm of the data (d.order) at
`D' = D + k` and `ε₁/2`, with the threshold `Λ = (log β_m)^{D'}` and Gaussian tails of variance `D`.
-/

public section

noncomputable section

open scoped ENNReal NNReal
open MeasureTheory

namespace YMFlow.M2.Proofs.GaussAverage

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The good fields: the bound of the data at `D'` and `ε₁/2`. -/
theorem good_rem {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} {u CW : ℝ} {CR : ℝ → ℝ → ℝ}
    {W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj}
    (hW : OneStepDataWith K q W u CW CR) {D' : ℝ} (hD' : 1 ≤ D') {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (F : Flow K) (m : ℕ) (hm : F.Def m) {j : ℕ} (hj : j < 3) (e₁ : Link ℤ) (B : Field ℤ (Lie N))
    (hB : ∀ f, ‖B f‖ ≤ Real.log (F.βs m) ^ D') (es : Fin j → Link ℤ) :
    coordDerivMax (fun Xs => ∑' i, dirDeriv (F.remTerm m hm q (W F m hm) i) B
      (Fin.cons e₁ es : Fin (j + 1) → Link ℤ) Xs) ≤
      ENNReal.ofReal (max (CR D' (ε₁ / 2)) 0 * F.βs m ^ (-u + ε₁ / 2)) := by
  have hn := (hW.2.2.2.2 D' hD' (ε₁ / 2) (by positivity) F m hm).2
  refine (le_of_normDOf (by linarith) hn hj hB e₁ es).trans (ENNReal.ofReal_le_ofReal ?_)
  have hβ : 0 ≤ F.βs m := by have := (F.adm m hm).three_le; linarith
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hβ _)

/-- **l.gaussaverage on `ℤ⁴`.** -/
theorem partZ (hR : Remainder.Stmt N ε K) : GaussAverage.PartZ N ε K := by
  intro c Cj q u CW CR D hD ε₁ hε₁
  obtain ⟨c₀, C₀, hc₀, hC₀, hev⟩ := hR.2.2.2.2.2.2.1 q c Cj
  obtain ⟨k, hk⟩ := exists_threshold 1
  refine ⟨Cfin N c₀ C₀ u ε₁ D D (max (CR (D + k) (ε₁ / 2)) 0), ?_⟩
  intro W hW F m hm A hA Ω₀ _ P X Γ hX h2
  have hβ : 3 ≤ F.βs m := (F.adm m hm).three_le
  have hP := Lib.Gaussian.isProb_of_field hX
  have hev' := hev F m hm (W F m hm)
  have hu : 0 ≤ u := hW.2.2.2.1
  have hT := hR.1
  refine ⟨fun ω i => (smoothSlices_mono (hev'.1 i) (by norm_num)).smoothSlicesAt _,
    fun ω j hj es Xs => summable_abs hev' (by simp at hj; omega) _ es Xs,
    fun j hj es => ?_, fun j hj e₁ => ?_⟩
  · have hj' : j + 1 ≤ 3 := by simp at hj; omega
    exact ((rem_cdm_meas hT q F m hm (W F m hm) hj' es).comp
      (measurable_const.add hX.1)).aemeasurable
  · have hj' : j < 3 := by simpa using hj
    have hl : 0 ≤ Real.log (F.βs m) := Real.log_nonneg (by linarith)
    exact l2_final hc₀ hC₀.le hu hε₁ (by linarith) (by linarith) (le_max_right _ _) hβ hev'
      (rem_dep hT q F m hm (W F m hm)) (by omega) e₁ (by positivity)
      (by have := hk _ hβ D hD; linarith)
      (good_rem hW (by have := Nat.cast_nonneg (α := ℝ) k; linarith) hε₁ F m hm hj' e₁)
      P A hA X (tail_of_var hX (by linarith) (var_le hX (by linarith) h2))

end YMFlow.M2.Proofs.GaussAverage
