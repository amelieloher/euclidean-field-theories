module

public import YMFlow.M2.Statements.Main
public import YMFlow.M2.Proofs.BackstepM.Num

/-!
# BackstepM, helper: the expansion (e.ptof) of Step 2

"Then `B_{m'}` is the field `1_Y 𝒲^s(A)` of Lemma l.treepoly(ii) … The lemma gives, where `χ ≠ 0`,
`|P(B_{m'}) - Σ_{k≤n} s^k f_k(A)| ≤ C(log β_m)^C s^{n+1}`, … because `e^{-νR/2}` is smaller than every power
of `β_m^{-1}`" (12:155-160). Here in the form: for `x = β_m` large, `0 < s ≤ √2 x^{-1/2}`, `R = ⌈(log x)^6⌉`,
`P` of degree at most `d` with `‖P‖°_ν ≤ 1` and `A` of finite support with `|A_e| ≤ 2(log x)^{27}`,
`|P(1_Y 𝒲^s(A)) - Σ_{k≤n} s^k (P∘𝒲)_k(A)| ≤ x^{-(n+1)/2+ε}`.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open YMFlow M2 Filter

variable {N : ℕ}

/-- **(e.ptof)** (12:155-160). -/
theorem expand_le (hTP : TreePolyN.Stmt N) (hN : 2 ≤ N) {ν : ℝ} (hν : 0 < ν) (d n : ℕ) {ε₁ : ℝ}
    (hε : 0 < ε₁) : ∃ A₀ : ℝ, ∀ x : ℝ, A₀ ≤ x → ∀ s : ℝ, 0 < s → s ≤ Real.sqrt 2 * x ^ (-(1 / 2 : ℝ)) →
      ∀ P : ZPoly N, P.DegLE d → P.IsSymm → ZPoly.wnorm ν P ≤ 1 →
      ∀ A : Field ℤ (Lie N), {e | A e ≠ 0}.Finite → (∀ e, ‖A e‖ ≤ 2 * Real.log x ^ 27) →
        |P.eval (boxRestrict ⌈Real.log x ^ 6⌉₊ (Wfill s A)) -
            ∑ k ∈ Finset.range (n + 1), s ^ k * compW P k A| ≤
          x ^ (-((n : ℝ) + 1) / 2 + ε₁) := by
  obtain ⟨-, c, hc, -, hII⟩ := hTP hN
  obtain ⟨C, hC⟩ := hII ν hν d n
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.1 (step2_num hc |C| hν hε (d + n + 1) (d + n) n)
  refine ⟨A₀, fun x hx s hs0 hs P hd hS hP A hA hAb => ?_⟩
  obtain ⟨hR1, hr1, hsc, hnum⟩ := hA₀ x hx s hs0 hs
  set R := ⌈Real.log x ^ 6⌉₊
  have hR1' : 1 ≤ R := by exact_mod_cast hR1
  have hPt : ZPoly.wnorm ν P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP
  have hw0 : 0 ≤ (ZPoly.wnorm ν P).toReal := ENNReal.toReal_nonneg
  have hw1 : (ZPoly.wnorm ν P).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hP
  refine (hC R (2 * Real.log x ^ 27) hR1' hr1 P hd hS hPt A hA hAb s hs0 hsc).trans
    (le_trans ?_ hnum)
  have hX : 0 ≤ ((R : ℝ) * (2 * Real.log x ^ 27)) ^ (d + n + 1) * s ^ (n + 1) +
      (2 * Real.log x ^ 27) ^ (d + n) * Real.exp (-(ν * R / 2)) := by
    have : 0 ≤ 2 * Real.log x ^ 27 := by linarith
    positivity
  calc C * (ZPoly.wnorm ν P).toReal * (((R : ℝ) * (2 * Real.log x ^ 27)) ^ (d + n + 1) * s ^ (n + 1) +
        (2 * Real.log x ^ 27) ^ (d + n) * Real.exp (-(ν * R / 2)))
      ≤ |C| * 1 * (((R : ℝ) * (2 * Real.log x ^ 27)) ^ (d + n + 1) * s ^ (n + 1) +
        (2 * Real.log x ^ 27) ^ (d + n) * Real.exp (-(ν * R / 2))) := by
        refine mul_le_mul_of_nonneg_right ?_ hX
        calc C * (ZPoly.wnorm ν P).toReal ≤ |C| * (ZPoly.wnorm ν P).toReal :=
              mul_le_mul_of_nonneg_right (le_abs_self C) hw0
          _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hw1 (abs_nonneg C)
    _ = _ := by rw [mul_one]

end YMFlow.M2.Proofs.BackstepM
