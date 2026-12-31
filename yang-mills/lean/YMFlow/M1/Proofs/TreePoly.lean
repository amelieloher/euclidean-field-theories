module

public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Local
public import YMFlow.M1.Proofs.TreePoly.Log
public import YMFlow.M1.Proofs.TreePoly.Grad
public import YMFlow.M1.Proofs.TreePoly.Sum

/-!
# Statement 8.3 (TreePoly): the polynomial on the box

Step 1 (`Log`): the logarithm of a product of exponentials; Steps 2, 3 (`Loop`, `Grad`): the loops of
the links, `P(𝒲_0(A)) = P(A)`; Steps 4, 5 (`Sum`): the polynomial on and outside the box.
-/

public section

noncomputable section

namespace YMFlow.M1.TreePoly

open YMFlow

theorem wnorm_zero_ne_top {N d : ℕ} {P : Poly N d} {ν : ℝ} (hν : 0 < ν) (hP : P.wnorm ν ≠ ⊤) :
    P.wnorm 0 ≠ ⊤ := by
  refine ne_top_of_le_ne_top hP ?_
  unfold Poly.wnorm
  refine Finset.sum_le_sum fun l _ => ENNReal.tsum_le_tsum fun es => ?_
  gcongr

theorem M₁_le (d : ℕ) (K C₁ x s : ℝ) :
    (d : ℝ) * (K * x) ^ (d - 1) * (81 * C₁ * s * x ^ 2) ≤
      (d * K ^ (d - 1) * (81 * C₁)) * (x ^ (d + 1) * s) := by
  cases d with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, mul_pow]
    have : x ^ (k + 1 + 1) = x ^ k * x ^ 2 := by ring
    rw [this]
    apply le_of_eq
    ring

/-- **Statement 8.3** (note:1780-1816). -/
theorem proof : ∀ (N : ℕ), (_root_.YMFlow.Facts.SU.Stmt N) → (_root_.YMFlow.GradInv.Stmt N) →
    (_root_.YMFlow.TreeGauge.Stmt N) → _root_.YMFlow.TreePoly.Stmt N := by
  intro N _ hG hTG hN c₁ hc
  have hN0 : 0 < N := by omega
  obtain ⟨c', C₁, hc'0, hc'1, hC₁, hstep⟩ := step1 hN0 hc
  have hL : TreeGauge.LoopStmt := hTG.2.2.2.1
  refine ⟨c' / 9, by positivity, by linarith, fun ν hν d => ?_⟩
  obtain ⟨Cν, hCν0, hCν⟩ := pow_le_exp hν d
  refine ⟨(d * (9 + 81 * C₁) ^ (d - 1) * (81 * C₁)) + Cν, fun R rA hR hrA P hPν hPV A _ hA s hs hsR => ?_⟩
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hx1 : 1 ≤ (R : ℝ) * rA := by nlinarith
  have hx0 : 0 < (R : ℝ) * rA := by linarith
  have hsc : 9 * (s * (R * rA)) ≤ c' := by
    have := (le_div_iff₀ hx0).1 hsR
    linarith
  have hsx : s * (R * rA) ≤ 1 := by
    have : s * (R * rA) ≤ c' / 9 := by linarith
    linarith
  have hlink := fun e (he : InBox R e) =>
    link_est hL hC₁ hstep R hR rA hrA A hA s hs hsc e he
  refine ⟨fun e he => (hlink e he).1, ?_⟩
  set x := (R : ℝ) * rA with hx
  have hK0 : (0 : ℝ) ≤ 9 + 81 * C₁ := by positivity
  have hB₁out : ∀ e, ¬ InBox R e → boxRestrict R (Wlog s c₁ A) e = 0 := fun e he => by
    simp only [boxRestrict, if_neg he]
  have hB₁e : ∀ e, InBox R e → boxRestrict R (Wlog s c₁ A) e = Wlog s c₁ A e := fun e he => by
    simp only [boxRestrict, if_pos he]
  have hbound : ∀ e, InBox R e → ‖Wlog s c₁ A e‖ ≤ (9 + 81 * C₁) * x := by
    intro e he
    obtain ⟨-, h2, h3⟩ := hlink e he
    have h4 : ‖Wlog s c₁ A e‖ ≤ ‖W0 A e‖ + ‖Wlog s c₁ A e - W0 A e‖ := by
      have := norm_add_le (W0 A e) (Wlog s c₁ A e - W0 A e)
      rwa [add_sub_cancel] at this
    have h5 : 81 * C₁ * s * x ^ 2 ≤ 81 * C₁ * x := by
      have : 81 * C₁ * s * x ^ 2 = 81 * C₁ * x * (s * x) := by ring
      rw [this]
      have : 0 ≤ 81 * C₁ * x := by positivity
      nlinarith
    linarith
  have hA₁ : P.AbsConv (boxRestrict R (Wlog s c₁ A)) :=
    Poly.absConv_of_bounded P (wnorm_zero_ne_top hν hPν) (M := (9 + 81 * C₁) * x) (fun e => by
      by_cases he : InBox R e
      · rw [hB₁e e he]; exact hbound e he
      · rw [hB₁out e he, norm_zero]; positivity)
  obtain ⟨hA₂, hev⟩ := eval_W0 hG hν P hPν hPV A rA hA
  rw [← hev]
  have := poly_diff_le (P := P) hPν (boxRestrict R (Wlog s c₁ A)) (W0 A) R ((9 + 81 * C₁) * x)
    (81 * C₁ * s * x ^ 2) rA Cν (by nlinarith) (by positivity) hrA hν hCν hB₁out
    (fun e he => by rw [hB₁e e he]; exact hbound e he)
    (fun e he => by
      have := (hlink e he).2.1
      nlinarith [show (0 : ℝ) ≤ C₁ * x from by positivity])
    (fun e he => by rw [hB₁e e he]; exact (hlink e he).2.2)
    (link_W0_le hL A rA hA) hA₁ hA₂
  refine this.trans ?_
  have hW := ENNReal.toReal_nonneg (a := P.wnorm ν)
  have hM := M₁_le d (9 + 81 * C₁) C₁ x s
  have hrAd : 0 ≤ rA ^ d * Real.exp (-(ν * R / 2)) := by positivity
  calc _ ≤ ((d * (9 + 81 * C₁) ^ (d - 1) * (81 * C₁)) * (x ^ (d + 1) * s) +
        Cν * rA ^ d * Real.exp (-(ν * R / 2))) * (P.wnorm ν).toReal := by gcongr
    _ ≤ _ := by
      have h1 : 0 ≤ (d : ℝ) * (9 + 81 * C₁) ^ (d - 1) * (81 * C₁) := by positivity
      have h2 : 0 ≤ x ^ (d + 1) * s := by positivity
      nlinarith [mul_nonneg h1 h2, mul_nonneg hCν0 hrAd, mul_nonneg hW h2, mul_nonneg hW hrAd,
        mul_nonneg (mul_nonneg hW hCν0) hrAd, mul_nonneg (mul_nonneg hW h1) h2]

end YMFlow.M1.TreePoly

end
