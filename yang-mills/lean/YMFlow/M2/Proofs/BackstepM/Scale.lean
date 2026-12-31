module

public import YMFlow.M2.Proofs.BackstepM.Step3
public import YMFlow.M2.Proofs.BackstepM.Cont
public import YMFlow.M2.Proofs.BackstepM.Num6

/-!
# BackstepM, helper: Step 3 for the polynomials `(P∘𝒲)_k`

`‖(P∘𝒲)_k‖°_{ν/2} ≤ C` (l.treepoly (i)); Step 3 is applied to `M⁻¹ (P∘𝒲)_k` with a natural number `M ≥ C`, and the
errors are written as a power of `x = β_m`.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open MeasureTheory Filter YMFlow M2 YMFlow.Lib.Misc YMFlow.Lib.OneStep YMFlow.Lib.Poly
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `𝓔_V[f̃] - Σ_{j≤n} s^j ⟨f⟩_j(B)`, the quantity of Step 3. -/
@[expose] noncomputable def err3 (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ}
    {χ₀ : ℝ → ℝ} (S : EventSetting F m hm1 c₁ χ₀ 10) (Q : ZPoly N)
    (V : Field (Torus (F.side (m + 1))) (SU N)) : ℝ :=
  S.avg (fun A _ => (zres (freeHat K.b S.RY) Q).eval (periodic (F.side m) A)) V -
    ∑ j ∈ Finset.range (n + 1), S.s ^ j * (avgLevel K H n Fd.W m Q j).eval (boxField S.RY (S.Bfld V))

theorem err3_nat_smul (hL : FormalZ.PartLin K) (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) {F : Flow K} {m : ℕ}
    {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} (S : EventSetting F m hm1 c₁ χ₀ 10) {Q : ZPoly N} {D : ℕ}
    (hQ : Good Q D) (M : ℕ) (V : Field (Torus (F.side (m + 1))) (SU N)) :
    err3 H Fd S ((M : ℝ) • Q) V = M * err3 H Fd S Q V := by
  unfold err3
  simp_rw [zres_smul, avgLevel_nat_smul hL H Fd hQ, eval_smul_LocalCoeff, avg_const_mul]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Step 3 for `(P∘𝒲)_k`**: `‖𝓔_V[f̃_k] - Σ_j s^j⟨f_k⟩_j(B)‖_{p,𝒰} ≤ C x^{-(n+1)/2+ε₁}`. -/
theorem step3k (hPo : Polynomials.Stmt N ε K) (hE : Energy.Orders N ε K)
    (hFZ : FormalZ.Stmt N ε K) (hFT : FormalTorus.Stmt N ε K) (hTP : TreePolyN.Stmt N) {n : ℕ}
    (Fd : PertFlow K n) (H : HaarChart N) {c₁ : ℝ} (hc : LogRadius N c₁) {χ₀ : ℝ → ℝ} (hχ : CutoffSpec χ₀)
    (d k : ℕ) {ν p ε₁ : ℝ} (hν : 0 < ν) (hp : 1 ≤ p) (hε : 0 < ε₁) :
    ∃ A₀ C : ℝ, 0 ≤ C ∧ ∀ (F : Flow K) (m' : ℕ) (hm1 : F.Def (m' + 1))
      (S : EventSetting F m' hm1 c₁ χ₀ 10) (x : ℝ), S.o = 0 → A₀ ≤ x → x / 2 ≤ F.βs m' → F.βs m' ≤ x →
      Real.log x ^ 6 ≤ S.RY → S.RY ≤ (F.side m' : ℕ) →
      ∀ P : ZPoly N, P.DegLE d → P.IsSymm → ZPoly.wnorm ν P ≤ 1 →
      normPU (F.law (m' + 1) hm1) S.𝒰 p (err3 H Fd S (compWPoly P k)) ≤
        ENNReal.ofReal (C * x ^ (-((n : ℝ) + 1) / 2 + ε₁)) := by
  obtain ⟨A₀, c, C, hc0, hC, h3⟩ := step3 K.two_le_N hPo hE hFZ hFT Fd H hc hχ (d + k) (half_pos hν) hp hε
  obtain ⟨Ck, hCk, hTk⟩ := tpf hTP ν hν d k
  set a : ℝ := -((n : ℝ) + 1) / 2 + ε₁ with ha
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.1 (ev_exp_radius hc0 1 zero_le_one (d + k + n) (-a))
  set M : ℕ := ⌈Ck⌉₊ + 1 with hM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.succ_pos _
  have hMC : Ck ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  refine ⟨max 2 (max (2 * A₀) A₁), M * (C * (2 ^ |a| + 2)), by positivity,
    fun F m' hm1 S x ho hx h1 h2 hR hside P hd hS hP => ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hxA : 2 * A₀ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx1 : A₁ ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  obtain ⟨-, q1, q2, q3, -⟩ := hTk P hd hS (ne_top_of_le_ne_top ENNReal.one_ne_top hP)
  set G := compWPoly P k with hG
  have hGn : ZPoly.wnorm (ν / 2) G ≤ ENNReal.ofReal M :=
    (q3.trans (mul_le_of_le_one_right' hP)).trans (ENNReal.ofReal_le_ofReal hMC)
  set Q : ZPoly N := (M : ℝ)⁻¹ • G with hQ
  have hGQ : G = (M : ℝ) • Q := by rw [hQ, smul_smul, mul_inv_cancel₀ hM0.ne', one_smul]
  have hQd : Q.DegLE (d + k) := fun l hl => by rw [hQ, Pi.smul_apply, q1 l hl, smul_zero]
  have hQs : Q.IsSymm := fun l s σ => by simp only [hQ, Pi.smul_apply, q2 l s σ]
  have hQn : ZPoly.wnorm (ν / 2) Q ≤ 1 := by
    refine (YMFlow.Lib.Poly.wnorm_smul_le _ _ _).trans ((mul_le_mul' le_rfl hGn).trans (le_of_eq ?_))
    rw [← enorm_eq_nnnorm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hM0), inv_mul_cancel₀ hM0.ne', ENNReal.ofReal_one]
  have hQg : Good Q (d + k) := ⟨hQd, hQs, ν / 2, half_pos hν, ne_top_of_le_ne_top ENNReal.one_ne_top hQn⟩
  have e1 : err3 H Fd S G = fun V => (M : ℝ) * err3 H Fd S Q V := by
    funext V
    rw [hGQ]
    exact err3_nat_smul hFZ.2.2.1 H Fd S hQg M V
  rw [e1, normPU_const_mul (by linarith), abs_of_pos hM0, mul_assoc, ENNReal.ofReal_mul hM0.le]
  refine mul_le_mul' le_rfl ((h3 F m' hm1 S ho (by linarith) (by linarith) Q hQd hQs hQn).trans
    (ENNReal.ofReal_le_ofReal ?_))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have g1 := rpow_between (by linarith) h1 h2 a
  have g2 := hA₁ x hx1 _ h1 h2 (S.RY : ℝ) hR
  have g3 := hA₁ x hx1 _ h1 h2 ((F.side m' : ℕ) : ℝ) (hR.trans (by exact_mod_cast hside))
  rw [one_mul, neg_neg] at g2 g3
  rw [add_mul, add_mul]
  linarith

end YMFlow.M2.Proofs.BackstepM
