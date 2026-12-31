module

public import YMFlow.M2.Proofs.BackstepM.Alg
public import YMFlow.M2.Proofs.BackstepM.Cont

/-!
# BackstepM, helper: bounds uniform in the polynomial

For `P` of degree at most `d` with `‖P‖°_ν ≤ 1`, the polynomials `⟨(P∘𝒲)_k⟩_j`, `k, j ≤ n`, have norms bounded by
one constant at one rate (l.treepoly (i), (e.formalbound)); so has `𝒮_{m'}[s,ϱ]P` for `|s| ≤ 1`, `1 ≤ ϱ ≤ 2`.
-/

public section

namespace YMFlow.M2.Proofs.BackstepM

open YMFlow M2 YMFlow.Lib.Poly
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- **One constant and one rate for all `⟨(P∘𝒲)_k⟩_j`, `k, j ≤ n`.** -/
theorem exists_unif (hTP : TreePolyN.Stmt N) (hB : FormalZ.PartBound K) (hA : FormalZ.PartAlg K) {n : ℕ}
    (Fd : PertFlow K n) {ν : ℝ} (hν : 0 < ν) (d : ℕ) :
    ∃ ν₁ C₁ : ℝ, 0 < ν₁ ∧ 0 ≤ C₁ ∧ ∀ (H : HaarChart N) (m' : ℕ) (P : ZPoly N), P.DegLE d → P.IsSymm →
      ZPoly.wnorm ν P ≤ 1 → ∀ k ≤ n, ∀ j ≤ n,
        ZPoly.wnorm ν₁ (avgLevel K H n Fd.W m' (compWPoly P k) j) ≤ ENNReal.ofReal C₁ ∧
        (avgLevel K H n Fd.W m' (compWPoly P k) j).DegLE (d + k + j) ∧
        (avgLevel K H n Fd.W m' (compWPoly P k) j).IsSymm := by
  obtain ⟨ν₁, C₁, h1, h2, h3⟩ := exists_uniform (Finset.range (n + 1) ×ˢ Finset.range (n + 1))
    (fun x ν₁ C₁ => ∀ (H : HaarChart N) (m' : ℕ) (P : ZPoly N), P.DegLE d → P.IsSymm → ZPoly.wnorm ν P ≤ 1 →
      ZPoly.wnorm ν₁ (avgLevel K H n Fd.W m' (compWPoly P x.1) x.2) ≤ ENNReal.ofReal C₁)
    (fun x ν₁ ν₂ C₁ C₂ _ hνν hCC h H m' P hd hS hP =>
      (wnorm_mono hνν _).trans ((h H m' P hd hS hP).trans (ENNReal.ofReal_le_ofReal hCC)))
    (fun x _ => by
      obtain ⟨C, hC0, hC⟩ := tpf hTP ν hν d x.1
      obtain ⟨ν', C', hν', hC'⟩ := hB n Fd (d + x.1) x.2 (ν / 2) (by positivity)
      refine ⟨ν', |C'| * C, hν', by positivity, fun H m' P hd hS hP => ?_⟩
      obtain ⟨-, q1, -, q3, -⟩ := hC P hd hS (ne_top_of_le_ne_top ENNReal.one_ne_top hP)
      refine (hC' H m' _ q1).trans ?_
      rw [ENNReal.ofReal_mul (abs_nonneg _)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_abs_self _))
        (q3.trans (mul_le_of_le_one_right' hP)))
  refine ⟨ν₁, C₁, h1, h2, fun H m' P hd hS hP k hk j hj => ?_⟩
  obtain ⟨C, -, hC⟩ := tpf hTP ν hν d k
  obtain ⟨-, q1, -⟩ := hC P hd hS (ne_top_of_le_ne_top ENNReal.one_ne_top hP)
  have q4 := hA Fd.c Fd.Cj n Fd.W H m' (compWPoly P k) (d + k) j
  exact ⟨h3 (k, j) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)
    H m' P hd hS hP, q4.1 q1, q4.2.2.2⟩

/-- `𝒮_{m'}[s,ϱ]P` as a sum of rescaled polynomials. -/
theorem stepMap_eq_sum {c : ℝ} {Cj : ℕ → ℝ} (H : HaarChart N) (n : ℕ)
    (W : ℕ → Fin (n + 1) → LocalAction N c Cj) (m' : ℕ) (s ϱ : ℝ) (P : ZPoly N) :
    stepMap K H n W m' s ϱ P = ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - k),
      dsc (fun l => s ^ (k + j) * ϱ ^ l) (avgLevel K H n W m' (compWPoly P k) j) := by
  funext l x
  simp only [stepMap, dsc, Finset.sum_apply]

/-- **The norm of `𝒮_{m'}[s,ϱ]P`**, uniformly. -/
theorem stepMap_wnorm_le {n d : ℕ} (Fd : PertFlow K n) {ν ν₁ C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (h : ∀ (H : HaarChart N) (m' : ℕ) (P : ZPoly N), P.DegLE d → P.IsSymm →
      ZPoly.wnorm ν P ≤ 1 → ∀ k ≤ n, ∀ j ≤ n,
        ZPoly.wnorm ν₁ (avgLevel K H n Fd.W m' (compWPoly P k) j) ≤ ENNReal.ofReal C₁ ∧
        (avgLevel K H n Fd.W m' (compWPoly P k) j).DegLE (d + k + j) ∧
        (avgLevel K H n Fd.W m' (compWPoly P k) j).IsSymm)
    (H : HaarChart N) (m' : ℕ) {P : ZPoly N} (hd : P.DegLE d) (hS : P.IsSymm) (hP : ZPoly.wnorm ν P ≤ 1)
    {s ϱ : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1) (hϱ0 : 0 ≤ ϱ) (hϱ : ϱ ≤ 2) :
    ZPoly.wnorm ν₁ (stepMap K H n Fd.W m' s ϱ P) ≤
      ENNReal.ofReal (((n : ℝ) + 1) * (((n : ℝ) + 1) * (2 ^ (d + n) * C₁))) ∧
    (stepMap K H n Fd.W m' s ϱ P).IsSymm := by
  rw [stepMap_eq_sum]
  constructor
  · have key : ∀ k ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1 - k),
        ZPoly.wnorm ν₁ (dsc (fun l => s ^ (k + j) * ϱ ^ l) (avgLevel K H n Fd.W m' (compWPoly P k) j)) ≤
          ENNReal.ofReal (2 ^ (d + n) * C₁) := by
      intro k hk j hj
      rw [Finset.mem_range] at hk hj
      obtain ⟨g1, g2, -⟩ := h H m' P hd hS hP k (by omega) j (by omega)
      refine (wnorm_dsc_le g2 (B := 2 ^ (d + n)) (fun l hl => ?_) ν₁).trans ?_
      · rw [abs_of_nonneg (by positivity)]
        calc s ^ (k + j) * ϱ ^ l ≤ 1 * 2 ^ l :=
              mul_le_mul (pow_le_one₀ hs0 hs) (pow_le_pow_left₀ hϱ0 hϱ l) (by positivity) zero_le_one
          _ ≤ 2 ^ (d + n) := by
              rw [one_mul]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
      · rw [ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' le_rfl g1
    refine (wnorm_sum_le ν₁ _ _).trans ?_
    have h2 : ∀ k ∈ Finset.range (n + 1), ZPoly.wnorm ν₁ (∑ j ∈ Finset.range (n + 1 - k),
        dsc (fun l => s ^ (k + j) * ϱ ^ l) (avgLevel K H n Fd.W m' (compWPoly P k) j)) ≤
          ENNReal.ofReal (((n : ℝ) + 1) * (2 ^ (d + n) * C₁)) := by
      intro k hk
      refine (wnorm_sum_le ν₁ _ _).trans ((Finset.sum_le_sum (key k hk)).trans ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact_mod_cast Nat.sub_le _ _
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by push_cast; ring))
  · intro l x σ
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hk hj
    exact dsc_symm (h H m' P hd hS hP k (by omega) j (by omega)).2.2 l x σ

end YMFlow.M2.Proofs.BackstepM
