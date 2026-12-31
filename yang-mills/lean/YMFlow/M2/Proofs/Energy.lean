module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.M2.Statements.Contraction

/-!
# Theorem 4.2 (t.energy): the energy at every scale

The remainders climb from order `1/2` (l.start) by steps of `1/2` (p.onestep, p.contraction) to order `q+1`.
For (e.betaflow) we read a flow of order `q+1` (p.perturbative) at `u = q+1` with `ε = 1/2`, identify its
numbers with those of the given flow (`FlowUnique`) and bound the extra coefficient `a_{m,q+1}` by its limit.
-/

public section

namespace YMFlow.M2.Proofs.Energy

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The ladder: the remainders are of order `k/2` for `1 ≤ k ≤ 2q+2`. -/
private theorem ladder (hS : M2.Start.Stmt N ε K) (hO : M2.OneStep.Stmt N ε K)
    (hC : M2.ContractionStep.Stmt N ε K) (q : ℕ) (Fd : PertFlow K q) :
    ∀ k : ℕ, 1 ≤ k → k ≤ 2 * q + 2 → RemaindersOfOrder K q Fd.W ((k : ℝ) / 2) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro _; simpa using hS q Fd
  | succ k hk ih =>
    intro hk2
    have hu1 : (1 : ℝ) / 2 ≤ (k : ℝ) / 2 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hu2 : (k : ℝ) / 2 ≤ (q : ℝ) + 1 / 2 := by
      have : (k : ℝ) ≤ 2 * q + 1 := by exact_mod_cast (by omega : k ≤ 2 * q + 1)
      linarith
    have hR := ih (by omega)
    have h := (hC q Fd _ hu1 hu2 hR (hO q Fd _ hu1 hu2 hR)).1
    have he : (k : ℝ) / 2 + 1 / 2 = ((k + 1 : ℕ) : ℝ) / 2 := by push_cast; ring1
    rwa [he] at h

/-- The coefficient `a_{m,q+1}` of a flow of order `q+1` is bounded in `m`. -/
private theorem coeff_bounded {q : ℕ} (Fd : PertFlow K (q + 1)) :
    ∃ B : ℝ, ∀ m, |Fd.a m (q + 1)| ≤ B := by
  obtain ⟨c', _, hc', _, ⟨C₂, hC₂⟩, _⟩ := Fd.isLimit
  refine ⟨|Fd.ainf (q + 1)| + |C₂|, fun m => ?_⟩
  have h := hC₂ m (q + 1) (by omega) le_rfl
  have he : Real.exp (-(c' * m)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ c' * m := mul_nonneg hc'.le (Nat.cast_nonneg m)
    linarith
  have he0 : 0 ≤ Real.exp (-(c' * m)) := (Real.exp_pos _).le
  have h2 : C₂ * Real.exp (-(c' * m)) ≤ |C₂| :=
    (mul_le_mul_of_nonneg_right (le_abs_self C₂) he0).trans
      (mul_le_of_le_one_right (abs_nonneg _) he)
  have h3 := abs_sub_abs_le_abs_sub (Fd.a m (q + 1)) (Fd.ainf (q + 1))
  linarith

/-- The algebra of (e.betaflow): with `λ = (β₁ - β - Σ_{h ≤ q+1} a'_h β^{1-h}) / β`, `a'_h = a_h` for
`h ≤ q`, `|λ| ≤ C₁ β^{-(q+1)}` and `|a'_{q+1}| ≤ B`, the defect of order `q` is at most `(C₁+B) β^{-q}`. -/
private theorem defect_bound (q : ℕ) (β β₁ C₁ B : ℝ) (a a' : ℕ → ℝ) (hβ : 0 < β)
    (ha : ∀ h, 1 ≤ h → h ≤ q → a h = a' h) (hB : |a' (q + 1)| ≤ B)
    (hl : |(β₁ - β - ∑ h ∈ Finset.Icc 1 (q + 1), a' h * β ^ ((1 : ℝ) - h)) / β| ≤
      C₁ * β ^ (-(((q + 1 : ℕ) : ℝ) + 1 / 2) + 1 / 2)) :
    |β₁ - β - ∑ h ∈ Finset.Icc 1 q, a h * β ^ ((1 : ℝ) - h)| ≤ (C₁ + B) * β ^ (-(q : ℝ)) := by
  have hsum : ∑ h ∈ Finset.Icc 1 q, a h * β ^ ((1 : ℝ) - h) =
      ∑ h ∈ Finset.Icc 1 q, a' h * β ^ ((1 : ℝ) - h) :=
    Finset.sum_congr rfl fun h hh => by
      rw [Finset.mem_Icc] at hh
      rw [ha h hh.1 hh.2]
  have hsplit : ∑ h ∈ Finset.Icc 1 (q + 1), a' h * β ^ ((1 : ℝ) - h) =
      ∑ h ∈ Finset.Icc 1 q, a' h * β ^ ((1 : ℝ) - h) + a' (q + 1) * β ^ (-(q : ℝ)) := by
    rw [Finset.sum_Icc_succ_top (by omega)]
    rw [show (1 : ℝ) - ((q + 1 : ℕ) : ℝ) = -(q : ℝ) by push_cast; ring1]
  have hexp : -(((q + 1 : ℕ) : ℝ) + 1 / 2) + 1 / 2 = -(q : ℝ) + -1 := by push_cast; ring1
  rw [hexp, Real.rpow_add hβ, Real.rpow_neg_one] at hl
  obtain ⟨X, hXd⟩ : ∃ X, X = β₁ - β - ∑ h ∈ Finset.Icc 1 (q + 1), a' h * β ^ ((1 : ℝ) - h) := ⟨_, rfl⟩
  rw [← hXd] at hl
  have hX : β₁ - β - ∑ h ∈ Finset.Icc 1 q, a h * β ^ ((1 : ℝ) - h) =
      X + a' (q + 1) * β ^ (-(q : ℝ)) := by
    rw [hXd, hsum, hsplit]
    ring1
  have hp : 0 < β ^ (-(q : ℝ)) := Real.rpow_pos_of_pos hβ _
  have hXb : |X| ≤ C₁ * β ^ (-(q : ℝ)) := by
    rw [abs_div, abs_of_pos hβ, div_le_iff₀ hβ] at hl
    calc |X| ≤ C₁ * (β ^ (-(q : ℝ)) * β⁻¹) * β := hl
      _ = C₁ * β ^ (-(q : ℝ)) := by field_simp
  have hab : |a' (q + 1) * β ^ (-(q : ℝ))| ≤ B * β ^ (-(q : ℝ)) := by
    rw [abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right hB hp.le
  rw [hX]
  calc |X + a' (q + 1) * β ^ (-(q : ℝ))| ≤ |X| + |a' (q + 1) * β ^ (-(q : ℝ))| := abs_add_le _ _
    _ ≤ C₁ * β ^ (-(q : ℝ)) + B * β ^ (-(q : ℝ)) := add_le_add hXb hab
    _ = (C₁ + B) * β ^ (-(q : ℝ)) := by ring1

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε), (_root_.YMFlow.M2.Start.Stmt N ε K) →
    (_root_.YMFlow.M2.OneStep.Stmt N ε K) → (_root_.YMFlow.M2.ContractionStep.Stmt N ε K) →
    (_root_.YMFlow.M2.Perturbative.Stmt N ε K) → _root_.YMFlow.M2.Energy.Stmt N ε K := by
  intro N ε K hS hO hC hP
  refine ⟨fun q Fd => ?_, fun q Fd => ?_⟩
  · have h := ladder hS hO hC q Fd (2 * q + 2) (by omega) le_rfl
    have he : (((2 * q + 2 : ℕ) : ℝ) / 2) = (q : ℝ) + 1 := by push_cast; ring1
    rwa [he] at h
  · have hq : 1 ≤ q := Fd.isFlow.1
    obtain ⟨Fd'⟩ := hP.1 (q + 1) (by omega)
    have hR := ladder hS hO hC (q + 1) Fd' (2 * q + 2) (by omega) (by omega)
    have he : (((2 * q + 2 : ℕ) : ℝ) / 2) = ((q + 1 : ℕ) : ℝ) := by push_cast; ring1
    rw [he] at hR
    have hu1 : (1 : ℝ) / 2 ≤ ((q + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    have hu2 : ((q + 1 : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) + 1 / 2 := by linarith
    obtain ⟨C₁, hC₁⟩ := (hC (q + 1) Fd' _ hu1 hu2 hR (hO (q + 1) Fd' _ hu1 hu2 hR)).2 (1 / 2) (by norm_num)
    obtain ⟨B, hB⟩ := coeff_bounded Fd'
    have huniq := (hP.2 q (q + 1) Fd.c Fd'.c Fd.Cj Fd'.Cj Fd.a Fd'.a Fd.W Fd'.W Fd.isFlow Fd'.isFlow).1
    refine ⟨C₁ + B, fun F m hm => ?_⟩
    have hβ : 0 < F.βs m := by linarith [(F.adm m hm.prev).three_le]
    refine defect_bound q (F.βs m) (F.βs (m + 1)) C₁ B (Fd.a m) (Fd'.a m) hβ
      (fun h h1 h2 => huniq m h h1 (by omega)) (hB m) ?_
    exact hC₁ F m hm
end YMFlow.M2.Proofs.Energy
