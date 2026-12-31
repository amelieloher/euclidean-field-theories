module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M1.Statements.Basics
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Laplace.Laplace02
public import YMFlow.Lib.Misc.Misc30
public import YMFlow.Lib.Taylor.Taylor16
public import YMFlow.Lib.Taylor.Taylor32
public import YMFlow.Lib.Torus.Torus03
public import YMFlow.Lib.Torus.Torus04

/-!
# YMFlow.Lib.Laplace.Laplace06

Library subject `Laplace`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.CovOps.LinField`
- `YMFlow.M2.Proofs.LaplaceAsymp.Comp`
- `YMFlow.M2.Proofs.LaplaceAsymp.Laplace`
- `YMFlow.M2.Proofs.LaplaceAsymp.LaplaceMain`
- `YMFlow.M3.Proofs.Spin.FourC`
- `YMFlow.M2.Proofs.PertStep.Maxwell`
- `YMFlow.M2.Proofs.PertStep.Unique`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Laplace

open YMFlow
variable {N : ℕ}

/-- `x₀` on the links in direction `1`, the exponent of `U^{(s)}` in units of `s`. -/
def th1 (e : Link ℤ) : ℝ := if e.2 = 1 then (e.1 0 : ℝ) else 0

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Finset
open scoped Nat

theorem pow_sum_eq (a : ℕ → ℝ) (s : ℝ) (n v M : ℕ) (hM : v * n ≤ M) :
    (∑ j ∈ Icc 1 n, s ^ j * a j) ^ v =
      ∑ m ∈ range (M + 1), s ^ m * YMFlow.Lib.Torus.compSum (Fin v) n m (fun js => ∏ i, a (js i)) := by
  rw [← Fin.prod_const, prod_univ_sum]
  unfold YMFlow.Lib.Torus.compSum
  simp only [mul_sum]
  rw [sum_comm]
  have hset : Fintype.piFinset (fun _ : Fin v => Icc 1 n) =
      (YMFlow.Lib.Torus.PF (Fin v) n).filter fun js => ∀ i, 1 ≤ js i := by
    ext js
    simp only [Fintype.mem_piFinset, mem_Icc, mem_filter, YMFlow.Lib.Torus.mem_PF]
    exact ⟨fun h => ⟨fun i => (h i).2, fun i => (h i).1⟩, fun h i => ⟨h.2 i, h.1 i⟩⟩
  rw [hset, sum_filter]
  refine sum_congr rfl fun js hjs => ?_
  have hle : ∑ i, js i ≤ M := by
    have : ∑ i, js i ≤ ∑ _i : Fin v, n := sum_le_sum fun i _ => YMFlow.Lib.Torus.mem_PF.1 hjs i
    simp at this
    linarith
  have e : ∀ m ∈ range (M + 1), s ^ m * (if (∀ i, 1 ≤ js i) ∧ ∑ i, js i = m then
      ∏ i, a (js i) else 0) =
      if ∑ i, js i = m then (if ∀ i, 1 ≤ js i then s ^ (∑ i, js i) * ∏ i, a (js i) else 0) else 0 := by
    intro m _
    by_cases h1 : ∑ i, js i = m
    · subst h1
      by_cases h2 : ∀ i, 1 ≤ js i
      · simp [h2]
      · simp [h2]
    · simp [h1]
  rw [sum_congr rfl e, sum_ite_eq, if_pos (mem_range.2 (Nat.lt_succ_of_le hle))]
  split_ifs
  · rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  · rfl

theorem abs_compSum_le {β : Type} [Fintype β] [DecidableEq β] {K k : ℕ} {g : (β → ℕ) → ℝ} {Bd : ℝ}
    (hB : 0 ≤ Bd) (h : ∀ js : β → ℕ, (∀ b, 1 ≤ js b) → (∀ b, js b ≤ K) → |g js| ≤ Bd) :
    |YMFlow.Lib.Torus.compSum β K k g| ≤ (K + 1) ^ Fintype.card β * Bd := by
  unfold YMFlow.Lib.Torus.compSum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hc : ((YMFlow.Lib.Torus.PF β K).card : ℝ) = (K + 1) ^ Fintype.card β := by
    unfold YMFlow.Lib.Torus.PF
    rw [Fintype.card_piFinset]
    simp
  rw [← hc, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun js hjs => ?_
  split_ifs with h1
  · exact h js h1.1 (YMFlow.Lib.Torus.mem_PF.1 hjs)
  · simpa using hB

/-- **Truncated composition.** -/
theorem comp_trunc (n : ℕ) (g : ℕ → ℝ) (G : ℝ → ℝ) (ρ D : ℝ)
    (hD : ∀ u, |u| ≤ ρ → |G u - ∑ v ∈ range (n + 1), g v * u ^ v| ≤ D * |u| ^ (n + 1)) :
    ∃ C, ∀ (A s u : ℝ) (a : ℕ → ℝ), 1 ≤ A → 0 ≤ s → s ≤ 1 → (∀ j ∈ Icc 1 n, |a j| ≤ A) →
      |u - ∑ j ∈ Icc 1 n, s ^ j * a j| ≤ s ^ (n + 1) * A → |u| ≤ ρ →
      |G u - ∑ m ∈ range (n + 1), s ^ m *
          ∑ v ∈ range (n + 1), g v * YMFlow.Lib.Torus.compSum (Fin v) n m (fun js => ∏ i, a (js i))| ≤
        C * s ^ (n + 1) * A ^ ((n + 1) * (n + 1)) := by
  set P : ℕ := (n + 1) * (n + 1)
  refine ⟨|D| * (n + 1 : ℝ) ^ (n + 1) + ∑ v ∈ range (n + 1), |g v| *
      ((v : ℝ) * (n + 1 : ℝ) ^ v + ((v * n + n + 1 : ℕ) : ℝ) * (n + 1 : ℝ) ^ v), ?_⟩
  intro A s u a hA hs0 hs1 ha hu huρ
  have hA0 : 0 ≤ A := by linarith
  set p := ∑ j ∈ Icc 1 n, s ^ j * a j with hp
  have hApow : ∀ k, k ≤ P → A ^ k ≤ A ^ P := fun k hk => pow_le_pow_right₀ hA hk
  have hsn : 0 ≤ s ^ (n + 1) := pow_nonneg hs0 _
  -- bounds on `p` and `u`
  have hpb : |p| ≤ n * s * A := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Icc 1 n, |s ^ j * a j| ≤ ∑ _j ∈ Icc 1 n, s * A := by
          refine sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
          have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
          have : s ^ j ≤ s := by
            calc s ^ j ≤ s ^ 1 := pow_le_pow_of_le_one hs0 hs1 hj1
              _ = s := pow_one s
          exact mul_le_mul this (ha j hj) (abs_nonneg _) hs0
      _ = n * s * A := by simp; ring
  have hsn1 : s ^ (n + 1) ≤ s := by
    calc s ^ (n + 1) ≤ s ^ 1 := pow_le_pow_of_le_one hs0 hs1 (by omega)
      _ = s := pow_one s
  have hub : |u| ≤ (n + 1) * s * A := by
    have h1 : |u| ≤ |u - p| + |p| := by
      have := abs_add_le (u - p) p
      simpa using this
    have h2 : s ^ (n + 1) * A ≤ s * A := mul_le_mul_of_nonneg_right hsn1 hA0
    nlinarith
  have hmax : max |u| |p| ≤ (n + 1) * A := by
    refine max_le (hub.trans ?_) (hpb.trans ?_)
    · have : (n + 1 : ℝ) * s * A ≤ (n + 1) * 1 * A := by gcongr
      simpa using this
    · have : (n : ℝ) * s * A ≤ (n + 1) * 1 * A := by gcongr; linarith
      simpa using this
  -- the decomposition
  have hsplit : G u - ∑ m ∈ range (n + 1), s ^ m *
        ∑ v ∈ range (n + 1), g v * YMFlow.Lib.Torus.compSum (Fin v) n m (fun js => ∏ i, a (js i)) =
      (G u - ∑ v ∈ range (n + 1), g v * u ^ v) +
        ∑ v ∈ range (n + 1), g v * (u ^ v - p ^ v) +
        ∑ v ∈ range (n + 1), g v * (p ^ v - ∑ m ∈ range (n + 1), s ^ m *
          YMFlow.Lib.Torus.compSum (Fin v) n m (fun js => ∏ i, a (js i))) := by
    have hd : ∑ m ∈ range (n + 1), s ^ m *
        ∑ v ∈ range (n + 1), g v * YMFlow.Lib.Torus.compSum (Fin v) n m (fun js => ∏ i, a (js i)) =
        ∑ v ∈ range (n + 1), g v * ∑ m ∈ range (n + 1), s ^ m *
          YMFlow.Lib.Torus.compSum (Fin v) n m (fun js => ∏ i, a (js i)) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [hd]
    simp only [mul_sub, sum_sub_distrib]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  -- term 1
  have t1 : |G u - ∑ v ∈ range (n + 1), g v * u ^ v| ≤
      |D| * (n + 1 : ℝ) ^ (n + 1) * s ^ (n + 1) * A ^ P := by
    refine (hD u huρ).trans ?_
    have h1 : |u| ^ (n + 1) ≤ ((n + 1) * s * A) ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg _) hub _
    have h2 : ((n + 1 : ℝ) * s * A) ^ (n + 1) = (n + 1 : ℝ) ^ (n + 1) * s ^ (n + 1) * A ^ (n + 1) := by
      rw [mul_pow, mul_pow]
    have h3 : A ^ (n + 1) ≤ A ^ P := hApow _ (by simp only [P]; nlinarith)
    calc D * |u| ^ (n + 1) ≤ |D| * |u| ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self D) (pow_nonneg (abs_nonneg _) _)
      _ ≤ |D| * ((n + 1 : ℝ) ^ (n + 1) * s ^ (n + 1) * A ^ (n + 1)) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |D| * ((n + 1 : ℝ) ^ (n + 1) * s ^ (n + 1) * A ^ P) := by gcongr
      _ = _ := by ring
  -- term 2
  have t2 : ∀ v ∈ range (n + 1), |g v * (u ^ v - p ^ v)| ≤
      |g v| * ((v : ℝ) * (n + 1 : ℝ) ^ v) * s ^ (n + 1) * A ^ P := by
    intro v hv
    have hvn : v ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hv)
    rw [abs_mul, mul_assoc, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_pow_sub_pow_le u p v).trans ?_
    rcases Nat.eq_zero_or_pos v with h0 | hpos
    · subst h0; simp
    have hm : max |u| |p| ^ (v - 1) ≤ ((n + 1) * A) ^ (v - 1) :=
      pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax _
    have hA' : A * A ^ (v - 1) = A ^ v := by
      rw [← pow_succ']; congr 1; omega
    have hn1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hnv : ((n + 1 : ℝ)) ^ (v - 1) ≤ (n + 1 : ℝ) ^ v := pow_le_pow_right₀ hn1 (Nat.sub_le _ _)
    have hAv : A ^ v ≤ A ^ P := hApow _ (by simp only [P]; nlinarith)
    calc |u - p| * v * max |u| |p| ^ (v - 1)
        ≤ (s ^ (n + 1) * A) * v * ((n + 1) * A) ^ (v - 1) := by gcongr
      _ = v * (n + 1 : ℝ) ^ (v - 1) * s ^ (n + 1) * (A * A ^ (v - 1)) := by rw [mul_pow]; ring
      _ ≤ v * (n + 1 : ℝ) ^ v * s ^ (n + 1) * A ^ P := by
          rw [hA']; gcongr
      _ = _ := by ring
  -- term 3
  have t3 : ∀ v ∈ range (n + 1), |g v * (p ^ v - ∑ m ∈ range (n + 1), s ^ m *
      YMFlow.Lib.Torus.compSum (Fin v) n m (fun js => ∏ i, a (js i)))| ≤
      |g v| * (((v * n + n + 1 : ℕ) : ℝ) * (n + 1 : ℝ) ^ v) * s ^ (n + 1) * A ^ P := by
    intro v hv
    have hvn : v ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hv)
    rw [abs_mul, mul_assoc, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    set M := v * n + n with hM
    rw [hp, pow_sum_eq a s n v M (by omega)]
    have hsub : range (n + 1) ⊆ range (M + 1) := range_subset_range.2 (by omega)
    rw [← sum_sdiff hsub, add_sub_cancel_right]
    have hcs : ∀ m, |YMFlow.Lib.Torus.compSum (Fin v) n m (fun js => ∏ i, a (js i))| ≤ (n + 1 : ℝ) ^ v * A ^ v := by
      intro m
      have := abs_compSum_le (β := Fin v) (K := n) (k := m) (g := fun js => ∏ i, a (js i))
        (pow_nonneg hA0 v) fun js h1 h2 => abs_prod_le_pow ha js h1 h2
      simpa using this
    have hAv : A ^ v ≤ A ^ P := hApow _ (by simp only [P]; nlinarith)
    calc |∑ m ∈ range (M + 1) \ range (n + 1), s ^ m * YMFlow.Lib.Torus.compSum (Fin v) n m fun js => ∏ i, a (js i)|
        ≤ ∑ m ∈ range (M + 1) \ range (n + 1), |s ^ m * YMFlow.Lib.Torus.compSum (Fin v) n m fun js => ∏ i, a (js i)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ range (M + 1) \ range (n + 1), s ^ (n + 1) * ((n + 1 : ℝ) ^ v * A ^ v) := by
          refine sum_le_sum fun m hm => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hs0 _)]
          have hm' : n + 1 ≤ m := by
            simp only [mem_sdiff, mem_range, not_lt] at hm
            omega
          exact mul_le_mul (pow_le_pow_of_le_one hs0 hs1 hm') (hcs m) (abs_nonneg _) hsn
      _ ≤ ∑ _m ∈ range (M + 1), s ^ (n + 1) * ((n + 1 : ℝ) ^ v * A ^ v) :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity
      _ = ((M + 1 : ℕ) : ℝ) * (n + 1 : ℝ) ^ v * s ^ (n + 1) * A ^ v := by
          simp only [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ ((M + 1 : ℕ) : ℝ) * (n + 1 : ℝ) ^ v * s ^ (n + 1) * A ^ P := by gcongr
      _ = _ := by rw [hM]; ring
  have h2 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum t2)
  have h3 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum t3)
  have e : (|D| * (n + 1 : ℝ) ^ (n + 1) + ∑ v ∈ range (n + 1), |g v| *
      ((v : ℝ) * (n + 1 : ℝ) ^ v + ((v * n + n + 1 : ℕ) : ℝ) * (n + 1 : ℝ) ^ v)) * s ^ (n + 1) *
        A ^ P =
      |D| * (n + 1 : ℝ) ^ (n + 1) * s ^ (n + 1) * A ^ P +
        ∑ v ∈ range (n + 1), |g v| * ((v : ℝ) * (n + 1 : ℝ) ^ v) * s ^ (n + 1) * A ^ P +
        ∑ v ∈ range (n + 1), |g v| * (((v * n + n + 1 : ℕ) : ℝ) * (n + 1 : ℝ) ^ v) * s ^ (n + 1) *
          A ^ P := by
    simp only [add_mul, sum_mul, mul_add, sum_add_distrib]
    ring
  rw [e]
  linarith

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open MeasureTheory Finset
open scoped Nat
variable {ι : Type} [Fintype ι]

/-- `P_m(y) = Σ_{v ≤ n} ((-1)^v/v!) Σ_{j_1+⋯+j_v = m, 1 ≤ j_i ≤ n} Π_i Y_{j_i}(y)`: the coefficient of `s^m`
of `Σ_{v ≤ n} (-Σ_{j=1}^n s^j Y_j)^v / v!`. -/
def polyP {E : Type} (Y : ℕ → E → ℝ) (n m : ℕ) (y : E) : ℝ :=
  ∑ v ∈ range (n + 1), ((-1) ^ v / (v ! : ℝ)) * YMFlow.Lib.Torus.compSum (Fin v) n m (fun js => ∏ i, Y (js i) y)

theorem continuous_polyP {E : Type} [TopologicalSpace E] {Y : ℕ → E → ℝ} {n : ℕ}
    (hY : ∀ j, 1 ≤ j → j ≤ n → Continuous (Y j)) (m : ℕ) : Continuous (polyP Y n m) := by
  unfold polyP YMFlow.Lib.Torus.compSum
  refine continuous_finsetSum _ fun v _ => continuous_const.mul ?_
  refine continuous_finsetSum _ fun js hjs => ?_
  split_ifs with h
  · exact continuous_finsetProd _ fun i _ => hY _ (h.1 i) (YMFlow.Lib.Torus.mem_PF.1 hjs i)
  · exact continuous_const

/-- `|P_m(y)| ≤ C_P (1+|y|)^{n(n+2)}` for `|Y_j| ≤ C₁(1+|y|)^{j+2}`. -/
theorem abs_polyP_le {E : Type} [SeminormedAddCommGroup E] (n : ℕ) (C₁ : ℝ) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ (Y : ℕ → E → ℝ), (∀ j, 1 ≤ j → j ≤ n → ∀ y, |Y j y| ≤ C₁ * (1 + ‖y‖) ^ (j + 2)) →
      ∀ m y, |polyP Y n m y| ≤ CP * (1 + ‖y‖) ^ (n * (n + 2)) := by
  set A₀ : ℝ := max C₁ 1
  refine ⟨∑ v ∈ range (n + 1), (1 / (v ! : ℝ)) * ((n + 1) ^ v * A₀ ^ v), by positivity, ?_⟩
  intro Y hY m y
  have h1y : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  set A : ℝ := A₀ * (1 + ‖y‖) ^ (n + 2)
  have hA : ∀ j ∈ Icc 1 n, |Y j y| ≤ A := by
    intro j hj
    rw [mem_Icc] at hj
    calc |Y j y| ≤ C₁ * (1 + ‖y‖) ^ (j + 2) := hY j hj.1 hj.2 y
      _ ≤ A₀ * (1 + ‖y‖) ^ (n + 2) :=
        mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ h1y (by omega)) (by positivity)
          (by positivity)
  unfold polyP
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun v hv => ?_
  have hvn : v ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hv)
  rw [abs_mul]
  have hc : |((-1 : ℝ) ^ v / (v ! : ℝ))| = 1 / (v ! : ℝ) := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
  rw [hc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcs := abs_compSum_le (β := Fin v) (K := n) (k := m) (g := fun js => ∏ i, Y (js i) y)
    (Bd := A ^ v) (by positivity) fun js h1 h2 => abs_prod_le_pow hA js h1 h2
  rw [Fintype.card_fin] at hcs
  refine hcs.trans ?_
  have hpow : A ^ v ≤ A₀ ^ v * (1 + ‖y‖) ^ (n * (n + 2)) := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1y (by nlinarith)) (by positivity)
  calc ((n : ℝ) + 1) ^ v * A ^ v ≤ ((n : ℝ) + 1) ^ v * (A₀ ^ v * (1 + ‖y‖) ^ (n * (n + 2))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- The inner region, for one point (`t = |y|`, `σ t ≤ 1`, `s = σ^4`). -/
theorem laplace_inner (n : ℕ) {C₁ C₂ Cc : ℝ}
    (hCc : ∀ (A s u : ℝ) (a : ℕ → ℝ), 1 ≤ A → 0 ≤ s → s ≤ 1 → (∀ j ∈ Icc 1 n, |a j| ≤ A) →
      |u - ∑ j ∈ Icc 1 n, s ^ j * a j| ≤ s ^ (n + 1) * A → |u| ≤ 1 →
      |Real.exp (-u) - ∑ m ∈ range (n + 1), s ^ m * ∑ v ∈ range (n + 1), (-1) ^ v / (v ! : ℝ) *
        YMFlow.Lib.Torus.compSum (Fin v) n m (fun js => ∏ i, a (js i))| ≤ Cc * s ^ (n + 1) * A ^ ((n + 1) * (n + 1)))
    {σ t Ys0 : ℝ} {Yv : ℕ → ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hσC : σ * (∑ j ∈ Icc 1 n, |C₁| * 2 ^ (j + 2) + |C₂| * 2 ^ (n + 3)) ≤ 1)
    (ht : 0 ≤ t) (hin : σ * t ≤ 1) (Hpoly : ∀ j, 1 ≤ j → j ≤ n → |Yv j| ≤ C₁ * (1 + t) ^ (j + 2))
    (hT : |Ys0 - ∑ j ∈ range (n + 1), (σ ^ 4) ^ j * Yv j| ≤ C₂ * (σ ^ 4) ^ (n + 1) * (1 + t) ^ (n + 3)) :
    |Real.exp (-Ys0) - Real.exp (-Yv 0) * ∑ m ∈ range (n + 1), (σ ^ 4) ^ m *
        ∑ v ∈ range (n + 1), (-1) ^ v / (v ! : ℝ) * YMFlow.Lib.Torus.compSum (Fin v) n m (fun js => ∏ i, Yv (js i))| ≤
      Real.exp (-Yv 0) * (|Cc| * (σ ^ 4) ^ (n + 1) *
        ((max 1 (max C₁ C₂)) ^ ((n + 1) * (n + 1)) * (1 + t) ^ ((n + 3) * ((n + 1) * (n + 1))))) := by
  set s := σ ^ 4 with hs
  set Am : ℝ := max 1 (max C₁ C₂)
  have hAm1 : 1 ≤ Am := le_max_left _ _
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := pow_le_one₀ hσ0.le hσ1
  have hsn : 0 ≤ s ^ (n + 1) := by positivity
  have hσt : σ * (1 + t) ≤ 2 := by nlinarith
  set u := Ys0 - Yv 0 with hu
  have hsplit : ∑ j ∈ range (n + 1), s ^ j * Yv j = Yv 0 + ∑ j ∈ Icc 1 n, s ^ j * Yv j := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), pow_zero, one_mul]
    rfl
  have hu1 : |u - ∑ j ∈ Icc 1 n, s ^ j * Yv j| ≤ C₂ * s ^ (n + 1) * (1 + t) ^ (n + 3) := by
    rw [hsplit] at hT; rw [hu]; convert hT using 2; ring
  set A : ℝ := Am * (1 + t) ^ (n + 3) with hA
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le hAm1 (one_le_pow₀ (by linarith))
  have hYA : ∀ j ∈ Icc 1 n, |Yv j| ≤ A := by
    intro j hj
    rw [mem_Icc] at hj
    calc |Yv j| ≤ C₁ * (1 + t) ^ (j + 2) := Hpoly j hj.1 hj.2
      _ ≤ Am * (1 + t) ^ (n + 3) :=
        mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
          (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity) (by positivity)
  have huA : |u - ∑ j ∈ Icc 1 n, s ^ j * Yv j| ≤ s ^ (n + 1) * A := by
    refine hu1.trans ?_
    have : C₂ ≤ Am := (le_max_right _ _).trans (le_max_right _ _)
    calc C₂ * s ^ (n + 1) * (1 + t) ^ (n + 3) ≤ Am * s ^ (n + 1) * (1 + t) ^ (n + 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hsn) (by positivity)
      _ = _ := by rw [hA]; ring
  have h1 : |∑ j ∈ Icc 1 n, s ^ j * Yv j| ≤ ∑ j ∈ Icc 1 n, |C₁| * 2 ^ (j + 2) * σ := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [mem_Icc] at hj
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ j)]
    have hb := pow_bound hσ0.le hσ1 ht hσt j (j + 2) (by omega)
    calc s ^ j * |Yv j| ≤ s ^ j * (|C₁| * (1 + t) ^ (j + 2)) :=
          mul_le_mul_of_nonneg_left ((Hpoly j hj.1 hj.2).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (by positivity)
      _ = |C₁| * (s ^ j * (1 + t) ^ (j + 2)) := by ring
      _ ≤ |C₁| * (2 ^ (j + 2) * σ) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = |C₁| * 2 ^ (j + 2) * σ := by ring
  have h2 : C₂ * s ^ (n + 1) * (1 + t) ^ (n + 3) ≤ |C₂| * 2 ^ (n + 3) * σ := by
    have hb := pow_bound hσ0.le hσ1 ht hσt (n + 1) (n + 3) (by omega)
    calc C₂ * s ^ (n + 1) * (1 + t) ^ (n + 3) ≤ |C₂| * (s ^ (n + 1) * (1 + t) ^ (n + 3)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hsn)
            (by positivity)
      _ ≤ |C₂| * (2 ^ (n + 3) * σ) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = _ := by ring
  have hu_le : |u| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub u (∑ j ∈ Icc 1 n, s ^ j * Yv j)
    have e : σ * (∑ j ∈ Icc 1 n, |C₁| * 2 ^ (j + 2) + |C₂| * 2 ^ (n + 3)) =
        ∑ j ∈ Icc 1 n, |C₁| * 2 ^ (j + 2) * σ + |C₂| * 2 ^ (n + 3) * σ := by
      rw [mul_add, mul_sum]; congr 1; · exact sum_congr rfl fun j _ => by ring
      · ring
    linarith
  have hc := hCc A s u (fun j => Yv j) hA1 hs0.le hs1 hYA huA hu_le
  have e1 : Real.exp (-Ys0) = Real.exp (-Yv 0) * Real.exp (-u) := by
    rw [← Real.exp_add, hu]; congr 1; ring
  rw [e1, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (hc.trans ?_) (Real.exp_pos _).le
  have eA : A ^ ((n + 1) * (n + 1)) = Am ^ ((n + 1) * (n + 1)) * (1 + t) ^ ((n + 3) * ((n + 1) * (n + 1))) := by
    rw [hA, mul_pow, ← pow_mul]
  rw [eA]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hsn) (by positivity)

/-- **The pointwise bound.** -/
theorem laplace_pointwise (n : ℕ) {c₀ C₀ C₁ C₂ ρ s₁ : ℝ} (hρ : 0 < ρ) (hs₁ : 0 < s₁) :
    ∃ K σ₂ : ℝ, 0 ≤ K ∧ 0 < σ₂ ∧ σ₂ ≤ 1 ∧ ∀ (Ys : ℝ → EuclideanSpace ℝ ι → ℝ)
      (Y : ℕ → EuclideanSpace ℝ ι → ℝ) (S : ℝ → Set (EuclideanSpace ℝ ι)),
      LapHyp n c₀ C₀ C₁ C₂ ρ s₁ Ys Y S → ∀ σ, 0 < σ → σ ≤ σ₂ → ∀ y,
        |(S (σ ^ 4)).indicator (fun y => Real.exp (-Ys (σ ^ 4) y)) y -
            Real.exp (-Y 0 y) * ∑ m ∈ range (n + 1), (σ ^ 4) ^ m * polyP Y n m y| ≤
          (σ ^ 4) ^ (n + 1) * (K * ((1 + ‖y‖) ^ kExp n * Real.exp (-(c₀ * ‖y‖ ^ 2)))) := by
  obtain ⟨CP, hCP, hP⟩ := abs_polyP_le (E := EuclideanSpace ℝ ι) n C₁
  obtain ⟨Cc, hCc⟩ := comp_trunc n (fun v => (-1) ^ v / (v ! : ℝ)) (fun u => Real.exp (-u)) 1
    ((n + 1).succ / ((n + 1)! * (n + 1) : ℝ)) (exp_neg_taylor n)
  set Am : ℝ := max 1 (max C₁ C₂)
  set Cs : ℝ := ∑ j ∈ Icc 1 n, |C₁| * 2 ^ (j + 2) + |C₂| * 2 ^ (n + 3) with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  set σ₂ : ℝ := min 1 (min (ρ / 2) (min (1 / (Cs + 1)) s₁)) with hσ₂
  have hσ₂0 : 0 < σ₂ := lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) hs₁))
  refine ⟨Real.exp C₀ * (|Cc| * Am ^ ((n + 1) * (n + 1)) + (1 + (n + 1) * CP)), σ₂, by positivity,
    hσ₂0, min_le_left _ _, ?_⟩
  rintro Ys Y S ⟨H0, -, Hpoly, HTay, Hcoer, -⟩ σ hσ0 hσ y
  have hσ1 : σ ≤ 1 := hσ.trans (min_le_left _ _)
  have hσρ : σ ≤ ρ / 2 := hσ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσC : σ ≤ 1 / (Cs + 1) :=
    hσ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσs₁ : σ ≤ s₁ :=
    hσ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hσ4 : σ ^ 4 ≤ σ := by
    have : σ ^ 4 ≤ σ ^ 1 := pow_le_pow_of_le_one hσ0.le hσ1 (by norm_num)
    rwa [pow_one] at this
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hE0 : Real.exp (-Y 0 y) ≤ Real.exp C₀ * Real.exp (-(c₀ * ‖y‖ ^ 2)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [H0 y])
  have hsn : 0 ≤ (σ ^ 4) ^ (n + 1) := by positivity
  have hG0 : 0 ≤ (1 + ‖y‖) ^ kExp n * Real.exp (-(c₀ * ‖y‖ ^ 2)) := by positivity
  by_cases hin : σ * ‖y‖ ≤ 1
  · -- the inner region
    have hρy : σ ^ 4 * (1 + ‖y‖) ≤ ρ := by
      have h3 : σ ^ 3 ≤ σ := by
        calc σ ^ 3 ≤ σ ^ 1 := pow_le_pow_of_le_one hσ0.le hσ1 (by norm_num)
          _ = σ := pow_one σ
      have e : σ ^ 4 * (1 + ‖y‖) = σ ^ 3 * (σ * (1 + ‖y‖)) := by ring
      rw [e]
      have hσt : σ * (1 + ‖y‖) ≤ 2 := by nlinarith
      calc σ ^ 3 * (σ * (1 + ‖y‖)) ≤ σ * 2 := mul_le_mul h3 hσt (by positivity) hσ0.le
        _ ≤ ρ := by linarith
    obtain ⟨hyS, hT⟩ := HTay (σ ^ 4) (by positivity) (hσ4.trans hσs₁) y hρy
    rw [Set.indicator_of_mem hyS]
    have hσC' : σ * Cs ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hσC
      nlinarith
    have h := laplace_inner n hCc hσ0 hσ1 hσC' hy0 hin (fun j h1 h2 => Hpoly j h1 h2 y) hT
    refine h.trans ?_
    have hpow : (1 + ‖y‖) ^ ((n + 3) * ((n + 1) * (n + 1))) ≤ (1 + ‖y‖) ^ kExp n :=
      one_add_pow_le_kExp hy0 (by unfold kExp; omega)
    calc Real.exp (-Y 0 y) * (|Cc| * (σ ^ 4) ^ (n + 1) *
          (Am ^ ((n + 1) * (n + 1)) * (1 + ‖y‖) ^ ((n + 3) * ((n + 1) * (n + 1)))))
        ≤ (Real.exp C₀ * Real.exp (-(c₀ * ‖y‖ ^ 2))) * (|Cc| * (σ ^ 4) ^ (n + 1) *
          (Am ^ ((n + 1) * (n + 1)) * (1 + ‖y‖) ^ kExp n)) :=
          mul_le_mul hE0 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity))
            (by positivity)) (by positivity) (by positivity)
      _ = (σ ^ 4) ^ (n + 1) * (Real.exp C₀ * (|Cc| * Am ^ ((n + 1) * (n + 1))) *
            ((1 + ‖y‖) ^ kExp n * Real.exp (-(c₀ * ‖y‖ ^ 2)))) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hG0) hsn
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have : 0 ≤ 1 + (n + 1) * CP := by positivity
          linarith
  · -- the outer region
    push Not at hin
    have hs0 : 0 < σ ^ 4 := by positivity
    have hs1 : σ ^ 4 ≤ 1 := pow_le_one₀ hσ0.le hσ1
    set e := Real.exp C₀ * Real.exp (-(c₀ * ‖y‖ ^ 2)) with he
    have hI : |(S (σ ^ 4)).indicator (fun y => Real.exp (-Ys (σ ^ 4) y)) y| ≤ e := by
      by_cases hyS : y ∈ S (σ ^ 4)
      · rw [Set.indicator_of_mem hyS, abs_of_pos (Real.exp_pos _), he, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [Hcoer (σ ^ 4) hs0 (hσ4.trans hσs₁) y hyS])
      · rw [Set.indicator_of_notMem hyS, abs_zero]; positivity
    have hPsum : |∑ m ∈ range (n + 1), (σ ^ 4) ^ m * polyP Y n m y| ≤
        (n + 1) * CP * (1 + ‖y‖) ^ (n * (n + 2)) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ m ∈ range (n + 1), |(σ ^ 4) ^ m * polyP Y n m y|
          ≤ ∑ _m ∈ range (n + 1), CP * (1 + ‖y‖) ^ (n * (n + 2)) := by
            refine sum_le_sum fun m _ => ?_
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (σ ^ 4) ^ m)]
            calc (σ ^ 4) ^ m * |polyP Y n m y| ≤ 1 * |polyP Y n m y| :=
                  mul_le_mul_of_nonneg_right (pow_le_one₀ hs0.le hs1) (abs_nonneg _)
              _ ≤ CP * (1 + ‖y‖) ^ (n * (n + 2)) := by rw [one_mul]; exact hP Y Hpoly m y
        _ = (n + 1) * CP * (1 + ‖y‖) ^ (n * (n + 2)) := by
            rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    have hJ : |Real.exp (-Y 0 y) * ∑ m ∈ range (n + 1), (σ ^ 4) ^ m * polyP Y n m y| ≤
        e * ((n + 1) * CP * (1 + ‖y‖) ^ (n * (n + 2))) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hE0 hPsum (abs_nonneg _) (by positivity)
    refine (laplace_outer n hσ0 hy0 hin (by positivity) hCP hI hJ).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hsn
    have e2 : e * (1 + (n + 1) * CP) * (1 + ‖y‖) ^ kExp n =
        Real.exp C₀ * (1 + (n + 1) * CP) * ((1 + ‖y‖) ^ kExp n * Real.exp (-(c₀ * ‖y‖ ^ 2))) := by
      rw [he]; ring
    rw [e2]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hG0
    have : 0 ≤ |Cc| * Am ^ ((n + 1) * (n + 1)) := by positivity
    linarith

/-- The integrals `∫ e^{-Y_0} P_m` are bounded by a constant of the hypotheses. -/
theorem integral_Y0_polyP (n : ℕ) {c₀ C₀ C₁ : ℝ} (hc₀ : 0 < c₀) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Y : ℕ → EuclideanSpace ℝ ι → ℝ, (∀ y, c₀ * ‖y‖ ^ 2 - C₀ ≤ Y 0 y) →
      (∀ j, j ≤ n → Continuous (Y j)) →
      (∀ j, 1 ≤ j → j ≤ n → ∀ y, |Y j y| ≤ C₁ * (1 + ‖y‖) ^ (j + 2)) → ∀ m,
        Integrable (fun y => Real.exp (-Y 0 y) * polyP Y n m y) ∧
          |∫ y, Real.exp (-Y 0 y) * polyP Y n m y| ≤ D := by
  obtain ⟨CP, hCP, hP⟩ := abs_polyP_le (E := EuclideanSpace ℝ ι) n C₁
  set Q : EuclideanSpace ℝ ι → ℝ := fun y => (1 + ‖y‖) ^ (n * (n + 2)) * Real.exp (-c₀ * ‖y‖ ^ 2)
  refine ⟨Real.exp C₀ * CP * ∫ y, Q y, mul_nonneg (by positivity)
    (integral_nonneg fun y => by positivity), fun Y H0 Hc Hp m => ?_⟩
  have hcP := continuous_polyP (fun j h1 h2 => Hc j h2) (Y := Y) (n := n) m
  have hint := integrable_exp_Y0_mul hc₀ (Hc 0 (Nat.zero_le _)) H0 hcP (hP Y Hp m)
  refine ⟨hint, ?_⟩
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((integrable_poly_gauss (ι := ι) hc₀ _).const_mul _))
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hE : Real.exp (-Y 0 y) ≤ Real.exp C₀ * Real.exp (-c₀ * ‖y‖ ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [H0 y])
  calc Real.exp (-Y 0 y) * |polyP Y n m y|
      ≤ (Real.exp C₀ * Real.exp (-c₀ * ‖y‖ ^ 2)) * (CP * (1 + ‖y‖) ^ (n * (n + 2))) :=
        mul_le_mul hE (hP Y Hp m y) (abs_nonneg _) (by positivity)
    _ = Real.exp C₀ * CP * Q y := by simp only [Q]; ring

/-- **Laplace's method.** -/
theorem laplace_estimate (n : ℕ) {c₀ C₀ C₁ C₂ ρ s₁ : ℝ} (hc₀ : 0 < c₀) (hρ : 0 < ρ) (hs₁ : 0 < s₁) :
    ∃ C s₂ : ℝ, 0 < s₂ ∧ s₂ ≤ 1 ∧ ∀ (Ys : ℝ → EuclideanSpace ℝ ι → ℝ)
      (Y : ℕ → EuclideanSpace ℝ ι → ℝ) (S : ℝ → Set (EuclideanSpace ℝ ι)),
      LapHyp n c₀ C₀ C₁ C₂ ρ s₁ Ys Y S → ∀ s, 0 < s → s ≤ s₂ →
        |(∫ y, (S s).indicator (fun y => Real.exp (-Ys s y)) y) -
            ∑ m ∈ range (n + 1), s ^ m * ∫ y, Real.exp (-Y 0 y) * polyP Y n m y| ≤ C * s ^ (n + 1) := by
  obtain ⟨K, σ₂, hK, hσ₂, hσ₂1, hpt⟩ := laplace_pointwise (ι := ι) n (c₀ := c₀) (C₀ := C₀) (C₁ := C₁)
    (C₂ := C₂) hρ hs₁
  obtain ⟨D, -, hD⟩ := integral_Y0_polyP (ι := ι) n (C₀ := C₀) (C₁ := C₁) hc₀
  set Q : EuclideanSpace ℝ ι → ℝ := fun y => (1 + ‖y‖) ^ kExp n * Real.exp (-(c₀ * ‖y‖ ^ 2))
  have hQ : Integrable Q := by
    refine (integrable_poly_gauss (ι := ι) hc₀ (kExp n)).congr
      (Filter.Eventually.of_forall fun y => ?_)
    simp only [Q, neg_mul]
  refine ⟨K * ∫ y, Q y, min (σ₂ ^ 4) s₁, lt_min (by positivity) hs₁,
    (min_le_left _ _).trans (pow_le_one₀ hσ₂.le hσ₂1), ?_⟩
  intro Ys Y S hH s hs hs₂'
  have hs₂ : s ≤ σ₂ ^ 4 := hs₂'.trans (min_le_left _ _)
  have hss₁ : s ≤ s₁ := hs₂'.trans (min_le_right _ _)
  obtain ⟨H0, Hc, Hp, HT, Hcoer, Hm⟩ := hH
  set σ : ℝ := s ^ ((4 : ℕ)⁻¹ : ℝ) with hσd
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos hs _
  have hσ4 : σ ^ 4 = s := Real.rpow_inv_natCast_pow hs.le (by norm_num)
  have hσle : σ ≤ σ₂ := by
    by_contra h
    push Not at h
    have := pow_lt_pow_left₀ h hσ₂.le (by norm_num : (4 : ℕ) ≠ 0)
    rw [hσ4] at this
    linarith
  have hs1 : s ≤ 1 := hs₂.trans (pow_le_one₀ hσ₂.le hσ₂1)
  have hp := hpt Ys Y S ⟨H0, Hc, Hp, HT, Hcoer, Hm⟩ σ hσ0 hσle
  rw [hσ4] at hp
  -- the integrands
  set f : EuclideanSpace ℝ ι → ℝ := (S s).indicator fun y => Real.exp (-Ys s y) with hf
  set g : EuclideanSpace ℝ ι → ℝ := fun y => Real.exp (-Y 0 y) * ∑ m ∈ range (n + 1), s ^ m * polyP Y n m y
  have hgi : ∀ m ∈ range (n + 1), Integrable (fun y => s ^ m * (Real.exp (-Y 0 y) * polyP Y n m y)) :=
    fun m _ => ((hD Y H0 Hc Hp m).1).const_mul _
  have hg_eq : g = fun y => ∑ m ∈ range (n + 1), s ^ m * (Real.exp (-Y 0 y) * polyP Y n m y) := by
    funext y; simp only [g, mul_sum]; refine sum_congr rfl fun m _ => by ring
  have hgI : Integrable g := by rw [hg_eq]; exact integrable_finsetSum _ hgi
  have hgint : ∫ y, g y = ∑ m ∈ range (n + 1), s ^ m * ∫ y, Real.exp (-Y 0 y) * polyP Y n m y := by
    rw [hg_eq, integral_finsetSum _ hgi]
    exact sum_congr rfl fun m _ => integral_const_mul _ _
  have hfI : Integrable f := by
    refine ((integrable_poly_gauss (ι := ι) hc₀ 0).const_mul (Real.exp C₀)).mono' (Hm s hs hss₁)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    by_cases hy : y ∈ S s
    · rw [hf, Set.indicator_of_mem hy, abs_of_pos (Real.exp_pos _), pow_zero, one_mul, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [Hcoer s hs hss₁ y hy])
    · rw [hf, Set.indicator_of_notMem hy, abs_zero]; positivity
  rw [← hgint, ← integral_sub hfI hgI, ← Real.norm_eq_abs]
  have hb := norm_integral_le_of_norm_le ((hQ.const_mul K).const_mul (s ^ (n + 1)))
    (Filter.Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hp y))
  refine hb.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_const_mul]
  ring

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open Filter Topology
open YMFlow
variable {ι : Type*}

theorem summable_cx (c : ι → ℂ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M)
    (n : ℕ) (k : Dir → ℝ) : Summable fun i => c i * (YMFlow.Lib.Torus.Ld (d i) k : ℂ) ^ n := by
  have := YMFlow.Lib.Torus.summable_mom c d hc (Fin.elim0 : Fin 0 → Dir → ℝ) n k
  simpa using this

/-- `|g(k) - Σ_{n<q} (-i)^n/n! Σc(k·d)^n| ≤ B|k|^q`. -/
theorem gS_taylor (c : ι → ℂ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M)
    (q : ℕ) (k : Dir → ℝ) :
    ‖YMFlow.Lib.Torus.gS c d k - ∑ n ∈ Finset.range q, ((-Complex.I) ^ n / (n.factorial : ℂ)) *
        ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) k : ℂ) ^ n‖ ≤ (∑' i, ‖c i‖ * (4 * ‖d i‖) ^ q) * ‖k‖ ^ q := by
  have hph : Summable fun i => YMFlow.Lib.Torus.ph (c i) (YMFlow.Lib.Torus.Ld (d i) k) :=
    Summable.of_norm_bounded (YMFlow.Lib.Torus.summable_w c d hc 0) fun i => by rw [YMFlow.Lib.Torus.norm_ph]; simp
  have hbd : ∀ i, ‖c i * YMFlow.Lib.Torus.Rq q (-(YMFlow.Lib.Torus.Ld (d i) k))‖ ≤ ‖c i‖ * (4 * ‖d i‖) ^ q * ‖k‖ ^ q := by
    intro i
    rw [norm_mul]
    have hR : ‖YMFlow.Lib.Torus.Rq q (-(YMFlow.Lib.Torus.Ld (d i) k))‖ ≤ (4 * ‖d i‖ * ‖k‖) ^ q := by
      refine (YMFlow.Lib.Torus.norm_Rq_le q _).trans (pow_le_pow_left₀ (abs_nonneg _) ?_ q)
      rw [abs_neg, ← Real.norm_eq_abs]
      exact ((YMFlow.Lib.Torus.Ld (d i)).le_opNorm k).trans (mul_le_mul_of_nonneg_right (YMFlow.Lib.Torus.norm_Ld_le _) (norm_nonneg _))
    calc ‖c i‖ * ‖YMFlow.Lib.Torus.Rq q (-(YMFlow.Lib.Torus.Ld (d i) k))‖ ≤ ‖c i‖ * (4 * ‖d i‖ * ‖k‖) ^ q :=
          mul_le_mul_of_nonneg_left hR (norm_nonneg _)
      _ = ‖c i‖ * (4 * ‖d i‖) ^ q * ‖k‖ ^ q := by ring
  have hRs : Summable fun i => ‖c i * YMFlow.Lib.Torus.Rq q (-(YMFlow.Lib.Torus.Ld (d i) k))‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd ((YMFlow.Lib.Torus.summable_w c d hc q).mul_right _)
  have e : ∑ n ∈ Finset.range q, ((-Complex.I) ^ n / (n.factorial : ℂ)) * ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) k : ℂ) ^ n =
      ∑' i, (YMFlow.Lib.Torus.ph (c i) (YMFlow.Lib.Torus.Ld (d i) k) - c i * YMFlow.Lib.Torus.Rq q (-(YMFlow.Lib.Torus.Ld (d i) k))) := by
    rw [tsum_congr fun i => YMFlow.Lib.Torus.ph_sub_Rq (c i) (YMFlow.Lib.Torus.Ld (d i) k) q,
      Summable.tsum_finsetSum fun n _ => (summable_cx c d hc n k).mul_left _]
    exact Finset.sum_congr rfl fun n _ => tsum_mul_left.symm
  rw [e, YMFlow.Lib.Torus.gS, ← hph.tsum_sub (hph.sub hRs.of_norm),
    tsum_congr fun i => show YMFlow.Lib.Torus.ph (c i) (YMFlow.Lib.Torus.Ld (d i) k) - (YMFlow.Lib.Torus.ph (c i) (YMFlow.Lib.Torus.Ld (d i) k) - c i * YMFlow.Lib.Torus.Rq q (-(YMFlow.Lib.Torus.Ld (d i) k))) =
      c i * YMFlow.Lib.Torus.Rq q (-(YMFlow.Lib.Torus.Ld (d i) k)) by ring]
  refine (norm_tsum_le_tsum_norm hRs).trans ?_
  refine (Summable.tsum_le_tsum hbd hRs ((YMFlow.Lib.Torus.summable_w c d hc q).mul_right _)).trans (le_of_eq ?_)
  rw [tsum_mul_right]

/-- **The moments of order `0` and `2`** from `|g(k) - δ|k|²| ≤ C|k|³`. -/
theorem mom_extract (c : ι → ℂ) (d : ι → Dir → ℝ) (hc : ∀ M : ℕ, Summable fun i => ‖c i‖ * ‖d i‖ ^ M)
    (σ : ι ≃ ι) (hσc : ∀ i, c (σ i) = c i) (hσd : ∀ i, d (σ i) = -d i) (δ C : ℝ)
    (hbd : ∀ k : Dir → ℝ, ‖k‖ ≤ 1 → ‖YMFlow.Lib.Torus.gS c d k - ((δ * esq k : ℝ) : ℂ)‖ ≤ C * ‖k‖ ^ 3) :
    (∑' i, c i = 0) ∧ ∀ v w : Dir → ℝ,
      ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) v : ℂ) * (YMFlow.Lib.Torus.Ld (d i) w : ℂ) = ((-2 * δ * ∑ a, v a * w a : ℝ) : ℂ) := by
  have key : ∀ v : Dir → ℝ, (∑' i, c i = 0) ∧
      ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) v : ℂ) ^ 2 = ((-2 * δ * esq v : ℝ) : ℂ) := by
    intro v
    have hodd : ∀ k : Dir → ℝ, ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) k : ℂ) ^ 1 = 0 := by
      intro k
      have := YMFlow.Lib.Torus.odd_mom_zero c d σ hσc hσd (Fin.elim0 : Fin 0 → Dir → ℝ) 1 k (by decide)
      simpa using this
    have hpoly := poly_vanish (∑' i, c i)
      (-(1 / 2 : ℂ) * ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) v : ℂ) ^ 2 - ((δ * esq v : ℝ) : ℂ))
      ((∑' i, ‖c i‖ * (4 * ‖d i‖) ^ 3 + C) * ‖v‖ ^ 3) (1 / (‖v‖ + 1)) (by positivity) (fun s hs hs' => ?_)
    · obtain ⟨h0, h2⟩ := hpoly
      refine ⟨h0, ?_⟩
      push_cast at h2 ⊢
      linear_combination (-2) * h2
    · have hk : ‖s • v‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        have h1 : s * (‖v‖ + 1) < 1 := by
          rw [lt_div_iff₀ (by positivity)] at hs'
          exact hs'
        nlinarith [norm_nonneg v]
      have h1 := gS_taylor c d hc 3 (s • v)
      have h2 := hbd (s • v) hk
      have hT : ∑ n ∈ Finset.range 3, ((-Complex.I) ^ n / (n.factorial : ℂ)) *
          ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) (s • v) : ℂ) ^ n =
          ∑' i, c i + (s : ℂ) ^ 2 * (-(1 / 2 : ℂ) * ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) v : ℂ) ^ 2) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        rw [hodd (s • v)]
        simp only [YMFlow.Lib.Torus.Ld_smul]
        have e2 : ∑' i, c i * (((s * YMFlow.Lib.Torus.Ld (d i) v : ℝ)) : ℂ) ^ 2 =
            (s : ℂ) ^ 2 * ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) v : ℂ) ^ 2 := by
          rw [← tsum_mul_left]
          exact tsum_congr fun i => by push_cast; ring
        rw [e2]
        simp [Nat.factorial]
        ring_nf
      have he : ((δ * esq (s • v) : ℝ) : ℂ) = (s : ℂ) ^ 2 * ((δ * esq v : ℝ) : ℂ) := by
        simp only [esq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        push_cast
        ring
      rw [hT] at h1
      rw [he] at h2
      calc ‖∑' i, c i + (s : ℂ) ^ 2 * (-(1 / 2 : ℂ) * ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) v : ℂ) ^ 2 -
            ((δ * esq v : ℝ) : ℂ))‖
          = ‖(YMFlow.Lib.Torus.gS c d (s • v) - (s : ℂ) ^ 2 * ((δ * esq v : ℝ) : ℂ)) -
              (YMFlow.Lib.Torus.gS c d (s • v) - (∑' i, c i + (s : ℂ) ^ 2 * (-(1 / 2 : ℂ) *
                ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) v : ℂ) ^ 2)))‖ := by ring_nf
        _ ≤ ‖YMFlow.Lib.Torus.gS c d (s • v) - (s : ℂ) ^ 2 * ((δ * esq v : ℝ) : ℂ)‖ +
            ‖YMFlow.Lib.Torus.gS c d (s • v) - (∑' i, c i + (s : ℂ) ^ 2 * (-(1 / 2 : ℂ) *
                ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) v : ℂ) ^ 2))‖ := norm_sub_le _ _
        _ ≤ C * ‖s • v‖ ^ 3 + (∑' i, ‖c i‖ * (4 * ‖d i‖) ^ 3) * ‖s • v‖ ^ 3 := add_le_add h2 h1
        _ = (∑' i, ‖c i‖ * (4 * ‖d i‖) ^ 3 + C) * ‖v‖ ^ 3 * s ^ 3 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
          ring
  refine ⟨(key 0).1, fun v w => ?_⟩
  have hv := (key v).2
  have hw := (key w).2
  have hvw := (key (v + w)).2
  have hs : ∀ u : Dir → ℝ, Summable fun i => c i * (YMFlow.Lib.Torus.Ld (d i) u : ℂ) ^ 2 := fun u => summable_cx c d hc 2 u
  have hsvw : Summable fun i => c i * (YMFlow.Lib.Torus.Ld (d i) v : ℂ) * (YMFlow.Lib.Torus.Ld (d i) w : ℂ) := by
    have := YMFlow.Lib.Torus.summable_mom c d hc ![v] 1 w
    simpa using this
  have e1 : ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) (v + w) : ℂ) ^ 2 = ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) v : ℂ) ^ 2 +
      2 * ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) v : ℂ) * (YMFlow.Lib.Torus.Ld (d i) w : ℂ) + ∑' i, c i * (YMFlow.Lib.Torus.Ld (d i) w : ℂ) ^ 2 := by
    rw [← tsum_mul_left, ← (hs v).tsum_add (hsvw.mul_left 2), ← ((hs v).add (hsvw.mul_left 2)).tsum_add (hs w)]
    exact tsum_congr fun i => by rw [map_add]; push_cast; ring
  have e2 : esq (v + w) = esq v + 2 * ∑ a, v a * w a + esq w := by
    simp only [esq, Pi.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [e1, hv, hw, e2] at hvw
  push_cast at hvw ⊢
  linear_combination hvw / 2

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow
variable {N : ℕ}

/-- The kernel of local terms is the scalar part of `D²W(1)`. -/
theorem kernel_eq_formKern {c : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c Cj) :
    W.kernel = M2.QuadForm.formKern (coverForm W.a 2 one_le_two) := by
  unfold LocalTerms.kernel M2.QuadForm.formKern
  congr 1
  funext e e' X Y
  exact YMFlow.Lib.Taylor.hessian_eq_coverForm W e e' X Y

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem formKern_actionForms {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (k : ℕ) (hk : k < q + 1) :
    M2.QuadForm.formKern (actionForms W k 2) = (W ⟨k, hk⟩).kernel := by
  rw [kernel_eq_formKern]
  unfold actionForms
  rw [dif_pos one_le_two, dif_pos hk]

/-- The Maxwell coefficients of `D²W_k(1)` at a level with (ii). -/
theorem maxwell_actionForms {K : Construction N ε} {c : ℝ} {Cj : ℕ → ℝ} {q m : ℕ}
    {W : Fin (q + 1) → LocalAction N c Cj} (hL : YMFlow.M2.PertLevel K q m W) (k : ℕ) :
    (M2.QuadForm.formKern (actionForms W k 2)).HasMaxwell (if k = 0 then 1 else 0) := by
  by_cases hk : k < q + 1
  · rw [formKern_actionForms W k hk]
    split_ifs with h0
    · subst h0
      have e : (⟨0, hk⟩ : Fin (q + 1)) = 0 := rfl
      rw [e]
      exact hL.2.1
    · exact hL.2.2.1 ⟨k, hk⟩ h0
  · have e : actionForms W k 2 = 0 := by
      unfold actionForms
      rw [dif_pos one_le_two, dif_neg hk]
    rw [e, formKern_zero', if_neg (by omega)]
    exact hasMaxwell_zero

end YMFlow.Lib.Laplace

namespace YMFlow.Lib.Laplace

open YMFlow
variable {N : ℕ}

theorem hasMaxwell_add {X Y : Kern} {π₁ π₂ : ℝ} (hX : X.HasMaxwell π₁) (hY : Y.HasMaxwell π₂) :
    (X + Y).HasMaxwell (π₁ + π₂) := by
  obtain ⟨hX1, C1, hX2⟩ := hX
  obtain ⟨hY1, C2, hY2⟩ := hY
  refine ⟨fun i i' => ?_, C1 + C2, fun k => ?_⟩
  · refine Summable.of_nonneg_of_le (fun z => abs_nonneg _) (fun z => ?_) ((hX1 i i').add (hY1 i i'))
    simp only [Pi.add_apply]
    exact abs_add_le _ _
  · rw [symbolK_add hX1 hY1]
    have e : X.symbolK k + Y.symbolK k - (((π₁ + π₂ : ℝ)) : ℂ) • symbolK0 k =
        (X.symbolK k - (π₁ : ℂ) • symbolK0 k) + (Y.symbolK k - (π₂ : ℂ) • symbolK0 k) := by
      push_cast
      rw [add_smul]
      abel
    rw [e]
    refine (YMFlow.Lib.Misc.mnorm_add _ _).trans ?_
    have h1 := hX2 k
    have h2 := hY2 k
    linarith

end YMFlow.Lib.Laplace
