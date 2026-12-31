module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Facts
public import YMFlow.Lib.Misc.Misc07
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.Misc.Misc20
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06

/-!
# YMFlow.Lib.SUChart.SUChart07

Library subject `SUChart`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.Lowest.Const`
- `YMFlow.M1.Proofs.Mixed.Chain`
- `YMFlow.M1.Proofs.PerRule.Chart`
- `YMFlow.M1.Proofs.SU.Exist`
- `YMFlow.M2.Proofs.CritField.Loc.Log`
- `YMFlow.M1.Proofs.Byparts.Grad`
- `YMFlow.M1.Proofs.Data.Core`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

open Filter Topology
variable {N : ℕ}

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

theorem logSU_one : logSU (1 : SU N) = 0 := by
  apply lie_ext
  show (skewPart (logSeries ((1 : SU N) : Mat N))).mat = 0
  have : logSeries ((1 : SU N) : Mat N) = 0 := by
    simp [logSeries]
  rw [this]
  simp [skewPart, Lie.mat]

omit [CommRing R] [DecidableEq R] in
theorem foldl_expMul {j : ℕ} (As : Fin j → Field R (Lie N)) (s : Fin j → ℝ) (e : Link R) :
    ∀ (l : List (Fin j)) (U : Field R (SU N)),
      (l.foldl (fun V i => expMul (s i • As i) V) U) e =
        (l.reverse.map fun i => expSU (s i • As i e)).prod * U e
  | [], U => by simp
  | a :: l, U => by
    rw [List.foldl_cons, foldl_expMul As s e l, List.reverse_cons, List.map_append, List.prod_append]
    simp [expMul, mul_assoc]

theorem ofFn_rev_eq {α : Type*} {j : ℕ} (φ : Fin j → α) :
    List.ofFn (fun i : Fin j => φ (Fin.rev i)) = ((List.finRange j).map φ).reverse := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp [List.getElem_reverse]
    congr 1
    ext
    simp [Fin.val_rev]
    omega

omit [CommRing R] [DecidableEq R] in
theorem expSeq_apply {j : ℕ} (As : Fin j → Field R (Lie N)) (s : Fin j → ℝ)
    (U : Field R (SU N)) (e : Link R) :
    expSeq As s U e = Psu (fun i => As i e) s * U e := by
  unfold expSeq
  rw [foldl_expMul]
  congr 1
  unfold Psu
  rw [ofFn_rev_eq (fun i : Fin j => expSU (s i • As i e)), List.map_reverse]

theorem norm_proj_le_one {ι : Type*} [Fintype ι] (e : ι) :
    ‖(ContinuousLinearMap.proj e : (ι → Lie N) →L[ℝ] Lie N)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => ?_
  simpa using norm_le_pi_norm h e

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
variable {N : ℕ}

theorem sum_theta {V : SU N} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) {θ : Fin N → ℝ}
    (h : mat V = cd W (fun j => Complex.exp (θ j * Complex.I))) :
    ∃ m : ℤ, ∑ j, θ j = 2 * Real.pi * m := by
  have h1 := mat_det V
  rw [h, cd_det hW, ← Complex.exp_sum, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  refine ⟨n, ?_⟩
  have : (((∑ j, θ j : ℝ) : ℂ)) * Complex.I = ((2 * Real.pi * n : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul, hn]
    ring
  exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero this)

theorem cd_mem_lieSub {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ))
    (l : Fin N → ℝ) (hs : ∑ j, l j = 0) : cd W (fun j => (l j : ℂ) * Complex.I) ∈ lieSub N := by
  refine ⟨?_, ?_⟩
  · rw [cd_star, ← cd_neg]
    congr 1
    ext j
    simp
  · rw [cd_trace hW, ← Finset.sum_mul, ← Complex.ofReal_sum, hs]
    simp

/-- The Lie algebra element `W diag(iλ) W⁻¹` of trace zero. -/
def lieOfCd {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ))
    (l : Fin N → ℝ) (hs : ∑ j, l j = 0) : Lie N :=
  ⟨cd W (fun j => (l j : ℂ) * Complex.I), cd_mem_lieSub hW l hs⟩

theorem lieOfCd_mat {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ))
    (l : Fin N → ℝ) (hs : ∑ j, l j = 0) :
    (lieOfCd hW l hs).mat = cd W (fun j => (l j : ℂ) * Complex.I) := rfl

theorem expSU_lieOfCd {V : SU N} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) {θ l : Fin N → ℝ}
    (h : mat V = cd W (fun j => Complex.exp (θ j * Complex.I)))
    (hl : ∀ j, Complex.exp (l j * Complex.I) = Complex.exp (θ j * Complex.I))
    (hs : ∑ j, l j = 0) : expSU (lieOfCd hW l hs) = V := by
  apply Subtype.ext
  change mat (expSU (lieOfCd hW l hs)) = mat V
  rw [mat_expSU, lieOfCd_mat, cd_exp hW, h]
  congr 1
  ext j
  simpa [Complex.exp_eq_exp_ℂ] using hl j

theorem sum_sq_le {θ : Fin N → ℝ} (hθ : ∀ j, |θ j| ≤ Real.pi) :
    ∑ j, θ j ^ 2 ≤ Real.pi ^ 2 / 4 * ∑ j, (2 - 2 * Real.cos (θ j)) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => YMFlow.Lib.Misc.sq_le_two_sub_two_cos _ (hθ j)

theorem S_nonneg (θ : Fin N → ℝ) : 0 ≤ ∑ j, (2 - 2 * Real.cos (θ j)) :=
  Finset.sum_nonneg fun j _ => by linarith [Real.cos_le_one (θ j)]

theorem S_ge {θ : Fin N → ℝ} (hθ : ∀ j, |θ j| ≤ Real.pi) (hsum : 2 * Real.pi ≤ |∑ j, θ j|) :
    16 ≤ N * ∑ j, (2 - 2 * Real.cos (θ j)) := by
  have h1 := sum_sq_le hθ
  have h2 : (∑ j, |θ j|) ^ 2 ≤ N * ∑ j, θ j ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |θ j|)
    simpa [sq_abs] using this
  have h3 : 2 * Real.pi ≤ ∑ j, |θ j| := hsum.trans (Finset.abs_sum_le_sum_abs _ _)
  have hpi := Real.pi_pos
  have h4 : (2 * Real.pi) ^ 2 ≤ (∑ j, |θ j|) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h5 : (2 * Real.pi) ^ 2 ≤ N * (Real.pi ^ 2 / 4 * ∑ j, (2 - 2 * Real.cos (θ j))) :=
    h4.trans (h2.trans (mul_le_mul_of_nonneg_left h1 hN))
  nlinarith [sq_pos_of_pos hpi]

/-- The bound `Σ l² ≤ (N³π)² S` for the corrected angles `l = θ - 2πm e₀`. -/
theorem sum_sq_corrected (hN : 0 < N) {θ : Fin N → ℝ} (hθ : ∀ j, |θ j| ≤ Real.pi) (m : ℤ)
    (hm : ∑ j, θ j = 2 * Real.pi * m) (j0 : Fin N) :
    ∑ j, (θ j - if j = j0 then 2 * Real.pi * m else 0) ^ 2 ≤
      ((N : ℝ) ^ 3 * Real.pi) ^ 2 * ∑ j, (2 - 2 * Real.cos (θ j)) := by
  have hpi := Real.pi_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hS := S_nonneg θ
  have hN6 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
  rcases eq_or_ne m 0 with h0 | h0
  · subst h0
    simp only [Int.cast_zero, mul_zero, ite_self, sub_zero]
    refine (sum_sq_le hθ).trans ?_
    have : Real.pi ^ 2 / 4 ≤ ((N : ℝ) ^ 3 * Real.pi) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_pos_of_pos hpi, one_le_pow₀ (n := 2) hN6]
    exact mul_le_mul_of_nonneg_right this hS
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs h0
      exact_mod_cast this
    have hsum : 2 * Real.pi ≤ |∑ j, θ j| := by
      rw [hm, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith
    have hG := S_ge hθ hsum
    have hmN : 2 * Real.pi * |(m : ℝ)| ≤ N * Real.pi := by
      have : |∑ j, θ j| ≤ ∑ j, |θ j| := Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ j, |θ j| ≤ ∑ _j : Fin N, Real.pi := Finset.sum_le_sum fun j _ => hθ j
      rw [hm, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at this
      simp at h2
      linarith
    have hl : ∀ j, |θ j - if j = j0 then 2 * Real.pi * m else 0| ≤ 2 * N * Real.pi := by
      intro j
      have : Real.pi ≤ N * Real.pi := by nlinarith
      split_ifs
      · calc |θ j - 2 * Real.pi * m| ≤ |θ j| + |2 * Real.pi * m| := abs_sub _ _
          _ ≤ Real.pi + N * Real.pi := by
            refine add_le_add (hθ j) ?_
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; exact hmN
          _ ≤ 2 * N * Real.pi := by nlinarith
      · rw [sub_zero]; exact (hθ j).trans (by nlinarith)
    calc ∑ j, (θ j - if j = j0 then 2 * Real.pi * m else 0) ^ 2
        ≤ ∑ _j : Fin N, (2 * N * Real.pi) ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hl j) 2
      _ = N * (2 * N * Real.pi) ^ 2 := by simp
      _ ≤ ((N : ℝ) ^ 3 * Real.pi) ^ 2 * ∑ j, (2 - 2 * Real.cos (θ j)) := by
        have hN0 : (0 : ℝ) < N := by linarith
        have : (N : ℝ) * (2 * N * Real.pi) ^ 2 * N ≤ ((N : ℝ) ^ 3 * Real.pi) ^ 2 * (N * ∑ j, (2 - 2 * Real.cos (θ j))) := by
          have h16 : (16 : ℝ) * ((N : ℝ) ^ 3 * Real.pi) ^ 2 ≤ ((N : ℝ) ^ 3 * Real.pi) ^ 2 * (N * ∑ j, (2 - 2 * Real.cos (θ j))) := by
            nlinarith [sq_nonneg ((N : ℝ) ^ 3 * Real.pi)]
          refine le_trans ?_ h16
          have h1 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
          have : (N : ℝ) * (2 * N * Real.pi) ^ 2 * N = 4 * N ^ 4 * Real.pi ^ 2 := by ring
          rw [this]
          have h2 : ((N : ℝ) ^ 3 * Real.pi) ^ 2 = N ^ 6 * Real.pi ^ 2 := by ring
          rw [h2]
          have h3 : (N : ℝ) ^ 4 ≤ N ^ 6 := pow_le_pow_right₀ hN1 (by norm_num)
          nlinarith [sq_pos_of_pos hpi]
        nlinarith

theorem exists_log (hN : 0 < N) (hD : YMFlow.Facts.Calc.DiagStmt N) (V : SU N) :
    ∃ A : Lie N, expSU A = V ∧ ‖A‖ ≤ ((N : ℝ) ^ 3 * Real.pi) * absSU V := by
  obtain ⟨W, hW, θ, hθ, h⟩ := YMFlow.Lib.Misc.exists_cd hD V
  obtain ⟨m, hm⟩ := sum_theta hW h
  have hθ' : ∀ j, |θ j| ≤ Real.pi := fun j => abs_le.mpr ⟨(hθ j).1.le, (hθ j).2⟩
  let j0 : Fin N := ⟨0, hN⟩
  let l : Fin N → ℝ := fun j => θ j - if j = j0 then 2 * Real.pi * m else 0
  have hs : ∑ j, l j = 0 := by
    simp only [l, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hm]
    ring
  have hl : ∀ j, Complex.exp (l j * Complex.I) = Complex.exp (θ j * Complex.I) := by
    intro j
    simp only [l]
    split_ifs
    · push_cast
      rw [sub_mul, Complex.exp_sub, show (2 * (Real.pi : ℂ) * m * Complex.I) =
        m * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, div_one]
    · simp
  refine ⟨lieOfCd hW l hs, expSU_lieOfCd hW h hl hs, ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hC : 0 ≤ (N : ℝ) ^ 3 * Real.pi := by positivity
  have hnn : 0 ≤ absSU V := Real.sqrt_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC hnn)).mp ?_
  rw [lie_norm_sq_cd hW (lieOfCd_mat hW l hs), mul_pow, absSU_sq_cd hN hW h]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (sum_sq_corrected hN hθ' m hm j0) hN'.le

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius Topology
variable {N : ℕ}

theorem expSU_zero' : expSU (0 : Lie N) = 1 := by
  apply Subtype.ext
  show NormedSpace.exp (0 : Lie N).mat = 1
  exact NormedSpace.exp_zero

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ}

theorem logSU_one_of {c₁ : ℝ} (hc : LogRadius N c₁) : logSU (1 : SU N) = 0 := by
  have := hc.2.2.2.1 0 (by simpa using hc.1)
  rwa [YMFlow.Lib.SUChart.expSU_zero'] at this

theorem logSU_one_Data (hS : Facts.SU.Stmt N) : logSU (1 : SU N) = 0 := by
  by_cases hN : N < 2
  · haveI := YMFlow.Lib.SUChart.subsingleton_lie hN
    exact Subsingleton.elim _ _
  · obtain ⟨c₁, hc⟩ := (hS (by omega)).2.2.2.2.2.1
    have := hc.2.2.2.1 0 (by simpa using hc.1)
    rwa [YMFlow.Lib.SUChart.expSU_zero'] at this

theorem logExp_zero (hS : Facts.SU.Stmt N) (s : ℝ) (A : Lie N) : YMFlow.Lib.Misc.logExp s A 0 = 0 := by
  unfold YMFlow.Lib.Misc.logExp
  rw [add_zero, expSU_mul_neg, YMFlow.Lib.SUChart.logSU_one_Data hS]

theorem hmap_zero {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hS : Facts.SU.Stmt N)
    (s : ℝ) (A : ι → Lie N) (ℓ : ι → E →L[ℝ] Lie N) : hmap s A ℓ 0 = 0 := by
  funext y
  simp [hmap, logExp_zero hS]

end YMFlow.Lib.SUChart
