module

public import YMFlow.M3.Proofs.Compare.FarC
public import YMFlow.M3.Proofs.Compare.SizeOps

/-!
# l.compare: polynomial growth in `R` of the families of a size

A family with a size (`TKer.HasSize`) of polynomial growth in `R` has coefficients at most `C R^k (1+|s|+|s'|)^K`
(`kr_of_hasSize`): the coefficients are the frame coefficients times polynomials of the flux (`eq_frameK`).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.Compare

open YMFlow YMFlow.M3 YMFlow.Lib.Ward

variable {N : ℕ} {S S' : Type}

/-- **Polynomial growth in `R` and in the positions.** -/
@[expose] def KR (dS : SiteData S) (dS' : SiteData S') (F : ℝ → TKer N S S') : Prop :=
  ∃ C k : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ n s s' α β,
    |F R n s s' α β| ≤ C * R ^ k * (1 + enorm4 (dS.pos s) + enorm4 (dS'.pos s')) ^ K

theorem adPow_bd (X : Lie N) : ∃ A : ℝ, 0 ≤ A ∧ ∀ k : ℕ, k ≤ 2 → ∀ α γ, |(adMat X ^ k) α γ| ≤ A := by
  refine ⟨∑ k ∈ Finset.range 3, ∑ α, ∑ γ, |(adMat X ^ k) α γ|, by positivity, fun k hk α γ => ?_⟩
  have h1 : |(adMat X ^ k) α γ| ≤ ∑ γ', |(adMat X ^ k) α γ'| :=
    Finset.single_le_sum (f := fun γ' => |(adMat X ^ k) α γ'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ γ)
  have h2 : ∑ γ', |(adMat X ^ k) α γ'| ≤ ∑ α', ∑ γ', |(adMat X ^ k) α' γ'| :=
    Finset.single_le_sum (f := fun α' => ∑ γ', |(adMat X ^ k) α' γ'|) (fun _ _ => by positivity) (Finset.mem_univ α)
  have h3 : ∑ α', ∑ γ', |(adMat X ^ k) α' γ'| ≤ ∑ k' ∈ Finset.range 3, ∑ α', ∑ γ', |(adMat X ^ k') α' γ'| :=
    Finset.single_le_sum (f := fun k' => ∑ α', ∑ γ', |(adMat X ^ k') α' γ'|) (fun _ _ => by positivity)
      (Finset.mem_range.2 (by omega))
  linarith

/-- `(R + d)^C ≤ R^{C⁺}(1 + d)^{⌈C⁺⌉}`. -/
theorem rpow_split {R d C : ℝ} (hR : 2 ≤ R) (hd : 0 ≤ d) :
    (R + d) ^ C ≤ R ^ max C 0 * (1 + d) ^ ⌈max C 0⌉₊ := by
  have hR0 : 0 < R := by linarith
  have h1 : (R + d) ^ C ≤ (R + d) ^ max C 0 := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
  have h2 : (R + d) ^ max C 0 ≤ (R * (1 + d)) ^ max C 0 :=
    Real.rpow_le_rpow (by linarith) (by nlinarith) (le_max_right _ _)
  rw [Real.mul_rpow hR0.le (by linarith)] at h2
  have h3 : (1 + d) ^ max C 0 ≤ (1 + d) ^ (⌈max C 0⌉₊ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h3
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hR0.le _)))

theorem mat_sum_entry_le (s : Finset ℕ) (M : ℕ → LieEnd N) (α β : LieIdx N) :
    |(∑ k ∈ s, M k) α β| ≤ ∑ k ∈ s, |M k α β| := by
  rw [Matrix.sum_apply]
  exact Finset.abs_sum_le_sum_abs _ _

/-- One term of `frameK_apply`. -/
theorem term_le {X : Lie N} {A : ℝ} (hAb : ∀ k : ℕ, k ≤ 2 → ∀ α γ, |(adMat X ^ k) α γ| ≤ A) {k : ℕ} (hk : k ≤ 2) (c : ℝ)
    (f : LieEnd N) (α β : LieIdx N) {B : ℝ} (hB : ∀ γ, |f γ β| ≤ B) :
    |((c • adMat X ^ k) * f) α β| ≤ |c| * ((Fintype.card (LieIdx N) : ℝ) * (A * B)) := by
  rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, abs_mul, Matrix.mul_apply]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
  refine (Finset.sum_le_sum (g := fun _ => A * B) fun γ _ => ?_).trans (le_of_eq ?_)
  · exact (abs_mul _ _).trans_le (mul_le_mul (hAb k hk α γ) (hB γ) (abs_nonneg _)
      ((abs_nonneg _).trans (hAb k hk α γ)))
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **A family with a size of polynomial growth grows polynomially.** -/
theorem kr_of_hasSize {T T' : Type} {X : Lie N} {dS : SiteData S} {dS' : SiteData S'} {typ : S → T} {typ' : S' → T'}
    {F : ℝ → TKer N S S'} {Sz : ℝ → ℝ} (h : TKer.HasSize X dS dS' typ typ' F Sz)
    (hS : ∃ C₁ k₁ : ℝ, 0 ≤ C₁ ∧ ∀ R, 2 ≤ R → Sz R ≤ C₁ * R ^ k₁) : KR dS dS' F := by
  obtain ⟨hSz0, -, C, hC⟩ := h
  obtain ⟨C₁, k₁, hC₁, hS⟩ := hS
  obtain ⟨A, hA, hAb⟩ := adPow_bd X
  set C' := max C 0
  set nL : ℝ := (Fintype.card (LieIdx N) : ℝ)
  have hnL : 0 ≤ nL := Nat.cast_nonneg _
  refine ⟨3 * (nL * (A * (|C| * C₁))), k₁ + C', by positivity, 6 + ⌈C'⌉₊, fun R hR n s s' α β => ?_⟩
  have hR0 : 0 < R := by linarith
  set p := dS.pos s
  set q := dS'.pos s'
  set d := enorm4 (p - q)
  set Y := 1 + enorm4 p + enorm4 q
  have hp := YMFlow.Lib.Misc.enorm4_nonneg p
  have hq := YMFlow.Lib.Misc.enorm4_nonneg q
  have hd : 0 ≤ d := YMFlow.Lib.Misc.enorm4_nonneg _
  have hdY : d ≤ enorm4 p + enorm4 q := by
    have := YMFlow.Lib.Taylor.enorm4_add_le p (-q)
    rwa [← sub_eq_add_neg, YMFlow.Lib.Taylor.enorm4_neg] at this
  have hY1 : 1 ≤ Y := by linarith
  have hkU : 1 + |YMFlow.Lib.Misc.kU p q| ≤ Y ^ 3 := by
    refine (kU_le p q).trans ?_
    have h1 : 1 + enorm4 p ≤ Y := by linarith
    have h2 : 1 + d ≤ Y := by linarith
    calc (1 + enorm4 p) * (1 + d) ^ 2 ≤ Y * Y ^ 2 :=
          mul_le_mul h1 (pow_le_pow_left₀ (by linarith) h2 2) (by positivity) (by linarith)
      _ = Y ^ 3 := by ring
  have hfB : ∀ j : ℕ, j ≤ 2 → ∀ γ, |YMFlow.Lib.Taylor.fc X dS dS' (F R) j s s' γ β| ≤
      |C| * C₁ * R ^ k₁ * (R ^ C' * Y ^ ⌈C'⌉₊) := fun j hj γ => by
    have e := hC R hR ⟨j, by omega⟩ s s' γ β
    have h1 : C * Sz R * (R + d) ^ C ≤ |C| * (C₁ * R ^ k₁) * (R ^ C' * Y ^ ⌈C'⌉₊) := by
      have hS0 := hSz0 R hR
      have hr := rpow_split (C := C) hR hd
      have hr' : (1 + d) ^ ⌈C'⌉₊ ≤ Y ^ ⌈C'⌉₊ := pow_le_pow_left₀ (by linarith) (by linarith) _
      have hb : (R + d) ^ C ≤ R ^ C' * Y ^ ⌈C'⌉₊ :=
        hr.trans (mul_le_mul_of_nonneg_left hr' (Real.rpow_nonneg hR0.le _))
      calc C * Sz R * (R + d) ^ C ≤ |C| * Sz R * (R + d) ^ C :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hS0)
              (Real.rpow_nonneg (by linarith) _)
        _ ≤ |C| * (C₁ * R ^ k₁) * (R ^ C' * Y ^ ⌈C'⌉₊) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hS R hR) (abs_nonneg _)) hb (Real.rpow_nonneg (by linarith) _)
              (by positivity)
    refine le_trans ?_ (h1.trans (le_of_eq (by ring)))
    exact e
  have hF := congrFun (congrFun (congrFun (congrFun (congrFun (YMFlow.Lib.Resolvent.eq_frameK X dS dS' (F R)) n) s) s') α) β
  rw [hF, YMFlow.Lib.Resolvent.frameK_apply]
  have hn : (n : ℕ) ≤ 2 := by omega
  set B := |C| * C₁ * R ^ k₁ * (R ^ C' * Y ^ ⌈C'⌉₊)
  have hB0 : 0 ≤ B := by positivity
  have hterm : ∀ k ∈ Finset.range (n + 1), |(((YMFlow.Lib.Misc.kU p q ^ k / (k.factorial : ℝ)) • adMat X ^ k) *
      YMFlow.Lib.Taylor.fc X dS dS' (F R) (n - k) s s') α β| ≤ Y ^ 6 * (nL * (A * B)) := fun k hk => by
    have hk2 : k ≤ 2 := by have := Finset.mem_range.1 hk; omega
    refine (term_le hAb hk2 _ _ α β (hfB (n - k) (by omega))).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hf1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
    rw [abs_div, abs_pow, Nat.abs_cast]
    have hku : |YMFlow.Lib.Misc.kU p q| ^ k ≤ (Y ^ 3) ^ 2 := by
      have h0 : |YMFlow.Lib.Misc.kU p q| ≤ Y ^ 3 := by linarith [abs_nonneg (YMFlow.Lib.Misc.kU p q)]
      have h1 : 1 ≤ Y ^ 3 := one_le_pow₀ hY1
      calc |YMFlow.Lib.Misc.kU p q| ^ k ≤ (Y ^ 3) ^ k := pow_le_pow_left₀ (abs_nonneg _) h0 k
        _ ≤ (Y ^ 3) ^ 2 := pow_le_pow_right₀ h1 hk2
    calc |YMFlow.Lib.Misc.kU p q| ^ k / (k.factorial : ℝ) ≤ |YMFlow.Lib.Misc.kU p q| ^ k :=
          div_le_self (by positivity) hf1
      _ ≤ (Y ^ 3) ^ 2 := hku
      _ = Y ^ 6 := by ring
  refine (mat_sum_entry_le _ _ α β).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn1 : ((n : ℕ) + 1 : ℕ) ≤ (3 : ℝ) := by exact_mod_cast (show (n : ℕ) + 1 ≤ 3 by omega)
  have hRC : R ^ k₁ * R ^ C' = R ^ (k₁ + C') := (Real.rpow_add hR0 _ _).symm
  calc (((n : ℕ) + 1 : ℕ) : ℝ) * (Y ^ 6 * (nL * (A * B))) ≤ 3 * (Y ^ 6 * (nL * (A * B))) :=
        mul_le_mul_of_nonneg_right hn1 (by positivity)
    _ = 3 * (nL * (A * (|C| * C₁))) * (R ^ k₁ * R ^ C') * (Y ^ 6 * Y ^ ⌈C'⌉₊) := by ring
    _ = _ := by rw [hRC, ← pow_add]

end YMFlow.M3.Proofs.Compare
