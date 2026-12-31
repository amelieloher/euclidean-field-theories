module

public import YMFlow.M2.Proofs.PertConv.Facts
import YMFlow.Lib.OneStep.OneStep01
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Taylor.Taylor05

/-!
# x.pertconv, helper: common constants and the pair `(0,2)`

Finitely many convergent sequences converge with common constants. `G_{m+1,0,2} = K_{m+1} ⊗ ⟨,⟩` by
(e.change) at `(0,2)` (`G'_{0,2} = K'`), so it converges by l.km (ii)-(iii).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-! ## Common constants -/

theorem common_rate {ι : Type} [DecidableEq ι] (s : Finset ι) {d : ι → ℕ} (X : (i : ι) → ℕ → Form N (d i))
    (h : ∀ i ∈ s, ∃ ν, 0 < ν ∧ ConvF ν (X i)) : ∃ ν, 0 < ν ∧ ∀ i ∈ s, ConvF ν (X i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s hj ih =>
    obtain ⟨ν, hν, hs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨ν', hν', hj'⟩ := h j (Finset.mem_insert_self j s)
    refine ⟨min ν ν', lt_min hν hν', fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hj'.mono (min_le_right _ _)
    · exact (hs i hi).mono (min_le_left _ _)

theorem common_goodF {ι : Type} [DecidableEq ι] (s : Finset ι) {d : ι → ℕ} {ν : ℝ}
    (X : (i : ι) → ℕ → Form N (d i)) (h : ∀ i ∈ s, ConvF ν (X i)) :
    ∃ C c, 0 ≤ C ∧ 0 < c ∧ ∀ i ∈ s, GoodF ν C c (X i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, le_rfl, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s hj ih =>
    obtain ⟨C, c, hC, hc, hs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨C', c', hc', hj'⟩ := h j (Finset.mem_insert_self j s)
    refine ⟨max C C', min c c', le_max_of_le_left hC, lt_min hc hc', fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hj'.mono le_rfl (le_max_right _ _) (min_le_right _ _)
    · exact (hs i hi).mono le_rfl (le_max_left _ _) (min_le_left _ _)

theorem common_goodR {ι : Type} [DecidableEq ι] (s : Finset ι) (x : ι → ℕ → ℝ)
    (h : ∀ i ∈ s, ConvR (x i)) : ∃ C c, 0 ≤ C ∧ 0 < c ∧ ∀ i ∈ s, GoodR C c (x i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, le_rfl, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s hj ih =>
    obtain ⟨C, c, hC, hc, hs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨C', c', hc', hj'⟩ := h j (Finset.mem_insert_self j s)
    refine ⟨max C C', min c c', le_max_of_le_left hC, lt_min hc hc', fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hj'.mono (le_max_right _ _) (min_le_right _ _)
    · exact (hs i hi).mono (le_max_left _ _) (min_le_left _ _)

/-! ## The pair `(0,2)` -/

theorem toForm_prime_sub (A B : Kern) :
    CKern.toForm (primeCoord (N := N) A 2) - CKern.toForm (primeCoord (N := N) B 2) =
      CKern.toForm (primeCoord (N := N) (A - B) 2) := by
  funext es
  ext Xs
  show CKern.toForm (primeCoord (N := N) A 2) es Xs - CKern.toForm (primeCoord (N := N) B 2) es Xs = _
  rw [Lib.OneStep.toForm_prime_apply, Lib.OneStep.toForm_prime_apply, Lib.OneStep.toForm_prime_apply]
  show _ = (A (es 0) (es 1) - B (es 0) (es 1)) * _
  ring

namespace Setup

variable {K : Construction N ε} (S : Setup N ε K)

theorem G_succ_02 (m : ℕ) : S.G (m + 1) 0 2 = CKern.toForm (primeCoord (N := N) (Kseq K.params (m + 1)) 2) := by
  have h := S.jet m 0 2 le_rfl (by omega)
  rw [Finset.sum_range_one, Nat.zero_sub, Lib.Taylor.coupCoeff_zero, one_smul] at h
  rw [G, ← h]
  unfold GprimeZ
  rw [if_neg (by omega), if_pos ⟨rfl, le_rfl⟩]
  rfl

theorem conv_02 : ∃ ν, 0 < ν ∧ ConvF ν fun m => S.G m 0 2 := by
  obtain ⟨-, -, cK, νK, CK, hcK, -, hνK, hCK, hm, -⟩ := S.hKm
  set ν := min (S.c 0 / 2) νK
  have hν : 0 < ν := lt_min (by linarith [S.c_pos 0]) hνK
  set B0 := ((S.G 0 0 2).wnorm (S.c 0 / 2)).toReal
  set M := B0 + cK⁻¹
  have hM0 : 0 ≤ M := add_nonneg ENNReal.toReal_nonneg (inv_nonneg.2 hcK.le)
  have hK : ∀ m, (Kseq K.params m).wnorm ν ≤ ENNReal.ofReal cK⁻¹ := fun m =>
    ((@Lib.OneStep.wnorm_mono _ _ _ (min_le_right _ _))).trans ((hm m 0).1.2.1.2.2.1)
  have hb : ∀ m, (S.G m 0 2).wnorm ν ≤ ENNReal.ofReal M := fun m => by
    cases m with
    | zero =>
      refine (Lib.OneStep.wnorm_mono_Actions _ (min_le_left _ _)).trans ?_
      rw [← ENNReal.ofReal_toReal (S.G_fin 0 0 2)]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (inv_nonneg.2 hcK.le))
    | succ m =>
      rw [S.G_succ_02 m]
      refine (Lib.OneStep.wnorm_toForm_prime_le _ hν.le).trans ((hK _).trans (ENNReal.ofReal_le_ofReal ?_))
      exact le_add_of_nonneg_left ENNReal.toReal_nonneg
  refine ⟨ν, hν, max (2 * M) CK, Real.log K.params.b, log_b_pos K,
    le_max_of_le_left (by linarith), fun m => (hb m).trans
      (ENNReal.ofReal_le_ofReal (by
        have := le_max_left (2 * M) CK; linarith)), fun m n hmn => ?_⟩
  cases m with
  | zero =>
    refine (Lib.OneStep.wnorm_sub_le _ _ _).trans ((add_le_add (hb n) (hb 0)).trans ?_)
    rw [← ENNReal.ofReal_add hM0 hM0]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    linarith [le_max_left (2 * M) CK]
  | succ m =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    show (S.G (m + 1 + d) 0 2 - S.G (m + 1) 0 2).wnorm ν ≤ _
    rw [show m + 1 + d = (m + 1 + d - 1) + 1 by omega, S.G_succ_02, S.G_succ_02, toForm_prime_sub,
      show m + 1 + d - 1 + 1 = (m + 1) + d by omega]
    refine (Lib.OneStep.wnorm_toForm_prime_le _ hν.le).trans ((((@Lib.OneStep.wnorm_mono _ _ _ (min_le_right _ _))).trans
      (hm (m + 1) d).2.2).trans (ENNReal.ofReal_le_ofReal ?_))
    have hb1 : (0 : ℝ) < K.params.b := by linarith [one_lt_b K]
    show CK * ((K.params.b : ℝ))⁻¹ ^ (m + 1) ≤ _
    rw [inv_pow_eq_exp hb1]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

theorem conv_l1 (h : ℕ) : ∃ ν, 0 < ν ∧ ConvF ν fun m => S.G m h 1 := by
  refine ⟨1, one_pos, ?_⟩
  simp_rw [S.G_one]
  exact ConvF.zero 1

end Setup

end YMFlow.M2.Proofs.PertConv
