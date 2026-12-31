module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.Support

/-!
# l.annulus, helper: a calculus of derivative bounds (B:976-984)

`Bd O λ M f`: `f` is of class `C³` on the open set `O` and `‖Dᵠf‖ ≤ Mλᵠ` there for `q ≤ 3` (with `λ = R⁻¹` this is
the paper's "derivatives of order `q` bounded by `C_qR^{a-q}`", B:976). The class is closed under products (with the
factor `8 ≥ 2^q`, Leibniz), sums, constant multiples and linear changes of variables, and a function in the class whose
support lies in `O` is `C³` on the whole space with the same bounds (`Bd.global`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace YMFlow.M3.Proofs.Annulus

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- `f` is `C³` on the open set `O`, with `‖Dᵠf‖ ≤ Mλᵠ` on `O` for `q ≤ 3`. -/
def Bd (O : Set E) (lam M : ℝ) (f : E → ℝ) : Prop :=
  IsOpen O ∧ 0 ≤ M ∧ ContDiffOn ℝ 3 f O ∧ ∀ p ∈ O, ∀ q : ℕ, q ≤ 3 → ‖iteratedFDeriv ℝ q f p‖ ≤ M * lam ^ q

namespace Bd

variable {O : Set E} {lam M M' : ℝ} {f g : E → ℝ}

lemma cdAt (hf : Bd O lam M f) {p : E} (hp : p ∈ O) {q : ℕ} (hq : q ≤ 3) : ContDiffAt ℝ q f p :=
  (hf.2.2.1.contDiffAt (hf.1.mem_nhds hp)).of_le (by exact_mod_cast hq)

lemma mono (hf : Bd O lam M f) (hl : 0 ≤ lam) (hM : M ≤ M') : Bd O lam M' f :=
  ⟨hf.1, hf.2.1.trans hM, hf.2.2.1, fun p hp q hq =>
    (hf.2.2.2 p hp q hq).trans (mul_le_mul_of_nonneg_right hM (pow_nonneg hl q))⟩

lemma mono_set (hf : Bd O lam M f) {O' : Set E} (hO' : IsOpen O') (h : O' ⊆ O) : Bd O' lam M f :=
  ⟨hO', hf.2.1, hf.2.2.1.mono h, fun p hp q hq => hf.2.2.2 p (h hp) q hq⟩

lemma const (hO : IsOpen O) (hl : 0 ≤ lam) (c : ℝ) : Bd O lam |c| (fun _ => c) := by
  refine ⟨hO, abs_nonneg c, contDiffOn_const, fun p _ q _ => ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · rw [iteratedFDeriv_const_of_ne hq.ne' c, Pi.zero_apply, norm_zero]
    positivity

lemma add (hf : Bd O lam M f) (hg : Bd O lam M' g) : Bd O lam (M + M') (fun p => f p + g p) := by
  refine ⟨hf.1, add_nonneg hf.2.1 hg.2.1, hf.2.2.1.add hg.2.2.1, fun p hp q hq => ?_⟩
  show ‖iteratedFDeriv ℝ q (f + g) p‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.cdAt hp hq) (hg.cdAt hp hq), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2.2.2 p hp q hq) (hg.2.2.2 p hp q hq))

lemma const_mul (hf : Bd O lam M f) (c : ℝ) : Bd O lam (|c| * M) (fun p => c * f p) := by
  refine ⟨hf.1, mul_nonneg (abs_nonneg c) hf.2.1, contDiffOn_const.mul hf.2.2.1, fun p hp q hq => ?_⟩
  have e : (fun p => c * f p) = c • f := rfl
  rw [e, iteratedFDeriv_const_smul_apply (hf.cdAt hp hq), norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2.2.2 p hp q hq) (abs_nonneg c)

lemma mul (hl : 0 ≤ lam) (hf : Bd O lam M f) (hg : Bd O lam M' g) : Bd O lam (8 * M * M') (fun p => f p * g p) := by
  refine ⟨hf.1, by have := hf.2.1; have := hg.2.1; positivity, hf.2.2.1.mul hg.2.2.1, fun p hp q hq => ?_⟩
  have hO := hf.1
  have e : ∀ {h : E → ℝ} (n : ℕ), iteratedFDeriv ℝ n h p = iteratedFDerivWithin ℝ n h O p := fun n =>
    (iteratedFDerivWithin_of_isOpen n hO hp).symm
  rw [e]
  refine (norm_iteratedFDerivWithin_mul_le hf.2.2.1 hg.2.2.1 hO.uniqueDiffOn hp (n := q)
    (by exact_mod_cast hq)).trans ?_
  calc ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f O p‖ *
        ‖iteratedFDerivWithin ℝ (q - i) g O p‖
      ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * (M * lam ^ i) * (M' * lam ^ (q - i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [← e, ← e]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.2.2.2 p hp i (hi'.trans hq)) (by positivity))
          (hg.2.2.2 p hp (q - i) ((Nat.sub_le q i).trans hq)) (norm_nonneg _)
          (mul_nonneg (by positivity) (mul_nonneg hf.2.1 (pow_nonneg hl _)))
    _ = M * M' * lam ^ q * ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have : lam ^ q = lam ^ i * lam ^ (q - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
        rw [this]; ring
    _ = M * M' * lam ^ q * 2 ^ q := by
        rw [show (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ)) = ((∑ i ∈ Finset.range (q + 1), q.choose i : ℕ) : ℝ)
          by push_cast; rfl, Nat.sum_range_choose]
        push_cast; ring
    _ ≤ 8 * M * M' * lam ^ q := by
        have h2 : (2 : ℝ) ^ q ≤ 8 := by
          calc (2 : ℝ) ^ q ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hq
            _ = 8 := by norm_num
        have := hf.2.1; have := hg.2.1
        have h0 : 0 ≤ M * M' * lam ^ q := by positivity
        nlinarith

/-- A linear change of variables. -/
lemma comp (hf : Bd O lam M f) (A : E' →L[ℝ] E) : Bd (A ⁻¹' O) (lam * ‖A‖) M (f ∘ A) := by
  have hO' : IsOpen (A ⁻¹' O) := hf.1.preimage A.continuous
  refine ⟨hO', hf.2.1, hf.2.2.1.comp A.contDiff.contDiffOn (fun p hp => hp), fun p hp q hq => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen q hO' hp,
    ContinuousLinearMap.iteratedFDerivWithin_comp_right A hf.2.2.1 hf.1.uniqueDiffOn hO'.uniqueDiffOn hp
      (by exact_mod_cast hq), iteratedFDerivWithin_of_isOpen q hf.1 hp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf.2.2.2 _ hp q hq) (by positivity)

/-- **A function of the class with support in `O`** is `C³` with the same bounds everywhere. -/
lemma global (hf : Bd O lam M f) (hl : 0 ≤ lam) (hs : tsupport f ⊆ O) :
    ContDiff ℝ 3 f ∧ ∀ p (q : ℕ), q ≤ 3 → ‖iteratedFDeriv ℝ q f p‖ ≤ M * lam ^ q := by
  have hz : ∀ p, p ∉ O → f =ᶠ[𝓝 p] fun _ => 0 := fun p hp =>
    (notMem_tsupport_iff_eventuallyEq).1 fun h => hp (hs h)
  refine ⟨contDiff_iff_contDiffAt.2 fun p => ?_, fun p q hq => ?_⟩
  · by_cases hp : p ∈ O
    · exact hf.2.2.1.contDiffAt (hf.1.mem_nhds hp)
    · exact contDiffAt_const.congr_of_eventuallyEq (hz p hp)
  · by_cases hp : p ∈ O
    · exact hf.2.2.2 p hp q hq
    · rw [((hz p hp).iteratedFDeriv ℝ q).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg hf.2.1 (pow_nonneg hl q)

end Bd

end YMFlow.M3.Proofs.Annulus
