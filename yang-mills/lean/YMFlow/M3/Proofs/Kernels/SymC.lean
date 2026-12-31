module

public import YMFlow.M3.Proofs.Kernels.ExtA
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# l.kernels, helper: the symbol classes near `0`

`IsSy a f`: `f` smooth on `Om = {0 < ‖k‖ < 4}` with `‖D^q f(k)‖ ≤ C_q‖k‖^{a-q}` for `0 < ‖k‖ ≤ 1` (derivatives within
`Om`, which is open). Closed under sums, products (Leibniz), inverses (induction on `q` with
`D(f⁻¹) = -f⁻¹(Df)f⁻¹`), partial derivatives (`a ↦ a - 1`) and weakening `a ↦ a' ≤ a`.
-/

@[expose] public section

noncomputable section

open Set

open scoped ContDiff

namespace YMFlow.M3.Proofs.Kernels

section Space

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The symbol class `S^a` near `0`. -/
def IsSy (a : ℝ) (f : (Dir → ℝ) → F) : Prop :=
  ContDiffOn ℝ ∞ f Om ∧ ∀ q : ℕ, ∃ C : ℝ, ∀ k ∈ Om, ‖k‖ ≤ 1 →
    ‖iteratedFDerivWithin ℝ q f Om k‖ ≤ C * ‖k‖ ^ (a - q)

lemma uniqueDiffOn_Om : UniqueDiffOn ℝ Om := isOpen_Om.uniqueDiffOn

lemma norm_pos_of_Om {k : Dir → ℝ} (hk : k ∈ Om) : 0 < ‖k‖ := norm_pos_iff.2 hk.1

lemma le_infty (q : ℕ) : ((q : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

/-- Bounds with nonnegative constants. -/
lemma IsSy.bound {a : ℝ} {f : (Dir → ℝ) → F} (h : IsSy a f) :
    ∃ C : ℕ → ℝ, (∀ q, 0 ≤ C q) ∧ ∀ q, ∀ k ∈ Om, ‖k‖ ≤ 1 →
      ‖iteratedFDerivWithin ℝ q f Om k‖ ≤ C q * ‖k‖ ^ (a - q) := by
  choose C hC using h.2
  refine ⟨fun q => max (C q) 0, fun q => le_max_right _ _, fun q k hk hk1 => ?_⟩
  refine (hC q k hk hk1).trans ?_
  have := Real.rpow_nonneg (norm_nonneg k) (a - q)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) this

lemma rpow_anti {k : Dir → ℝ} (hk : k ∈ Om) (hk1 : ‖k‖ ≤ 1) {x y : ℝ} (h : x ≤ y) :
    ‖k‖ ^ y ≤ ‖k‖ ^ x :=
  Real.rpow_le_rpow_of_exponent_ge (norm_pos_of_Om hk) hk1 h

lemma IsSy.mono {a a' : ℝ} {f : (Dir → ℝ) → F} (h : IsSy a f) (ha : a' ≤ a) : IsSy a' f := by
  obtain ⟨C, hC0, hC⟩ := h.bound
  refine ⟨h.1, fun q => ⟨C q, fun k hk hk1 => (hC q k hk hk1).trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (rpow_anti hk hk1 (by linarith)) (hC0 q)

lemma isSy_const (c : F) : IsSy 0 fun _ => c := by
  refine ⟨contDiffOn_const, fun q => ⟨‖c‖, fun k hk hk1 => ?_⟩⟩
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h
    simp
  · rw [iteratedFDerivWithin_const_of_ne h.ne' c Om, Pi.zero_apply, norm_zero]
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

lemma IsSy.add {a : ℝ} {f g : (Dir → ℝ) → F} (hf : IsSy a f) (hg : IsSy a g) : IsSy a fun k => f k + g k := by
  obtain ⟨C, hC0, hC⟩ := hf.bound
  obtain ⟨D, hD0, hD⟩ := hg.bound
  refine ⟨hf.1.add hg.1, fun q => ⟨C q + D q, fun k hk hk1 => ?_⟩⟩
  have e := iteratedFDerivWithin_add_apply (hf.1.contDiffWithinAt hk |>.of_le (le_infty q))
    (hg.1.contDiffWithinAt hk |>.of_le (le_infty q)) uniqueDiffOn_Om hk (i := q)
  rw [show (fun k => f k + g k) = f + g from rfl, e]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add (hC q k hk hk1) (hD q k hk hk1)

lemma IsSy.const_smul {a : ℝ} {f : (Dir → ℝ) → F} (hf : IsSy a f) (c : ℝ) : IsSy a fun k => c • f k := by
  obtain ⟨C, hC0, hC⟩ := hf.bound
  refine ⟨hf.1.const_smul c, fun q => ⟨‖c‖ * C q, fun k hk hk1 => ?_⟩⟩
  have e := iteratedFDerivWithin_const_smul_apply (a := c)
    (hf.1.contDiffWithinAt hk |>.of_le (le_infty q)) uniqueDiffOn_Om hk (i := q)
  rw [show (fun k => c • f k) = c • f from rfl, e, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC q k hk hk1) (norm_nonneg _)

lemma IsSy.neg {a : ℝ} {f : (Dir → ℝ) → F} (hf : IsSy a f) : IsSy a fun k => -f k := by
  have := hf.const_smul (-1)
  simpa using this

lemma IsSy.sub {a : ℝ} {f g : (Dir → ℝ) → F} (hf : IsSy a f) (hg : IsSy a g) : IsSy a fun k => f k - g k := by
  have := hf.add hg.neg
  simpa [sub_eq_add_neg] using this

lemma isSy_zero (a : ℝ) : IsSy a fun _ : Dir → ℝ => (0 : F) := by
  refine ⟨contDiffOn_const, fun q => ⟨0, fun k hk _ => ?_⟩⟩
  rw [zero_mul]
  rcases Nat.eq_zero_or_pos q with h | h
  · subst h; simp
  · rw [iteratedFDerivWithin_const_of_ne h.ne' _ Om, Pi.zero_apply, norm_zero]

/-- Congruence on `Om`. -/
lemma IsSy.congr {a : ℝ} {f g : (Dir → ℝ) → F} (hf : IsSy a f) (h : EqOn f g Om) : IsSy a g := by
  refine ⟨hf.1.congr fun k hk => (h hk).symm, fun q => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 q
  refine ⟨C, fun k hk hk1 => ?_⟩
  rw [← iteratedFDerivWithin_congr h hk q]
  exact hC k hk hk1

/-- Composition with a continuous linear map. -/
lemma IsSy.clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {a : ℝ} {f : (Dir → ℝ) → F}
    (hf : IsSy a f) (L : F →L[ℝ] G) : IsSy a fun k => L (f k) := by
  obtain ⟨C, hC0, hC⟩ := hf.bound
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun q => ⟨‖L‖ * C q, fun k hk hk1 => ?_⟩⟩
  rw [show (fun k => L (f k)) = L ∘ f from rfl,
    L.iteratedFDerivWithin_comp_left (hf.1.contDiffWithinAt hk) uniqueDiffOn_Om hk (le_infty q)]
  refine (L.norm_compContinuousMultilinearMap_le _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC q k hk hk1) (norm_nonneg _)

/-- **Partial derivatives** lower the order by one. -/
lemma IsSy.fderiv {a : ℝ} {f : (Dir → ℝ) → F} (hf : IsSy a f) :
    IsSy (a - 1) fun k => fderivWithin ℝ f Om k := by
  obtain ⟨C, hC0, hC⟩ := hf.bound
  refine ⟨hf.1.fderivWithin uniqueDiffOn_Om (by simp), fun q => ⟨C (q + 1), fun k hk hk1 => ?_⟩⟩
  rw [norm_iteratedFDerivWithin_fderivWithin uniqueDiffOn_Om hk]
  refine (hC (q + 1) k hk hk1).trans (le_of_eq ?_)
  congr 2; push_cast; ring

lemma IsSy.pdir {a : ℝ} {f : (Dir → ℝ) → F} (hf : IsSy a f) (v : Dir → ℝ) :
    IsSy (a - 1) fun k => fderivWithin ℝ f Om k v :=
  hf.fderiv.clm (ContinuousLinearMap.apply ℝ F v)

/-- `‖k‖^{a-i}‖k‖^{b-(q-i)} = ‖k‖^{a+b-q}`. -/
lemma rpow_split {k : Dir → ℝ} (hk : k ∈ Om) (a b : ℝ) {q i : ℕ} (hi : i ≤ q) :
    ‖k‖ ^ (a - i) * ‖k‖ ^ (b - ((q - i : ℕ) : ℝ)) = ‖k‖ ^ (a + b - q) := by
  rw [← Real.rpow_add (norm_pos_of_Om hk), Nat.cast_sub hi]
  congr 1; ring

/-- **Bilinear maps** of symbols. -/
lemma IsSy.bilin {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {a b : ℝ} {f : (Dir → ℝ) → E} {g : (Dir → ℝ) → F} (hf : IsSy a f) (hg : IsSy b g)
    (B : E →L[ℝ] F →L[ℝ] G) : IsSy (a + b) fun k => B (f k) (g k) := by
  obtain ⟨C, hC0, hC⟩ := hf.bound
  obtain ⟨D, hD0, hD⟩ := hg.bound
  refine ⟨(B.contDiff.comp_contDiffOn hf.1).clm_apply hg.1, fun q => ⟨‖B‖ *
    ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * C i * D (q - i), fun k hk hk1 => ?_⟩⟩
  refine (B.norm_iteratedFDerivWithin_le_of_bilinear hf.1 hg.1 uniqueDiffOn_Om hk (le_infty q)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg B)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 := hC i k hk hk1
  have h2 := hD (q - i) k hk hk1
  calc (q.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f Om k‖ * ‖iteratedFDerivWithin ℝ (q - i) g Om k‖
      ≤ (q.choose i : ℝ) * (C i * ‖k‖ ^ (a - i)) * (D (q - i) * ‖k‖ ^ (b - ((q - i : ℕ) : ℝ))) := by
        have := mul_nonneg (hC0 i) (Real.rpow_nonneg (norm_nonneg k) (a - i))
        gcongr
    _ = (q.choose i : ℝ) * C i * D (q - i) * (‖k‖ ^ (a - i) * ‖k‖ ^ (b - ((q - i : ℕ) : ℝ))) := by ring
    _ = _ := by rw [rpow_split hk a b hi']

end Space

section Alg

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- **Products** of symbols. -/
lemma IsSy.mul {a b : ℝ} {f g : (Dir → ℝ) → A} (hf : IsSy a f) (hg : IsSy b g) :
    IsSy (a + b) fun k => f k * g k :=
  hf.bilin hg (ContinuousLinearMap.mul ℝ A)

/-- `B₁ x L = x·L`. -/
def bL (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] : A →L[ℝ] ((Dir → ℝ) →L[ℝ] A) →L[ℝ] ((Dir → ℝ) →L[ℝ] A) :=
  (ContinuousLinearMap.compL ℝ (Dir → ℝ) A A).comp (ContinuousLinearMap.mul ℝ A)

/-- `B₂ L x = L·x`. -/
def bR (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] : ((Dir → ℝ) →L[ℝ] A) →L[ℝ] A →L[ℝ] ((Dir → ℝ) →L[ℝ] A) :=
  ((ContinuousLinearMap.compL ℝ (Dir → ℝ) A A).comp (ContinuousLinearMap.mul ℝ A).flip).flip

lemma bL_bR_apply (x y : A) (L : (Dir → ℝ) →L[ℝ] A) :
    bL A x (bR A L y) = ContinuousLinearMap.mulLeftRight ℝ A x y ∘L L := by
  ext v
  simp [bL, bR, mul_assoc]

end Alg

end YMFlow.M3.Proofs.Kernels
