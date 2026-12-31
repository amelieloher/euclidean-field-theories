module

public import SigmaModel.Statements.Step.FormalBoundsAssembly
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Weighted coefficient estimates for `FormalBoundsParts` (L1943, L1962, L2050–L2056)

The norm of a product is bounded by the product of the norms, and coefficientwise
sums are bounded by summable majorants.
-/

public section

namespace SigmaModel.FormalBoundsEstimates

variable {X X' : Type}

abbrev Monomial (X X' : Type) := Sym2 (Leg X X') →₀ ℕ

/-- Multiplicative weight assigned to a monomial. -/
@[expose] noncomputable def monomialWeight (ω : Leg X X' → ℝ) (m : Monomial X X') : ℝ :=
  m.prod fun s k => letterWeight ω s ^ k

theorem monomialWeight_add (ω : Leg X X' → ℝ) (m m' : Monomial X X') :
    monomialWeight ω (m + m') = monomialWeight ω m * monomialWeight ω m' := by
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem monomialWeight_one_le {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a)
    (m : Monomial X X') : 1 ≤ monomialWeight ω m := by
  unfold monomialWeight Finsupp.prod
  apply Finset.one_le_prod₀
  intro s _
  apply one_le_pow₀
  induction s using Sym2.inductionOn with
  | _ a b =>
    change 1 ≤ ω a * ω b
    exact one_le_mul_of_one_le_of_one_le (hω a) (hω b)

private theorem monomialWeight_nonneg {ω : Leg X X' → ℝ} (hω : ∀ a, 0 ≤ ω a)
    (m : Monomial X X') : 0 ≤ monomialWeight ω m := by
  unfold monomialWeight Finsupp.prod
  apply Finset.prod_nonneg
  intro s _
  apply pow_nonneg
  induction s using Sym2.inductionOn with
  | _ a b =>
    change 0 ≤ ω a * ω b
    exact mul_nonneg (hω a) (hω b)

/-- Nonnegative norm bounds may be enlarged. -/
theorem normLe_mono {ω : Leg X X' → ℝ} {F : Gram X X'} {N M : ℝ}
    (h : F.NormLe ω N) (hNM : N ≤ M) : F.NormLe ω M :=
  ⟨h.1, fun S => (h.2 S).trans hNM⟩

theorem normLe_nonneg {ω : Leg X X' → ℝ} {F : Gram X X'} {N : ℝ}
    (h : F.NormLe ω N) : 0 ≤ N := by simpa using h.2 ∅

theorem normLe_zero {ω : Leg X X' → ℝ} (hω : ∀ a, 0 ≤ ω a) :
    (0 : Gram X X').NormLe ω 0 := by
  refine ⟨hω, fun S => ?_⟩
  simp

theorem normLe_add {ω : Leg X X' → ℝ} {F H : Gram X X'} {N M : ℝ}
    (hF : F.NormLe ω N) (hH : H.NormLe ω M) : (F + H).NormLe ω (N + M) := by
  refine ⟨hF.1, fun S => ?_⟩
  calc
    _ ≤ ∑ m ∈ S, (|MvPowerSeries.coeff m F| + |MvPowerSeries.coeff m H|) *
        monomialWeight ω m := by
      apply Finset.sum_le_sum
      intro m _
      rw [map_add]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (monomialWeight_nonneg hF.1 m)
    _ ≤ _ := by
      simp only [add_mul, Finset.sum_add_distrib]
      exact add_le_add (hF.2 S) (hH.2 S)

theorem normLe_smul {ω : Leg X X' → ℝ} {F : Gram X X'} {N : ℝ}
    (hF : F.NormLe ω N) (a : ℝ) : (a • F).NormLe ω (|a| * N) := by
  refine ⟨hF.1, fun S => ?_⟩
  simp only [MvPowerSeries.coeff_smul, abs_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hF.2 S) (abs_nonneg a)

/-- A product is controlled by the convolution of the absolute coefficients. -/
theorem normLe_mul {ω : Leg X X' → ℝ} {F H : Gram X X'} {N M : ℝ}
    (hF : F.NormLe ω N) (hH : H.NormLe ω M) : (F * H).NormLe ω (N * M) := by
  classical
  refine ⟨hF.1, fun S => ?_⟩
  let f := fun m : Monomial X X' => |MvPowerSeries.coeff m F| * monomialWeight ω m
  let h := fun m : Monomial X X' => |MvPowerSeries.coeff m H| * monomialWeight ω m
  let A := fun m : Monomial X X' => Finset.antidiagonal m
  let U := S.biUnion A
  have hn (m : Monomial X X') : 0 ≤ f m :=
    mul_nonneg (abs_nonneg _) (monomialWeight_nonneg hF.1 m)
  have hh (m : Monomial X X') : 0 ≤ h m :=
    mul_nonneg (abs_nonneg _) (monomialWeight_nonneg hF.1 m)
  have hd : (↑S : Set (Monomial X X')).PairwiseDisjoint A := by
    intro m _ k _ hmk
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hmk ((Finset.mem_antidiagonal.mp hp).symm.trans (Finset.mem_antidiagonal.mp hq))
  calc
    _ ≤ ∑ m ∈ S, ∑ p ∈ A m, f p.1 * h p.2 := by
      apply Finset.sum_le_sum
      intro m _
      rw [MvPowerSeries.coeff_mul]
      change |∑ p ∈ A m, MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 H| *
        monomialWeight ω m ≤ _
      calc
        _ ≤ (∑ p ∈ A m, |MvPowerSeries.coeff p.1 F * MvPowerSeries.coeff p.2 H|) *
            monomialWeight ω m :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
            (monomialWeight_nonneg hF.1 m)
        _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro p hp
          have he : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
          rw [← he, monomialWeight_add, abs_mul]
          dsimp [f, h]
          ring
    _ = ∑ p ∈ U, f p.1 * h p.2 := (Finset.sum_biUnion hd).symm
    _ ≤ ∑ p ∈ U.image Prod.fst ×ˢ U.image Prod.snd, f p.1 * h p.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
          Finset.mem_image_of_mem _ hp⟩
      · exact fun p _ _ => mul_nonneg (hn p.1) (hh p.2)
    _ = (∑ m ∈ U.image Prod.fst, f m) * (∑ m ∈ U.image Prod.snd, h m) := by
      rw [Finset.sum_product, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ N * M := mul_le_mul (hF.2 _) (hH.2 _) (Finset.sum_nonneg fun m _ => hh m)
      (normLe_nonneg hF)

/-- A single weighted coefficient is at most the norm bound. -/
theorem normLe_coefficient {ω : Leg X X' → ℝ} {F : Gram X X'} {N : ℝ}
    (hF : F.NormLe ω N) (m : Monomial X X') :
    |MvPowerSeries.coeff m F| * monomialWeight ω m ≤ N := by
  simpa [monomialWeight] using hF.2 {m}

/-- A summable family of norm bounds gives coefficientwise absolute summability. -/
theorem summable_family {ι : Type*} {ω : Leg X X' → ℝ} {F : ι → Gram X X'}
    {b : ι → ℝ} (hω : ∀ a, 1 ≤ ω a)
    (hF : ∀ i, (F i).NormLe ω (b i)) (hb : Summable b) :
    Gram.SummableFamily F := by
  intro m
  apply hb.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro i
  exact (le_mul_of_one_le_right (abs_nonneg _) (monomialWeight_one_le hω m)).trans
    (normLe_coefficient (hF i) m)

/-- Coefficientwise sums inherit the sum of their norm bounds. -/
theorem normLe_gramSum {ι : Type*} {ω : Leg X X' → ℝ} {F : ι → Gram X X'}
    {b : ι → ℝ} (hω : ∀ a, 1 ≤ ω a)
    (hF : ∀ i, (F i).NormLe ω (b i)) (hb : Summable b) :
    (gramSum F).NormLe ω (∑' i, b i) := by
  refine ⟨fun a => zero_le_one.trans (hω a), fun S => ?_⟩
  have hs := summable_family hω hF hb
  let f := fun i (m : Monomial X X') => |MvPowerSeries.coeff m (F i)| * monomialWeight ω m
  have hf (m : Monomial X X') : Summable (fun i => f i m) := (hs m).mul_right _
  calc
    _ ≤ ∑ m ∈ S, ∑' i, f i m := by
      apply Finset.sum_le_sum
      intro m _
      change |∑' i, MvPowerSeries.coeff m (F i)| * monomialWeight ω m ≤ _
      rw [tsum_mul_right]
      apply mul_le_mul_of_nonneg_right _ (monomialWeight_nonneg
        (fun a => zero_le_one.trans (hω a)) m)
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := fun i => MvPowerSeries.coeff m (F i))
          (by simpa only [Real.norm_eq_abs] using hs m)
    _ = ∑' i, ∑ m ∈ S, f i m := by
      rw [Summable.tsum_finsetSum]
      exact fun m _ => hf m
    _ ≤ _ := by
      exact (summable_sum (s := S) (fun m _ => hf m)).tsum_le_tsum
        (fun i => (hF i).2 S) hb

theorem normLe_sum {ι : Type*} {ω : Leg X X' → ℝ} {F : ι → Gram X X'}
    {b : ι → ℝ} (hω : ∀ a, 0 ≤ ω a) (S : Finset ι)
    (hF : ∀ i ∈ S, (F i).NormLe ω (b i)) :
    (∑ i ∈ S, F i).NormLe ω (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using normLe_zero hω
  | insert x S hx ih =>
    simp only [Finset.sum_insert hx]
    exact normLe_add (hF x (Finset.mem_insert_self _ _))
      (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))

theorem normLe_neg {ω : Leg X X' → ℝ} {F : Gram X X'} {N : ℝ}
    (hF : F.NormLe ω N) : (-F).NormLe ω N := by
  refine ⟨hF.1, fun S => ?_⟩
  simpa only [map_neg, abs_neg] using hF.2 S

theorem normLe_sub {ω : Leg X X' → ℝ} {F H : Gram X X'} {N M : ℝ}
    (hF : F.NormLe ω N) (hH : H.NormLe ω M) : (F - H).NormLe ω (N + M) := by
  rw [sub_eq_add_neg]
  exact normLe_add hF (normLe_neg hH)

theorem normLe_monomial {ω : Leg X X' → ℝ} (hω : ∀ a, 0 ≤ ω a)
    (m : Monomial X X') (r : ℝ) :
    Gram.NormLe (MvPowerSeries.monomial m r) ω (|r| * monomialWeight ω m) := by
  classical
  refine ⟨hω, fun S => ?_⟩
  change (∑ k ∈ S, |MvPowerSeries.coeff k (MvPowerSeries.monomial m r)| *
    monomialWeight ω k) ≤ _
  simp only [MvPowerSeries.coeff_monomial]
  by_cases hm : m ∈ S
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hk
      simp [hk]
    · exact fun h => (h hm).elim
  · rw [Finset.sum_eq_zero fun k hk => by
      have hkm : k ≠ m := fun he => hm (he ▸ hk)
      simp [hkm]]
    exact mul_nonneg (abs_nonneg _) (monomialWeight_nonneg hω m)

theorem normLe_one {ω : Leg X X' → ℝ} (hω : ∀ a, 0 ≤ ω a) :
    (1 : Gram X X').NormLe ω 1 := by
  have h := normLe_monomial hω 0 1
  simpa [monomialWeight, MvPowerSeries.monomial_zero_eq_C_apply] using h

theorem normLe_variable {ω : Leg X X' → ℝ} (hω : ∀ a, 0 ≤ ω a) (a b : Leg X X') :
    Gram.NormLe (MvPowerSeries.X s(a, b) : Gram X X') ω (ω a * ω b) := by
  classical
  have h := normLe_monomial hω (Finsupp.single s(a, b) 1) 1
  simpa [MvPowerSeries.X, monomialWeight, Finsupp.prod_single_index, letterWeight] using h

theorem normLe_letter {ω : Leg X X' → ℝ} (hω : ∀ a, 1 ≤ ω a) (a b : Leg X X') :
    (letter a b).NormLe ω (ω a * ω b) := by
  have hnon : ∀ a, 0 ≤ ω a := fun a => zero_le_one.trans (hω a)
  have hbound : 1 ≤ ω a * ω b := one_le_mul_of_one_le_of_one_le (hω a) (hω b)
  cases a <;> cases b <;> simp only [letter, letterPoly, MvPolynomial.coe_X, MvPolynomial.coe_one]
  · exact normLe_mono (normLe_one hnon) hbound
  · exact normLe_mono (normLe_zero hnon) (zero_le_one.trans hbound)
  · exact normLe_variable hnon _ _
  · exact normLe_mono (normLe_zero hnon) (zero_le_one.trans hbound)
  · exact normLe_variable hnon _ _
  · exact normLe_variable hnon _ _
  · exact normLe_variable hnon _ _
  · exact normLe_variable hnon _ _
  · exact normLe_variable hnon _ _

/-- Uniform bound on each of the eight retained powers of the expansion parameter. -/
@[expose] def TruncatedNormLe (F : Formal X X') (ω : Leg X X' → ℝ) (N : ℝ) : Prop :=
  ∀ j ≤ 7, (PowerSeries.coeff j F).NormLe ω N

theorem trunc_mono {F : Formal X X'} {ω : Leg X X' → ℝ} {N M : ℝ}
    (h : TruncatedNormLe F ω N) (hNM : N ≤ M) : TruncatedNormLe F ω M :=
  fun j hj => normLe_mono (h j hj) hNM

theorem trunc_nonneg {F : Formal X X'} {ω : Leg X X' → ℝ} {N : ℝ}
    (h : TruncatedNormLe F ω N) : 0 ≤ N :=
  normLe_nonneg (h 0 (by decide))

theorem trunc_zero {ω : Leg X X' → ℝ} (hω : ∀ a, 0 ≤ ω a) :
    TruncatedNormLe (0 : Formal X X') ω 0 := by
  intro j _
  simpa only [map_zero] using normLe_zero hω

theorem trunc_C {ω : Leg X X' → ℝ} {F : Gram X X'} {N : ℝ}
    (h : F.NormLe ω N) : TruncatedNormLe (PowerSeries.C F) ω N := by
  intro j _
  rw [PowerSeries.coeff_C]
  split
  · exact h
  · exact normLe_mono (normLe_zero h.1) (normLe_nonneg h)

theorem trunc_one {ω : Leg X X' → ℝ} (hω : ∀ a, 0 ≤ ω a) :
    TruncatedNormLe (1 : Formal X X') ω 1 := by
  simpa using trunc_C (normLe_one hω)

theorem trunc_g {ω : Leg X X' → ℝ} (hω : ∀ a, 0 ≤ ω a) :
    TruncatedNormLe (formalG : Formal X X') ω 1 := by
  intro j _
  rw [formalG, PowerSeries.coeff_X]
  split
  · exact normLe_one hω
  · exact normLe_mono (normLe_zero hω) zero_le_one

theorem trunc_add {F H : Formal X X'} {ω : Leg X X' → ℝ} {N M : ℝ}
    (hF : TruncatedNormLe F ω N) (hH : TruncatedNormLe H ω M) :
    TruncatedNormLe (F + H) ω (N + M) := by
  intro j hj
  rw [map_add]
  exact normLe_add (hF j hj) (hH j hj)

theorem trunc_sub {F H : Formal X X'} {ω : Leg X X' → ℝ} {N M : ℝ}
    (hF : TruncatedNormLe F ω N) (hH : TruncatedNormLe H ω M) :
    TruncatedNormLe (F - H) ω (N + M) := by
  intro j hj
  rw [map_sub]
  exact normLe_sub (hF j hj) (hH j hj)

theorem trunc_neg {F : Formal X X'} {ω : Leg X X' → ℝ} {N : ℝ}
    (hF : TruncatedNormLe F ω N) : TruncatedNormLe (-F) ω N := by
  intro j hj
  rw [map_neg]
  exact normLe_neg (hF j hj)

theorem trunc_smul {F : Formal X X'} {ω : Leg X X' → ℝ} {N : ℝ}
    (hF : TruncatedNormLe F ω N) (a : ℝ) :
    TruncatedNormLe (a • F) ω (|a| * N) := by
  intro j hj
  rw [PowerSeries.coeff_smul]
  exact normLe_smul (hF j hj) a

theorem trunc_mul {F H : Formal X X'} {ω : Leg X X' → ℝ} {N M : ℝ}
    (hF : TruncatedNormLe F ω N) (hH : TruncatedNormLe H ω M) :
    TruncatedNormLe (F * H) ω (8 * (N * M)) := by
  intro j hj
  rw [PowerSeries.coeff_mul]
  apply normLe_mono (normLe_sum (b := fun _ => N * M) (hF 0 (by decide)).1 _
    (fun p hp => ?_))
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.Nat.card_antidiagonal]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (trunc_nonneg hF) (trunc_nonneg hH))
    exact_mod_cast Nat.succ_le_succ hj
  · have he := Finset.mem_antidiagonal.mp hp
    exact normLe_mul (hF p.1 (by omega)) (hH p.2 (by omega))

theorem trunc_sum {ι : Type*} {F : ι → Formal X X'} {ω : Leg X X' → ℝ} {b : ι → ℝ}
    (hω : ∀ a, 0 ≤ ω a) (S : Finset ι)
    (hF : ∀ i ∈ S, TruncatedNormLe (F i) ω (b i)) :
    TruncatedNormLe (∑ i ∈ S, F i) ω (∑ i ∈ S, b i) := by
  intro j hj
  rw [map_sum]
  exact normLe_sum hω S (fun i hi => hF i hi j hj)

theorem trunc_formalSum {ι : Type*} {F : ι → Formal X X'} {ω : Leg X X' → ℝ} {b : ι → ℝ}
    (hω : ∀ a, 1 ≤ ω a) (hF : ∀ i, TruncatedNormLe (F i) ω (b i)) (hb : Summable b) :
    TruncatedNormLe (formalSum F) ω (∑' i, b i) := by
  intro j hj
  rw [formalSum, PowerSeries.coeff_mk]
  exact normLe_gramSum hω (fun i => hF i j hj) hb

end SigmaModel.FormalBoundsEstimates
