module

public import YMFlow.M456.Proofs.QuadApprox.Lift
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Misc.Misc02
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# l.quadapprox, helper: `𝒦` on sums of tensors `K^a g ⊗ K^b g`

With `T m = u (m 0) ⊗ u (m 1)` for a sequence of fields `u` with `u (a+1) = K u a`, the linear map
`Ev u D = Σ_m D_m T m` on polynomials `D` in two variables intertwines `𝒦` with multiplication by `X₀ + X₁`
(`sK_Ev`); hence `p(𝒦)(u₀ ⊗ u₀) = Ev u (p(X₀ + X₁))` (`polyApply_sK_tens`), and the coefficients of `p(X₀+X₁)`
evaluate to `p(μ + λ)` (`sum_coeff_eval`).
-/

@[expose] public section

noncomputable section

open Polynomial

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow

/-- `u ⊗ v`. -/
def tens (u v : Link ℤ → ℝ) : Link ℤ → Link ℤ → ℝ := fun e e' => u e * v e'

/-- The rows of `s` are summable against `K` on both sides. -/
def GoodM (K : Kern) (s : Link ℤ → Link ℤ → ℝ) : Prop :=
  ∀ e e', Summable (fun f => K e f * s f e') ∧ Summable (fun f => s e f * K f e')

variable {K : Kern}

theorem sK_tens (hK : K.IsSymm) (u v : Link ℤ → ℝ) :
    sK K (tens u v) = tens (K.act u) v + tens u (K.act v) := by
  funext e e'
  simp only [sK, tens, Kern.act, smul_eq_mul, Pi.add_apply]
  rw [← tsum_mul_right, ← tsum_mul_left]
  congr 1
  · exact tsum_congr fun f => by ring
  · exact tsum_congr fun f => by rw [hK f e']; ring

theorem sK_smul (a : ℝ) (s : Link ℤ → Link ℤ → ℝ) : sK K (a • s) = a • sK K s := by
  funext e e'
  simp only [sK, Pi.smul_apply, smul_eq_mul, mul_add]
  rw [← tsum_mul_left, ← tsum_mul_left]
  congr 1 <;> exact tsum_congr fun f => by ring

theorem sK_add {s t : Link ℤ → Link ℤ → ℝ} (hs : GoodM K s) (ht : GoodM K t) :
    sK K (s + t) = sK K s + sK K t := by
  funext e e'
  simp only [sK, Pi.add_apply, mul_add, add_mul]
  rw [Summable.tsum_add (hs e e').1 (ht e e').1, Summable.tsum_add (hs e e').2 (ht e e').2]
  ring

theorem GoodM.add {s t : Link ℤ → Link ℤ → ℝ} (hs : GoodM K s) (ht : GoodM K t) : GoodM K (s + t) :=
  fun e e' => ⟨by simpa only [Pi.add_apply, mul_add] using (hs e e').1.add (ht e e').1,
    by simpa only [Pi.add_apply, add_mul] using (hs e e').2.add (ht e e').2⟩

theorem GoodM.smul {s : Link ℤ → Link ℤ → ℝ} (hs : GoodM K s) (a : ℝ) : GoodM K (a • s) :=
  fun e e' => ⟨by simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm] using (hs e e').1.mul_left a,
    by simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (hs e e').2.mul_left a⟩

theorem goodM_zero : GoodM K 0 := fun e e' => ⟨by simp, by simp⟩

theorem goodM_sum {ι : Type} (S : Finset ι) (s : ι → Link ℤ → Link ℤ → ℝ) (hs : ∀ i ∈ S, GoodM K (s i)) :
    GoodM K (∑ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using goodM_zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hs a (Finset.mem_insert_self a S)).add (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))

/-- An absolutely summable field is bounded. -/
theorem abs_le_tsum {u : Link ℤ → ℝ} (hu : Summable fun e => |u e|) (e : Link ℤ) :
    |u e| ≤ ∑' f, |u f| :=
  hu.le_tsum e fun _ _ => abs_nonneg _

theorem summable_mul_of_l1 {S : ℝ} (hK : YMFlow.Lib.Misc.RowB K S) {u : Link ℤ → ℝ}
    (hu : Summable fun e => |u e|) (e : Link ℤ) : Summable fun f => K e f * u f :=
  Summable.of_norm_bounded ((hK e).1.mul_right (∑' f, |u f|)) fun f => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_tsum hu f) (abs_nonneg _)

theorem goodM_tens (hKs : K.IsSymm) {S : ℝ} (hK : YMFlow.Lib.Misc.RowB K S) {u v : Link ℤ → ℝ}
    (hu : Summable fun e => |u e|) (hv : Summable fun e => |v e|) : GoodM K (tens u v) := by
  intro e e'
  constructor
  · simpa only [tens, mul_assoc, mul_comm (v e')] using (summable_mul_of_l1 hK hu e).mul_right (v e')
  · have := (summable_mul_of_l1 hK hv e').mul_left (u e)
    refine this.congr fun f => ?_
    simp only [tens]
    rw [hKs e' f]
    ring

/-- The columns of a symmetric kernel are its rows. -/
theorem colB_of_rowB (hKs : K.IsSymm) {S : ℝ} (hK : YMFlow.Lib.Misc.RowB K S) :
    YMFlow.Lib.Series.ColB K S := fun f => by
  refine ⟨(hK f).1.congr fun e => by rw [hKs], ?_⟩
  rw [tsum_congr fun e => by rw [hKs e f]]
  exact (hK f).2

theorem l1_act (hKs : K.IsSymm) {S : ℝ} (hK : YMFlow.Lib.Misc.RowB K S) {u : Link ℤ → ℝ}
    (hu : Summable fun e => |u e|) : Summable fun e => |K.act u e| :=
  ((colB_of_rowB hKs hK).act_norm u hu).1

theorem l1_iterate (hKs : K.IsSymm) {S : ℝ} (hK : YMFlow.Lib.Misc.RowB K S) {u : Link ℤ → ℝ}
    (hu : Summable fun e => |u e|) (n : ℕ) : Summable fun e => |(K.act (M := ℝ))^[n] u e| := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact l1_act hKs hK ih

/-! ## Polynomials in two variables -/

/-- `Σ_m D_m u(m₀) ⊗ u(m₁)`. -/
def Ev (u : ℕ → Link ℤ → ℝ) (D : MvPolynomial (Fin 2) ℝ) : Link ℤ → Link ℤ → ℝ :=
  ∑ m ∈ D.support, D.coeff m • tens (u (m 0)) (u (m 1))

theorem Ev_eq_sum (u : ℕ → Link ℤ → ℝ) (D : MvPolynomial (Fin 2) ℝ) {S : Finset (Fin 2 →₀ ℕ)}
    (hS : D.support ⊆ S) : Ev u D = ∑ m ∈ S, D.coeff m • tens (u (m 0)) (u (m 1)) := by
  unfold Ev
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul]

theorem Ev_add (u : ℕ → Link ℤ → ℝ) (D D' : MvPolynomial (Fin 2) ℝ) : Ev u (D + D') = Ev u D + Ev u D' := by
  classical
  rw [Ev_eq_sum u (D + D') (S := D.support ∪ D'.support) MvPolynomial.support_add,
    Ev_eq_sum u D (Finset.subset_union_left), Ev_eq_sum u D' (Finset.subset_union_right), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add, add_smul]

theorem Ev_smul (u : ℕ → Link ℤ → ℝ) (a : ℝ) (D : MvPolynomial (Fin 2) ℝ) : Ev u (a • D) = a • Ev u D := by
  rw [Ev_eq_sum u (a • D) (MvPolynomial.support_smul.trans le_rfl), Ev, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

theorem Ev_monomial (u : ℕ → Link ℤ → ℝ) (m : Fin 2 →₀ ℕ) (r : ℝ) :
    Ev u (MvPolynomial.monomial m r) = r • tens (u (m 0)) (u (m 1)) := by
  classical
  rw [Ev_eq_sum u _ (MvPolynomial.support_monomial_subset (s := m) (a := r)), Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]

theorem Ev_zero (u : ℕ → Link ℤ → ℝ) : Ev u 0 = 0 := by simp [Ev]

theorem Ev_finset_sum (u : ℕ → Link ℤ → ℝ) {ι : Type} (S : Finset ι) (D : ι → MvPolynomial (Fin 2) ℝ) :
    Ev u (∑ i ∈ S, D i) = ∑ i ∈ S, Ev u (D i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Ev_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Ev_add, ih]

theorem goodM_Ev (hKs : K.IsSymm) {S : ℝ} (hK : YMFlow.Lib.Misc.RowB K S) {u : ℕ → Link ℤ → ℝ}
    (hu : ∀ a, Summable fun e => |u a e|) (D : MvPolynomial (Fin 2) ℝ) : GoodM K (Ev u D) :=
  goodM_sum _ _ fun _ _ => (goodM_tens hKs hK (hu _) (hu _)).smul _

/-- `𝒦 Ev(D) = Ev((X₀ + X₁) D)` when `u (a+1) = K u a`. -/
theorem sK_Ev (hKs : K.IsSymm) {S : ℝ} (hK : YMFlow.Lib.Misc.RowB K S) {u : ℕ → Link ℤ → ℝ}
    (hu : ∀ a, Summable fun e => |u a e|) (hsucc : ∀ a, u (a + 1) = K.act (u a))
    (D : MvPolynomial (Fin 2) ℝ) :
    sK K (Ev u D) = Ev u ((MvPolynomial.X 0 + MvPolynomial.X 1) * D) := by
  induction D using MvPolynomial.induction_on' with
  | monomial m r =>
    have hX : ∀ i, (MvPolynomial.X i : MvPolynomial (Fin 2) ℝ) * MvPolynomial.monomial m r =
        MvPolynomial.monomial (Finsupp.single i 1 + m) r := fun i => by
      rw [MvPolynomial.monomial_single_add, pow_one]
    rw [Ev_monomial, sK_smul, sK_tens hKs, add_mul, hX, hX, Ev_add, Ev_monomial, Ev_monomial, smul_add,
      ← hsucc, ← hsucc]
    congr 3 <;> simp [add_comm]
  | add p q hp hq =>
    rw [Ev_add, sK_add (goodM_Ev hKs hK hu p) (goodM_Ev hKs hK hu q), hp, hq, mul_add, Ev_add]

theorem iterate_sK_Ev (hKs : K.IsSymm) {S : ℝ} (hK : YMFlow.Lib.Misc.RowB K S) {u : ℕ → Link ℤ → ℝ}
    (hu : ∀ a, Summable fun e => |u a e|) (hsucc : ∀ a, u (a + 1) = K.act (u a)) (n : ℕ) :
    (sK K)^[n] (Ev u 1) = Ev u ((MvPolynomial.X 0 + MvPolynomial.X 1) ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, sK_Ev hKs hK hu hsucc, pow_succ']

theorem Ev_one (u : ℕ → Link ℤ → ℝ) : Ev u 1 = tens (u 0) (u 0) := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, Ev_monomial, one_smul]
  rfl

/-- `p(𝒦)(u₀ ⊗ u₀) = Ev(p(X₀ + X₁))`. -/
theorem polyApply_sK_tens (hKs : K.IsSymm) {S : ℝ} (hK : YMFlow.Lib.Misc.RowB K S) {u : ℕ → Link ℤ → ℝ}
    (hu : ∀ a, Summable fun e => |u a e|) (hsucc : ∀ a, u (a + 1) = K.act (u a)) (P : ℝ[X]) :
    polyApply P (sK K) (tens (u 0) (u 0)) =
      Ev u (aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) P) := by
  have hP : aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) P =
      ∑ i ∈ P.support, P.coeff i • (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ^ i := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]
  rw [hP, Ev_finset_sum, polyApply, ← Ev_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Ev_smul, iterate_sK_Ev hKs hK hu hsucc]

/-- `Σ_m D_m μ^{m₀} λ^{m₁} = p(μ + λ)` for `D = p(X₀ + X₁)`. -/
theorem sum_coeff_eval (P : ℝ[X]) (x y : ℝ) :
    ∑ m ∈ (aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) P).support,
        (aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) P).coeff m * (x ^ m 0 * y ^ m 1) =
      P.eval (x + y) := by
  have h := MvPolynomial.eval_eq' ![x, y]
    (aeval (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) P)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [← h]
  have h2 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![x, y])
    (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) P
  rw [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at h2
  calc _ = (MvPolynomial.aeval ![x, y]) (aeval (MvPolynomial.X 0 + MvPolynomial.X 1 :
        MvPolynomial (Fin 2) ℝ) P) := rfl
    _ = _ := h2.symm
    _ = _ := by simp

end YMFlow.M456.Proofs.QuadApprox
