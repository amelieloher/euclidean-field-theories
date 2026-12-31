module
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import YMFlow.M1.Defs.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import YMFlow.M2.Statements.Heat
public import Mathlib.Logic.Equiv.Fin.Basic
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Gaussian.Gaussian03

/-!
# x.heatgauss, helper: two solutions of the recursion have the same first derivatives

`PEq f g`: `∂_a f = ∂_a g` for every `a` (`f - g` is a constant). The recursion
`(k+1) V_{j,k+1} = 𝓛 V_{j,k} - ½ Σ_{1 ≤ i < j} Σ_{a ≤ k} 𝔅(V_{i,a}, V_{j-i,k-a})` reads only first derivatives (`𝓛`
commutes with `∂_a`, `𝔅` reads `∂f`, `∂g`), so by induction on `j` and `k`, two families which solve it up to `PEq`,
with `PEq` initial values, are `PEq`.
-/

public section

noncomputable section

open Finset MvPolynomial

namespace YMFlow.M2.Proofs.HeatGauss

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Equal first derivatives. -/
@[expose] def PEq (f g : MvPolynomial σ ℝ) : Prop := ∀ a, pderiv a f = pderiv a g

omit [Fintype σ] [DecidableEq σ] in
theorem PEq.rfl' (f : MvPolynomial σ ℝ) : PEq f f := fun _ => rfl

omit [Fintype σ] [DecidableEq σ] in
theorem PEq.symm' {f g : MvPolynomial σ ℝ} (h : PEq f g) : PEq g f := fun a => (h a).symm

omit [Fintype σ] [DecidableEq σ] in
theorem PEq.trans' {f g h : MvPolynomial σ ℝ} (h1 : PEq f g) (h2 : PEq g h) : PEq f h := fun a =>
  (h1 a).trans (h2 a)

omit [Fintype σ] [DecidableEq σ] in
theorem PEq.add' {f g f' g' : MvPolynomial σ ℝ} (h1 : PEq f f') (h2 : PEq g g') : PEq (f + g) (f' + g') :=
  fun a => by rw [map_add, map_add, h1 a, h2 a]

omit [Fintype σ] [DecidableEq σ] in
theorem PEq.sub' {f g f' g' : MvPolynomial σ ℝ} (h1 : PEq f f') (h2 : PEq g g') : PEq (f - g) (f' - g') :=
  fun a => by rw [map_sub, map_sub, h1 a, h2 a]

omit [Fintype σ] [DecidableEq σ] in
theorem PEq.smul' (c : ℝ) {f g : MvPolynomial σ ℝ} (h : PEq f g) : PEq (c • f) (c • g) :=
  fun a => by rw [(pderiv a).map_smul, (pderiv a).map_smul, h a]

omit [Fintype σ] [DecidableEq σ] in
theorem PEq.sum' {ι : Type*} (s : Finset ι) {f g : ι → MvPolynomial σ ℝ} (h : ∀ i ∈ s, PEq (f i) (g i)) :
    PEq (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  fun a => by rw [map_sum, map_sum]; exact Finset.sum_congr rfl fun i hi => h i hi a

omit [Fintype σ] in
theorem PEq.zero_of_totalDegree {f : MvPolynomial σ ℝ} (h : f.totalDegree = 0) : PEq f 0 :=
  fun a => by rw [Lib.Gaussian.pderiv_eq_zero_of_totalDegree a h, map_zero]

theorem PEq.lapP' (G : σ → σ → ℝ) {f g : MvPolynomial σ ℝ} (h : PEq f g) : PEq (Lib.Gaussian.lapP G f) (Lib.Gaussian.lapP G g) :=
  fun a => by rw [Lib.Gaussian.pderiv_lapP, Lib.Gaussian.pderiv_lapP, h a]

theorem bilP_congr (G : σ → σ → ℝ) {f g f' g' : MvPolynomial σ ℝ} (hf : PEq f f') (hg : PEq g g') :
    Lib.Gaussian.bilP G f g = Lib.Gaussian.bilP G f' g' := by
  simp only [Lib.Gaussian.bilP, hf _, hg _]

theorem bilP_zero_left (G : σ → σ → ℝ) (g : MvPolynomial σ ℝ) : Lib.Gaussian.bilP G 0 g = 0 := by simp [Lib.Gaussian.bilP]

theorem bilP_zero_right (G : σ → σ → ℝ) (f : MvPolynomial σ ℝ) : Lib.Gaussian.bilP G f 0 = 0 := by simp [Lib.Gaussian.bilP]

/-- `Σ_{1 ≤ i < j} Σ_{a ≤ k} 𝔅(V_{i,a}, V_{j-i,k-a})`, in the indexing of `heatQuad`. -/
@[expose] def quadS (G : σ → σ → ℝ) (V : ℕ → ℕ → MvPolynomial σ ℝ) (j k : ℕ) : MvPolynomial σ ℝ :=
  ∑ i : Fin j, ∑ a : Fin (k + 1), if 1 ≤ (i : ℕ) then Lib.Gaussian.bilP G (V i a) (V (j - i) (k - a)) else 0

theorem quadS_congr (G : σ → σ → ℝ) {V W : ℕ → ℕ → MvPolynomial σ ℝ} (j k : ℕ)
    (h : ∀ i, 1 ≤ i → i < j → ∀ a, PEq (V i a) (W i a)) : quadS G V j k = quadS G W j k := by
  unfold quadS
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs with hi
  · exact bilP_congr G (h i hi i.2 a) (h (j - i) (by omega) (by omega) (k - a))
  · rfl

theorem antidiag_quadS (G : σ → σ → ℝ) (V : ℕ → ℕ → MvPolynomial σ ℝ) (h0 : ∀ k, V 0 k = 0) (j k : ℕ) :
    ∑ p ∈ antidiagonal j, ∑ q ∈ antidiagonal k, Lib.Gaussian.bilP G (V p.1 q.1) (V p.2 q.2) = quadS G V j k := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i i' => ∑ q ∈ antidiagonal k,
    Lib.Gaussian.bilP G (V i q.1) (V i' q.2)), Finset.sum_range_succ]
  simp only [Nat.sub_self, h0, bilP_zero_right, Finset.sum_const_zero, add_zero]
  unfold quadS
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a a' => Lib.Gaussian.bilP G (V i a) (V (j - i) a')),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with hi
  · rfl
  · rw [show (i : ℕ) = 0 by omega, h0, bilP_zero_left]

omit [Fintype σ] [DecidableEq σ] in
theorem pderiv_mul_natCast (a : σ) (x : MvPolynomial σ ℝ) (k : ℕ) :
    pderiv a (x * ((k : MvPolynomial σ ℝ) + 1)) = pderiv a x * ((k : MvPolynomial σ ℝ) + 1) := by
  rw [Derivation.leibniz, map_add, Derivation.map_natCast, Derivation.map_one_eq_zero, add_zero, smul_zero,
    zero_add, smul_eq_mul, mul_comm]

omit [Fintype σ] [DecidableEq σ] in
theorem natCast_add_one_ne_zero (k : ℕ) : ((k : MvPolynomial σ ℝ) + 1) ≠ 0 := by
  rw [show ((k : MvPolynomial σ ℝ) + 1) = C ((k : ℝ) + 1) by simp]
  exact fun h => (by positivity : (k : ℝ) + 1 ≠ 0) ((C_eq_zero (σ := σ)).1 h)

theorem compare (G : σ → σ → ℝ) (Λ u : ℕ → ℕ → MvPolynomial σ ℝ) (n : ℕ)
    (hΛ : ∀ j, 1 ≤ j → j ≤ n → ∀ k, PEq (Λ j (k + 1) * ((k : MvPolynomial σ ℝ) + 1))
      (Lib.Gaussian.lapP G (Λ j k) - (1 / 2 : ℝ) • quadS G Λ j k))
    (hu : ∀ j, 1 ≤ j → j ≤ n → ∀ k, PEq (u j (k + 1) * ((k : MvPolynomial σ ℝ) + 1))
      (Lib.Gaussian.lapP G (u j k) - (1 / 2 : ℝ) • quadS G u j k))
    (h0 : ∀ j, 1 ≤ j → j ≤ n → PEq (Λ j 0) (u j 0)) :
    ∀ j, 1 ≤ j → j ≤ n → ∀ k, PEq (Λ j k) (u j k) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
    intro hj hjn k
    induction k with
    | zero => exact h0 j hj hjn
    | succ k ihk =>
      have hq : quadS G Λ j k = quadS G u j k :=
        quadS_congr G j k fun i hi hij a => IH i hij hi (by omega) a
      have e := ((hΛ j hj hjn k).trans' (((ihk.lapP' G).sub' (PEq.rfl' _)).trans'
        (by rw [hq]; exact PEq.rfl' _))).trans' (hu j hj hjn k).symm'
      intro a
      have := e a
      rw [pderiv_mul_natCast, pderiv_mul_natCast] at this
      exact mul_right_cancel₀ (natCast_add_one_ne_zero k) this

end YMFlow.M2.Proofs.HeatGauss
