module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# t.expansion: the algebra of asymptotic expansions

Families of quantities indexed by events `e : E`, with a level `μ e : ℕ` and a small parameter
`t e ∈ [0, T]`. `ConvPoly P`: a family of polynomials `P n` of bounded degree whose coefficients
converge as `n → ∞` (the coefficients of the paper, which "converge as `m → ∞` and do not depend on `β`
and `L`"). `Small t k f`: `|f| ≤ C t^k`. `ExpW t μ k f P`: `|f - P_{μ e}(t)| ≤ C t^{k+1}`.
The expansions are closed under sums, products, powers, inverses and square roots (05:198-204).
-/

@[expose] public section

noncomputable section

open Polynomial Filter Topology

namespace YMFlow.M2.Proofs.TheoremF

/-! ## Convergent polynomial families -/

/-- A family of polynomials of bounded degree whose coefficients converge. -/
def ConvPoly (P : ℕ → ℝ[X]) : Prop :=
  (∃ D : ℕ, ∀ n, (P n).natDegree ≤ D) ∧ ∀ i, ∃ l : ℝ, Tendsto (fun n => (P n).coeff i) atTop (𝓝 l)

theorem ConvPoly.const (P : ℝ[X]) : ConvPoly fun _ => P :=
  ⟨⟨P.natDegree, fun _ => le_rfl⟩, fun _ => ⟨_, tendsto_const_nhds⟩⟩

theorem ConvPoly.C {c : ℕ → ℝ} (hc : ∃ l, Tendsto c atTop (𝓝 l)) :
    ConvPoly fun n => Polynomial.C (c n) := by
  refine ⟨⟨0, fun n => by simp⟩, fun i => ?_⟩
  obtain ⟨l, hl⟩ := hc
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact ⟨l, by simpa using hl⟩
  · refine ⟨0, ?_⟩
    simp only [coeff_C, if_neg hi.ne']
    exact tendsto_const_nhds

theorem ConvPoly.add {P Q : ℕ → ℝ[X]} (hP : ConvPoly P) (hQ : ConvPoly Q) :
    ConvPoly fun n => P n + Q n := by
  obtain ⟨⟨D₁, h₁⟩, c₁⟩ := hP
  obtain ⟨⟨D₂, h₂⟩, c₂⟩ := hQ
  refine ⟨⟨max D₁ D₂, fun n => (natDegree_add_le _ _).trans (max_le_max (h₁ n) (h₂ n))⟩, fun i => ?_⟩
  obtain ⟨l₁, t₁⟩ := c₁ i
  obtain ⟨l₂, t₂⟩ := c₂ i
  exact ⟨l₁ + l₂, by simpa only [coeff_add] using t₁.add t₂⟩

theorem ConvPoly.sub {P Q : ℕ → ℝ[X]} (hP : ConvPoly P) (hQ : ConvPoly Q) :
    ConvPoly fun n => P n - Q n := by
  obtain ⟨⟨D₁, h₁⟩, c₁⟩ := hP
  obtain ⟨⟨D₂, h₂⟩, c₂⟩ := hQ
  refine ⟨⟨max D₁ D₂, fun n => (natDegree_sub_le _ _).trans (max_le_max (h₁ n) (h₂ n))⟩, fun i => ?_⟩
  obtain ⟨l₁, t₁⟩ := c₁ i
  obtain ⟨l₂, t₂⟩ := c₂ i
  exact ⟨l₁ - l₂, by simpa only [coeff_sub] using t₁.sub t₂⟩

theorem ConvPoly.mul {P Q : ℕ → ℝ[X]} (hP : ConvPoly P) (hQ : ConvPoly Q) :
    ConvPoly fun n => P n * Q n := by
  obtain ⟨⟨D₁, h₁⟩, c₁⟩ := hP
  obtain ⟨⟨D₂, h₂⟩, c₂⟩ := hQ
  refine ⟨⟨D₁ + D₂, fun n => natDegree_mul_le.trans (add_le_add (h₁ n) (h₂ n))⟩, fun i => ?_⟩
  simp only [coeff_mul]
  exact ⟨_, tendsto_finsetSum _ fun x _ => (c₁ x.1).choose_spec.mul (c₂ x.2).choose_spec⟩

theorem ConvPoly.pow {P : ℕ → ℝ[X]} (hP : ConvPoly P) (k : ℕ) : ConvPoly fun n => P n ^ k := by
  induction k with
  | zero => simpa using ConvPoly.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hP

theorem ConvPoly.sum {ι : Type*} (s : Finset ι) {P : ι → ℕ → ℝ[X]} (h : ∀ i ∈ s, ConvPoly (P i)) :
    ConvPoly fun n => ∑ i ∈ s, P i n := by
  induction s using Finset.cons_induction with
  | empty => simpa using ConvPoly.const 0
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

theorem ConvPoly.coeff_bdd {P : ℕ → ℝ[X]} (hP : ConvPoly P) (i : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ n, |(P n).coeff i| ≤ B := by
  obtain ⟨l, hl⟩ := hP.2 i
  have hb : Bornology.IsBounded (Set.range fun n => (P n).coeff i) := Metric.isBounded_range_of_tendsto _ hl
  obtain ⟨B, hB⟩ := hb.subset_closedBall 0
  have h : ∀ n, |(P n).coeff i| ≤ B := fun n => by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hB (Set.mem_range_self n)
  exact ⟨B, (abs_nonneg _).trans (h 0), h⟩

/-- The tail of a convergent family beyond the degree `k` is `O(t^{k+1})` on `[0, T]`. -/
theorem ConvPoly.tail {P : ℕ → ℝ[X]} (hP : ConvPoly P) (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C, 0 ≤ C ∧ ∀ n (t : ℝ), 0 ≤ t → t ≤ T →
      |eval t (P n) - ∑ i ∈ Finset.range (k + 1), (P n).coeff i * t ^ i| ≤ C * t ^ (k + 1) := by
  obtain ⟨D, hD⟩ := hP.1
  choose B hB0 hB using hP.coeff_bdd
  refine ⟨∑ i ∈ Finset.Ico (k + 1) (D + k + 1), B i * T ^ (i - (k + 1)),
    Finset.sum_nonneg fun i _ => mul_nonneg (hB0 i) (pow_nonneg hT _), fun n t ht htT => ?_⟩
  have hlt : (P n).natDegree < D + k + 1 := by have := hD n; omega
  rw [eval_eq_sum_range' hlt, ← Finset.sum_range_add_sum_Ico _ (show k + 1 ≤ D + k + 1 by omega),
    add_sub_cancel_left, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : k + 1 ≤ i := (Finset.mem_Ico.1 hi).1
  have hsplit : t ^ i = t ^ (k + 1) * t ^ (i - (k + 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht _), hsplit]
  have h1 := hB i n
  have h2 : t ^ (i - (k + 1)) ≤ T ^ (i - (k + 1)) := pow_le_pow_left₀ ht htT _
  have h3 : 0 ≤ t ^ (k + 1) := pow_nonneg ht _
  have h4 : 0 ≤ t ^ (i - (k + 1)) := pow_nonneg ht _
  calc |(P n).coeff i| * (t ^ (k + 1) * t ^ (i - (k + 1)))
      ≤ B i * (t ^ (k + 1) * T ^ (i - (k + 1))) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 h3) (mul_nonneg h3 h4) (hB0 i)
    _ = B i * T ^ (i - (k + 1)) * t ^ (k + 1) := by ring

/-- A convergent family is bounded on `[0, T]`. -/
theorem ConvPoly.eval_bdd {P : ℕ → ℝ[X]} (hP : ConvPoly P) {T : ℝ} (hT : 0 ≤ T) :
    ∃ B, 0 ≤ B ∧ ∀ n (t : ℝ), 0 ≤ t → t ≤ T → |eval t (P n)| ≤ B := by
  obtain ⟨C, hC0, hC⟩ := hP.tail 0 hT
  obtain ⟨B, hB0, hB⟩ := hP.coeff_bdd 0
  refine ⟨B + C * T, add_nonneg hB0 (mul_nonneg hC0 hT), fun n t ht htT => ?_⟩
  have h := hC n t ht htT
  simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one] at h
  have h' : C * t ≤ C * T := mul_le_mul_of_nonneg_left htT hC0
  calc |eval t (P n)| ≤ |(P n).coeff 0| + |eval t (P n) - (P n).coeff 0| := by
        have := abs_add_le ((P n).coeff 0) (eval t (P n) - (P n).coeff 0)
        simpa using this
    _ ≤ B + C * T := add_le_add (hB n) (h.trans h')

/-! ## Small quantities -/

variable {E : Type*}

/-- The parameter `t` takes its values in `[0, T]`. -/
def Param (t : E → ℝ) (T : ℝ) : Prop := 0 ≤ T ∧ ∀ e, 0 ≤ t e ∧ t e ≤ T

/-- `|f| ≤ C t^k`. -/
def Small (t : E → ℝ) (k : ℕ) (f : E → ℝ) : Prop := ∃ C, 0 ≤ C ∧ ∀ e, |f e| ≤ C * t e ^ k

variable {t : E → ℝ} {T : ℝ}

theorem Small.of_le {k : ℕ} {f g : E → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ e, |f e| ≤ c * |g e|)
    (hg : Small t k g) : Small t k f := by
  obtain ⟨C, hC0, hC⟩ := hg
  exact ⟨c * C, mul_nonneg hc hC0, fun e => (h e).trans <| by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC e) hc⟩

theorem Small.of_eq {k : ℕ} {f g : E → ℝ} (h : ∀ e, f e = g e) (hg : Small t k g) :
    Small t k f :=
  hg.of_le zero_le_one fun e => by rw [h e, one_mul]

theorem Small.add {k : ℕ} {f g : E → ℝ} (hf : Small t k f) (hg : Small t k g) :
    Small t k fun e => f e + g e := by
  obtain ⟨C₁, h₁0, h₁⟩ := hf
  obtain ⟨C₂, h₂0, h₂⟩ := hg
  exact ⟨C₁ + C₂, add_nonneg h₁0 h₂0, fun e => (abs_add_le _ _).trans <| by
    rw [add_mul]; exact add_le_add (h₁ e) (h₂ e)⟩

theorem Small.neg {k : ℕ} {f : E → ℝ} (hf : Small t k f) : Small t k fun e => -f e :=
  Small.of_le zero_le_one (fun e => by simp) hf

theorem Small.sub {k : ℕ} {f g : E → ℝ} (hf : Small t k f) (hg : Small t k g) :
    Small t k fun e => f e - g e := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Small.mul {a b : ℕ} {f g : E → ℝ} (hp : Param t T) (hf : Small t a f)
    (hg : Small t b g) : Small t (a + b) fun e => f e * g e := by
  obtain ⟨C₁, h₁0, h₁⟩ := hf
  obtain ⟨C₂, h₂0, h₂⟩ := hg
  refine ⟨C₁ * C₂, mul_nonneg h₁0 h₂0, fun e => ?_⟩
  rw [abs_mul, pow_add]
  calc |f e| * |g e| ≤ (C₁ * t e ^ a) * (C₂ * t e ^ b) :=
        mul_le_mul (h₁ e) (h₂ e) (abs_nonneg _) (mul_nonneg h₁0 (pow_nonneg (hp.2 e).1 _))
    _ = C₁ * C₂ * (t e ^ a * t e ^ b) := by ring

theorem Small.mono {k k' : ℕ} {f : E → ℝ} (hp : Param t T) (hk : k ≤ k') (hf : Small t k' f) :
    Small t k f := by
  obtain ⟨C, hC0, hC⟩ := hf
  refine ⟨C * T ^ (k' - k), mul_nonneg hC0 (pow_nonneg hp.1 _), fun e => (hC e).trans ?_⟩
  have hsplit : t e ^ k' = t e ^ k * t e ^ (k' - k) := by rw [← pow_add]; congr 1; omega
  rw [hsplit]
  have h1 : t e ^ (k' - k) ≤ T ^ (k' - k) := pow_le_pow_left₀ (hp.2 e).1 (hp.2 e).2 _
  have h2 : 0 ≤ t e ^ k := pow_nonneg (hp.2 e).1 _
  calc C * (t e ^ k * t e ^ (k' - k)) ≤ C * (t e ^ k * T ^ (k' - k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h2) hC0
    _ = C * T ^ (k' - k) * t e ^ k := by ring

theorem Small.pow_self (hp : Param t T) (k : ℕ) : Small t k fun e => t e ^ k :=
  ⟨1, zero_le_one, fun e => by rw [abs_of_nonneg (pow_nonneg (hp.2 e).1 _), one_mul]⟩

theorem Small.of_bdd {f : E → ℝ} {B : ℝ} (h : ∀ e, |f e| ≤ B) : Small t 0 f :=
  ⟨max B 0, le_max_right _ _, fun e => by simpa using (h e).trans (le_max_left B 0)⟩

/-- Transfer to a comparable parameter: `t ≤ c s`. -/
theorem Small.transfer {s : E → ℝ} {k : ℕ} {f : E → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (ht0 : ∀ e, 0 ≤ t e) (hts : ∀ e, t e ≤ c * s e) (hf : Small t k f) : Small s k f := by
  obtain ⟨C, hC0, hC⟩ := hf
  refine ⟨C * c ^ k, mul_nonneg hC0 (pow_nonneg hc _), fun e => (hC e).trans ?_⟩
  have h1 : t e ^ k ≤ (c * s e) ^ k := pow_le_pow_left₀ (ht0 e) (hts e) _
  calc C * t e ^ k ≤ C * (c * s e) ^ k := mul_le_mul_of_nonneg_left h1 hC0
    _ = C * c ^ k * s e ^ k := by rw [mul_pow]; ring

/-! ## Expansions -/

/-- `f = P_{μ e}(t) + O(t^{k+1})` with a convergent family `P`. -/
def ExpW (t : E → ℝ) (μ : E → ℕ) (k : ℕ) (f : E → ℝ) (P : ℕ → ℝ[X]) : Prop :=
  ConvPoly P ∧ Small t (k + 1) fun e => f e - eval (t e) (P (μ e))

variable {μ : E → ℕ}

theorem ExpW.exact {k : ℕ} {f : E → ℝ} {P : ℕ → ℝ[X]} (hP : ConvPoly P)
    (h : ∀ e, f e = eval (t e) (P (μ e))) : ExpW t μ k f P :=
  ⟨hP, ⟨0, le_rfl, fun e => by simp [h e]⟩⟩

theorem ExpW.seq {k : ℕ} {c : ℕ → ℝ} (hc : ∃ l, Tendsto c atTop (𝓝 l)) :
    ExpW t μ k (fun e => c (μ e)) fun n => Polynomial.C (c n) :=
  ExpW.exact (ConvPoly.C hc) fun e => by simp

theorem ExpW.tpow (k i : ℕ) : ExpW t μ k (fun e => t e ^ i) fun _ => X ^ i :=
  ExpW.exact (ConvPoly.const _) fun e => by simp

theorem ExpW.mono {k k' : ℕ} {f : E → ℝ} {P : ℕ → ℝ[X]} (hp : Param t T) (hk : k' ≤ k)
    (h : ExpW t μ k f P) : ExpW t μ k' f P :=
  ⟨h.1, h.2.mono hp (by omega)⟩

theorem ExpW.congr {k : ℕ} {f f' : E → ℝ} {P : ℕ → ℝ[X]} (h : ExpW t μ k f P)
    (hd : Small t (k + 1) fun e => f' e - f e) : ExpW t μ k f' P :=
  ⟨h.1, (hd.add h.2).of_eq fun e => by ring⟩

theorem ExpW.congr_eq {k : ℕ} {f f' : E → ℝ} {P : ℕ → ℝ[X]} (h : ExpW t μ k f P)
    (hd : ∀ e, f' e = f e) : ExpW t μ k f' P :=
  ⟨h.1, h.2.of_eq fun e => by rw [hd e]⟩

theorem ExpW.add {k : ℕ} {f g : E → ℝ} {P Q : ℕ → ℝ[X]} (hf : ExpW t μ k f P)
    (hg : ExpW t μ k g Q) : ExpW t μ k (fun e => f e + g e) fun n => P n + Q n :=
  ⟨hf.1.add hg.1, (hf.2.add hg.2).of_eq fun e => by simp only [eval_add]; ring⟩

theorem ExpW.sub {k : ℕ} {f g : E → ℝ} {P Q : ℕ → ℝ[X]} (hf : ExpW t μ k f P)
    (hg : ExpW t μ k g Q) : ExpW t μ k (fun e => f e - g e) fun n => P n - Q n :=
  ⟨hf.1.sub hg.1, (hf.2.sub hg.2).of_eq fun e => by simp only [eval_sub]; ring⟩

theorem ExpW.sum {ι : Type*} (s : Finset ι) {k : ℕ} {f : ι → E → ℝ} {P : ι → ℕ → ℝ[X]}
    (h : ∀ i ∈ s, ExpW t μ k (f i) (P i)) :
    ExpW t μ k (fun e => ∑ i ∈ s, f i e) fun n => ∑ i ∈ s, P i n := by
  induction s using Finset.cons_induction with
  | empty => exact ExpW.exact (by simpa using ConvPoly.const 0) fun e => by simp
  | cons a s ha ih =>
    have h' := (h a (Finset.mem_cons_self a s)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
    simpa only [Finset.sum_cons] using h'

/-- The polynomial part of an expansion is bounded. -/
theorem ExpW.eval_small {P : ℕ → ℝ[X]} (hP : ConvPoly P) (hp : Param t T) :
    Small t 0 fun e => eval (t e) (P (μ e)) := by
  obtain ⟨B, -, hB⟩ := hP.eval_bdd hp.1
  exact Small.of_bdd fun e => hB _ _ (hp.2 e).1 (hp.2 e).2

/-- A polynomial part with vanishing constant coefficients is `O(t)`. -/
theorem ExpW.eval_small_one {P : ℕ → ℝ[X]} (hP : ConvPoly P) (h0 : ∀ n, (P n).coeff 0 = 0)
    (hp : Param t T) : Small t 1 fun e => eval (t e) (P (μ e)) := by
  obtain ⟨C, hC0, hC⟩ := hP.tail 0 hp.1
  refine ⟨C, hC0, fun e => ?_⟩
  have := hC (μ e) (t e) (hp.2 e).1 (hp.2 e).2
  simpa [h0] using this

theorem ExpW.small0 {k : ℕ} {f : E → ℝ} {P : ℕ → ℝ[X]} (h : ExpW t μ k f P) (hp : Param t T) :
    Small t 0 f :=
  ((h.2.mono hp (Nat.zero_le _)).add (ExpW.eval_small h.1 hp)).of_eq fun e => by ring

theorem ExpW.small1 {k : ℕ} {f : E → ℝ} {P : ℕ → ℝ[X]} (h : ExpW t μ k f P)
    (h0 : ∀ n, (P n).coeff 0 = 0) (hp : Param t T) : Small t 1 f :=
  ((h.2.mono hp (by omega : 1 ≤ k + 1)).add (ExpW.eval_small_one h.1 h0 hp)).of_eq fun e => by ring

/-- **Products.** `fg - PQ = f(g - Q) + Q(f - P)`. -/
theorem ExpW.mul {k l j i k' : ℕ} {f g : E → ℝ} {P Q : ℕ → ℝ[X]} (hp : Param t T)
    (hf : ExpW t μ k f P) (hg : ExpW t μ l g Q) (hfj : Small t j f)
    (hQi : Small t i fun e => eval (t e) (Q (μ e))) (h1 : k' ≤ j + l) (h2 : k' ≤ i + k) :
    ExpW t μ k' (fun e => f e * g e) fun n => P n * Q n := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  have a1 := (hfj.mul hp hg.2).mono hp (by omega : k' + 1 ≤ j + (l + 1))
  have a2 := (hQi.mul hp hf.2).mono hp (by omega : k' + 1 ≤ i + (k + 1))
  exact (a1.add a2).of_eq fun e => by simp only [eval_mul]; ring

theorem ExpW.mul0 {k : ℕ} {f g : E → ℝ} {P Q : ℕ → ℝ[X]} (hp : Param t T)
    (hf : ExpW t μ k f P) (hg : ExpW t μ k g Q) :
    ExpW t μ k (fun e => f e * g e) fun n => P n * Q n :=
  hf.mul hp hg (hf.small0 hp) (ExpW.eval_small hg.1 hp) (by omega) (by omega)

theorem ExpW.pow {k : ℕ} {f : E → ℝ} {P : ℕ → ℝ[X]} (hp : Param t T) (hf : ExpW t μ k f P)
    (n : ℕ) : ExpW t μ k (fun e => f e ^ n) fun m => P m ^ n := by
  induction n with
  | zero => exact ExpW.exact (by simpa using ConvPoly.const 1) fun e => by simp
  | succ n ih => simpa only [pow_succ] using ih.mul0 hp hf

/-- **Truncation** at the order of the expansion. -/
theorem ExpW.trunc {k : ℕ} {f : E → ℝ} {P : ℕ → ℝ[X]} (hp : Param t T) (h : ExpW t μ k f P) :
    ∃ C, 0 < C ∧ ∀ e,
      |f e - ∑ i ∈ Finset.range (k + 1), (P (μ e)).coeff i * t e ^ i| ≤ C * t e ^ (k + 1) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := h.1.tail k hp.1
  obtain ⟨C₂, hC₂0, hC₂⟩ := h.2
  refine ⟨C₁ + C₂ + 1, by positivity, fun e => ?_⟩
  have a := hC₁ (μ e) (t e) (hp.2 e).1 (hp.2 e).2
  have b := hC₂ e
  have hq : 0 ≤ t e ^ (k + 1) := pow_nonneg (hp.2 e).1 _
  set S := ∑ i ∈ Finset.range (k + 1), (P (μ e)).coeff i * t e ^ i
  calc |f e - S| ≤ |f e - eval (t e) (P (μ e))| + |eval (t e) (P (μ e)) - S| := by
        have := abs_add_le (f e - eval (t e) (P (μ e))) (eval (t e) (P (μ e)) - S)
        simpa only [sub_add_sub_cancel] using this
    _ ≤ C₂ * t e ^ (k + 1) + C₁ * t e ^ (k + 1) := add_le_add b a
    _ ≤ (C₁ + C₂ + 1) * t e ^ (k + 1) := by nlinarith

end YMFlow.M2.Proofs.TheoremF
