module

public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Series.Series04

/-!
# YMFlow.Lib.Ward.Ward02

Library subject `Ward`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Ward.T3`
- `YMFlow.M3.Proofs.Ward.Cls`
- `YMFlow.M3.Proofs.Ward.Mat`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Ward

open Filter Topology
open YMFlow

/-- `ℝ[t]/(t³)`. -/
def T3 : Type := Fin 3 → ℝ

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.T3

open Filter Topology
open YMFlow

instance  instAddCommGroup : AddCommGroup T3 := inferInstanceAs (AddCommGroup (Fin 3 → ℝ))

instance  instModuleReal : Module ℝ T3 := inferInstanceAs (Module ℝ (Fin 3 → ℝ))

instance  instTopologicalSpace : TopologicalSpace T3 := inferInstanceAs (TopologicalSpace (Fin 3 → ℝ))

instance  instIsTopologicalAddGroup : IsTopologicalAddGroup T3 := inferInstanceAs (IsTopologicalAddGroup (Fin 3 → ℝ))

instance  instT2Space : T2Space T3 := inferInstanceAs (T2Space (Fin 3 → ℝ))

instance  instCoeFunForallFinOfNatNatReal : CoeFun T3 (fun _ => Fin 3 → ℝ) := ⟨fun a => a⟩

/-- The element with the given coefficients. -/
def mk (f : Fin 3 → ℝ) : T3 := f

@[simp] theorem mk_apply (f : Fin 3 → ℝ) (n : Fin 3) : mk f n = f n := rfl

@[simp] theorem add_apply (a b : T3) (n : Fin 3) : (a + b) n = a n + b n := rfl

@[simp] theorem sub_apply (a b : T3) (n : Fin 3) : (a - b) n = a n - b n := rfl

@[simp] theorem neg_apply (a : T3) (n : Fin 3) : (-a) n = -a n := rfl

@[simp] theorem zero_apply (n : Fin 3) : (0 : T3) n = 0 := rfl

@[simp] theorem smul_apply (r : ℝ) (a : T3) (n : Fin 3) : (r • a) n = r * a n := rfl

theorem ext {a b : T3} (h : ∀ n, a n = b n) : a = b := funext h

/-- The Cauchy product modulo `t³`. -/
def mul (a b : T3) : T3 := ![a 0 * b 0, a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 1 * b 1 + a 2 * b 0]

instance  instMul : Mul T3 := ⟨mul⟩

instance  instOne : One T3 := ⟨![1, 0, 0]⟩

@[simp] theorem mul_apply0 (a b : T3) : (a * b) 0 = a 0 * b 0 := rfl

@[simp] theorem mul_apply1 (a b : T3) : (a * b) 1 = a 0 * b 1 + a 1 * b 0 := rfl

@[simp] theorem mul_apply2 (a b : T3) : (a * b) 2 = a 0 * b 2 + a 1 * b 1 + a 2 * b 0 := rfl

@[simp] theorem one_apply0 : (1 : T3) 0 = 1 := rfl

@[simp] theorem one_apply1 : (1 : T3) 1 = 0 := rfl

@[simp] theorem one_apply2 : (1 : T3) 2 = 0 := rfl

theorem ext3 {a b : T3} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  refine ext fun n => ?_
  fin_cases n
  · exact h0
  · exact h1
  · exact h2

instance  instCommRing : CommRing T3 :=
  { (inferInstance : AddCommGroup T3) with
    mul := (· * ·)
    one := 1
    mul_assoc := fun a b c => ext3 (by simp; ring) (by simp; ring) (by simp; ring)
    one_mul := fun a => ext3 (by simp) (by simp) (by simp)
    mul_one := fun a => ext3 (by simp) (by simp) (by simp)
    zero_mul := fun a => ext3 (by simp) (by simp) (by simp)
    mul_zero := fun a => ext3 (by simp) (by simp) (by simp)
    left_distrib := fun a b c => ext3 (by simp; ring) (by simp; ring) (by simp; ring)
    right_distrib := fun a b c => ext3 (by simp; ring) (by simp; ring) (by simp; ring)
    mul_comm := fun a b => ext3 (by simp; ring) (by simp; ring) (by simp; ring) }

theorem mul_apply (a b : T3) (n : Fin 3) :
    (a * b) n = ∑ k : Fin 3, if (k : ℕ) ≤ n then a k * b ⟨n - k, by omega⟩ else 0 := by
  fin_cases n
  · simp
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three]

theorem mul_cont : Continuous fun p : T3 × T3 => p.1 * p.2 := by
  have hc : ∀ k : Fin 3, Continuous fun a : T3 => a k := fun k => continuous_apply (A := fun _ => ℝ) k
  refine continuous_pi fun n => ?_
  fin_cases n
  · exact ((hc 0).comp continuous_fst).mul ((hc 0).comp continuous_snd)
  · exact (((hc 0).comp continuous_fst).mul ((hc 1).comp continuous_snd)).add
      (((hc 1).comp continuous_fst).mul ((hc 0).comp continuous_snd))
  · exact ((((hc 0).comp continuous_fst).mul ((hc 2).comp continuous_snd)).add
      (((hc 1).comp continuous_fst).mul ((hc 1).comp continuous_snd))).add
      (((hc 2).comp continuous_fst).mul ((hc 0).comp continuous_snd))

instance  instContinuousMul : ContinuousMul T3 := ⟨mul_cont⟩

instance  instIsTopologicalRing : IsTopologicalRing T3 := {}

theorem summable_iff {ι : Type} {f : ι → T3} : Summable f ↔ ∀ n : Fin 3, Summable fun i => f i n :=
  Pi.summable (f := fun i n => f i n)

theorem tsum_apply {ι : Type} {f : ι → T3} (hf : Summable f) (n : Fin 3) : (∑' i, f i) n = ∑' i, f i n :=
  _root_.tsum_apply hf

/-- `coefProd` is the coefficient of the product in `T3`. -/
theorem coefProd_eq_prod : ∀ {m : ℕ} (fs : Fin m → Fin 3 → ℝ) (n : Fin 3),
    coefProd fs n = (∏ i, (mk (fs i) : T3)) n
  | 0, fs, n => by
      rw [show fs = ![] from Subsingleton.elim _ _, YMFlow.Lib.Series.coefProd_nil]
      fin_cases n <;> simp
  | m + 1, fs, n => by
      rw [show fs = Fin.cons (fs 0) (Fin.tail fs) from (Fin.cons_self_tail fs).symm, YMFlow.Lib.Series.coefProd_cons,
        Fin.prod_univ_succ, mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · have ih := coefProd_eq_prod (Fin.tail fs) ⟨n - k, by omega⟩
        exact congrArg (fun x => fs 0 k * x) ih
      · rfl

theorem coefProd_two (f g : Fin 3 → ℝ) (n : Fin 3) : coefProd ![f, g] n = (mk f * mk g) n := by
  rw [coefProd_eq_prod, Fin.prod_univ_two]
  rfl

end YMFlow.Lib.Ward.T3

namespace YMFlow.Lib.Ward

open Filter Topology
open YMFlow

/-- The `ℓ¹` norm of the coefficients. -/
def n3 (a : T3) : ℝ := |a 0| + |a 1| + |a 2|

theorem n3_nonneg (a : T3) : 0 ≤ n3 a := by unfold n3; positivity

theorem abs_le_n3 (a : T3) (n : Fin 3) : |a n| ≤ n3 a := by
  have h0 := abs_nonneg (a 0); have h1 := abs_nonneg (a 1); have h2 := abs_nonneg (a 2)
  unfold n3
  fin_cases n
  · show |a 0| ≤ _; linarith
  · show |a 1| ≤ _; linarith
  · show |a 2| ≤ _; linarith

theorem n3_zero : n3 0 = 0 := by simp [n3]

theorem n3_neg (a : T3) : n3 (-a) = n3 a := by simp [n3]

theorem n3_add_le (a b : T3) : n3 (a + b) ≤ n3 a + n3 b := by
  unfold n3
  have h0 := abs_add_le (a 0) (b 0); have h1 := abs_add_le (a 1) (b 1); have h2 := abs_add_le (a 2) (b 2)
  simp only [T3.add_apply]; linarith

theorem n3_sub_le (a b : T3) : n3 (a - b) ≤ n3 a + n3 b := by
  rw [sub_eq_add_neg, ← n3_neg b]; exact n3_add_le _ _

theorem n3_smul (r : ℝ) (a : T3) : n3 (r • a) = |r| * n3 a := by
  unfold n3; simp only [T3.smul_apply, abs_mul]; ring

theorem n3_mul_le (a b : T3) : n3 (a * b) ≤ n3 a * n3 b := by
  unfold n3
  rw [T3.mul_apply0, T3.mul_apply1, T3.mul_apply2]
  have h0 : |a 0 * b 0| = |a 0| * |b 0| := abs_mul _ _
  have h1 : |a 0 * b 1 + a 1 * b 0| ≤ |a 0| * |b 1| + |a 1| * |b 0| := by
    rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
  have h2 : |a 0 * b 2 + a 1 * b 1 + a 2 * b 0| ≤ |a 0| * |b 2| + |a 1| * |b 1| + |a 2| * |b 0| := by
    rw [← abs_mul, ← abs_mul, ← abs_mul]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have a0 := abs_nonneg (a 0); have a1 := abs_nonneg (a 1); have a2 := abs_nonneg (a 2)
  have b0 := abs_nonneg (b 0); have b1 := abs_nonneg (b 1); have b2 := abs_nonneg (b 2)
  have p1 := mul_nonneg a1 b2; have p2 := mul_nonneg a2 b1; have p3 := mul_nonneg a2 b2
  rw [h0]
  nlinarith

theorem n3_sum_le {ι : Type*} (s : Finset ι) (f : ι → T3) : n3 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, n3 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [n3_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (n3_add_le _ _).trans (add_le_add le_rfl ih)

instance  instContinuousConstSMulRealT3 : ContinuousConstSMul ℝ T3 := inferInstanceAs (ContinuousConstSMul ℝ (Fin 3 → ℝ))

instance  instRegularSpaceT3 : RegularSpace T3 := inferInstanceAs (RegularSpace (Fin 3 → ℝ))

/-- Absolute summability in `T3`. -/
def Sm {ι : Type} (f : ι → T3) : Prop := Summable fun i => n3 (f i)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.Sm

open Filter Topology
open YMFlow
variable {ι κ : Type}

theorem abs {f : ι → T3} (h : Sm f) (n : Fin 3) : Summable fun i => |f i n| :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => abs_le_n3 (f i) n) h

theorem of_abs {f : ι → T3} (h : ∀ n : Fin 3, Summable fun i => |f i n|) : Sm f :=
  ((h 0).add (h 1)).add (h 2)

theorem summable {f : ι → T3} (h : Sm f) : Summable f :=
  T3.summable_iff.2 fun n => (h.abs n).of_abs

theorem of_le {f : ι → T3} {g : ι → ℝ} (hg : Summable g) (h : ∀ i, n3 (f i) ≤ g i) : Sm f :=
  Summable.of_nonneg_of_le (fun _ => n3_nonneg _) h hg

theorem add {f g : ι → T3} (hf : Sm f) (hg : Sm g) : Sm fun i => f i + g i :=
  Sm.of_le (Summable.add hf hg) fun _ => n3_add_le _ _

theorem neg {f : ι → T3} (hf : Sm f) : Sm fun i => -f i := by
  unfold Sm at *; simpa only [n3_neg] using hf

theorem sub {f g : ι → T3} (hf : Sm f) (hg : Sm g) : Sm fun i => f i - g i :=
  Sm.of_le (Summable.add hf hg) fun _ => n3_sub_le _ _

theorem smul {f : ι → T3} (hf : Sm f) (r : ℝ) : Sm fun i => r • f i := by
  unfold Sm at *; simpa only [n3_smul] using hf.mul_left |r|

theorem mul_left {f : ι → T3} (hf : Sm f) (a : T3) : Sm fun i => a * f i :=
  Sm.of_le (Summable.mul_left (n3 a) hf) fun _ => n3_mul_le _ _

theorem comp_inj {f : ι → T3} (hf : Sm f) {g : κ → ι} (hg : Function.Injective g) : Sm fun k => f (g k) :=
  Summable.comp_injective hf hg

theorem finset_sum {α : Type*} (s : Finset α) {f : α → ι → T3} (hf : ∀ a ∈ s, Sm (f a)) :
    Sm fun i => ∑ a ∈ s, f a i :=
  Sm.of_le (summable_sum hf) fun _ => n3_sum_le _ _

end YMFlow.Lib.Ward.Sm

namespace YMFlow.Lib.Ward

open Filter Topology
open YMFlow
variable {ι κ : Type}

theorem n3_tsum_le {f : ι → T3} (h : Sm f) : n3 (∑' i, f i) ≤ ∑' i, n3 (f i) := by
  have hn : ∀ n : Fin 3, |(∑' i, f i) n| ≤ ∑' i, |f i n| := fun n => by
    rw [T3.tsum_apply h.summable]
    have := norm_tsum_le_tsum_norm (f := fun i => f i n) (by simpa only [Real.norm_eq_abs] using h.abs n)
    simpa only [Real.norm_eq_abs] using this
  have e : ∑' i, n3 (f i) = ∑' i, |f i 0| + ∑' i, |f i 1| + ∑' i, |f i 2| := by
    unfold n3
    rw [((h.abs 0).add (h.abs 1)).tsum_add (h.abs 2), (h.abs 0).tsum_add (h.abs 1)]
  rw [e]
  exact add_le_add (add_le_add (hn 0) (hn 1)) (hn 2)

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.Sm

open Filter Topology
open YMFlow
variable {ι κ : Type}

theorem fst {f : ι × κ → T3} (h : Sm f) (i : ι) : Sm fun k => f (i, k) :=
  h.comp_inj fun _ _ e => (Prod.mk.inj e).2

theorem snd {f : ι × κ → T3} (h : Sm f) (k : κ) : Sm fun i => f (i, k) :=
  h.comp_inj (g := fun i => (i, k)) fun _ _ e => (Prod.mk.inj e).1

/-- The iterated sums of an absolutely summable double family are absolutely summable. -/
theorem iter {f : ι × κ → T3} (h : Sm f) : Sm fun i => ∑' k, f (i, k) :=
  Sm.of_le (Summable.prod h) fun i => n3_tsum_le (h.fst i)

theorem tsum_prod {f : ι × κ → T3} (h : Sm f) : ∑' p, f p = ∑' i, ∑' k, f (i, k) :=
  h.summable.tsum_prod' fun i => (h.fst i).summable

theorem swap {f : ι × κ → T3} (h : Sm f) : Sm fun p : κ × ι => f (p.2, p.1) :=
  h.comp_inj (g := fun p : κ × ι => (p.2, p.1)) fun p q e => by
    have := Prod.mk.inj e; exact Prod.ext this.2 this.1

theorem tsum_comm {f : ι × κ → T3} (h : Sm f) : ∑' i, ∑' k, f (i, k) = ∑' k, ∑' i, f (i, k) := by
  rw [← h.tsum_prod, ← h.swap.tsum_prod (f := fun p : κ × ι => f (p.2, p.1)), ← (Equiv.prodComm κ ι).tsum_eq]
  rfl

theorem iter' {f : ι × κ → T3} (h : Sm f) : Sm fun k => ∑' i, f (i, k) := h.swap.iter

end YMFlow.Lib.Ward.Sm

namespace YMFlow.Lib.Ward

open Filter Topology
open YMFlow

/-- A weight on the labels. -/
structure IsWt {ι : Type} (w : ι → ℝ) : Prop where
  one_le : ∀ i, 1 ≤ w i
  summ : Summable fun i => (w i ^ 6)⁻¹

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.IsWt

open Filter Topology
open YMFlow
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ}

theorem pos (h : IsWt w) (i : ι) : 0 < w i := lt_of_lt_of_le one_pos (h.one_le i)

theorem pow_pos (h : IsWt w) (i : ι) (k : ℕ) : 0 < w i ^ k := _root_.pow_pos (h.pos i) k

theorem one_le_pow (h : IsWt w) (i : ι) (k : ℕ) : 1 ≤ w i ^ k := one_le_pow₀ (h.one_le i)

theorem pow_le (h : IsWt w) (i : ι) {k l : ℕ} (hkl : k ≤ l) : w i ^ k ≤ w i ^ l :=
  pow_le_pow_right₀ (h.one_le i) hkl

theorem prod (h : IsWt w) (h' : IsWt v) : IsWt fun p : ι × κ => w p.1 * v p.2 where
  one_le p := by
    have := h.one_le p.1; have := h'.one_le p.2; nlinarith
  summ := by
    refine (h.summ.mul_of_nonneg h'.summ (fun i => (inv_pos.2 (h.pow_pos i 6)).le)
      fun i => (inv_pos.2 (h'.pow_pos i 6)).le).congr fun p => ?_
    rw [mul_pow, mul_inv]

/-- The constant `Σ w⁻⁶`. -/
def Z (w : ι → ℝ) : ℝ := ∑' i, (w i ^ 6)⁻¹

theorem Z_nonneg (h : IsWt w) : 0 ≤ Z w := tsum_nonneg fun i => (inv_pos.2 (h.pow_pos i 6)).le

theorem summable_of (h : IsWt w) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {C : ℝ} (hC : ∀ i, f i * w i ^ 6 ≤ C) :
    Summable f ∧ ∑' i, f i ≤ C * Z w := by
  have hle : ∀ i, f i ≤ C * (w i ^ 6)⁻¹ := fun i => by
    rw [← div_eq_mul_inv, le_div_iff₀ (h.pow_pos i 6)]; exact hC i
  have hs : Summable f := Summable.of_nonneg_of_le hf hle (h.summ.mul_left C)
  refine ⟨hs, ?_⟩
  rw [Z, ← tsum_mul_left]
  exact hs.tsum_le_tsum hle (h.summ.mul_left C)

theorem sm_of (h : IsWt w) {f : ι → T3} {C : ℝ} (hC : ∀ i, n3 (f i) * w i ^ 6 ≤ C) :
    Sm f ∧ n3 (∑' i, f i) ≤ C * Z w := by
  obtain ⟨h1, h2⟩ := h.summable_of (fun i => n3_nonneg (f i)) hC
  exact ⟨h1, (n3_tsum_le h1).trans h2⟩

end YMFlow.Lib.Ward.IsWt

namespace YMFlow.Lib.Ward

open Filter Topology
open YMFlow
variable {α β γ : Type}

/-- Decay faster than every power. -/
def Vd (w : α → ℝ) (u : α → T3) : Prop := ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, n3 (u a) * w a ^ K ≤ C

/-- Polynomial growth. -/
def Vg (w : α → ℝ) (u : α → T3) : Prop := ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, n3 (u a) ≤ C * w a ^ K

/-- Decay faster than every power in both labels. -/
def DD (w : α → ℝ) (v : β → ℝ) (A : α → β → T3) : Prop :=
  ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a b, n3 (A a b) * (w a ^ K * v b ^ K) ≤ C

/-- Polynomial growth. -/
def GG (w : α → ℝ) (v : β → ℝ) (A : α → β → T3) : Prop :=
  ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a b, n3 (A a b) ≤ C * (w a ^ K * v b ^ K)

/-- Polynomial growth in the first label, decay faster than every power in the second. -/
def GD (w : α → ℝ) (v : β → ℝ) (A : α → β → T3) : Prop :=
  ∀ K : ℕ, ∃ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a b, n3 (A a b) * v b ^ K ≤ C * w a ^ m

/-- Local matrices. -/
def LL (w : α → ℝ) (v : β → ℝ) (A : α → β → T3) : Prop := GD w v A ∧ GD v w fun b a => A a b

/-- The transpose. -/
def tp (A : α → β → T3) : β → α → T3 := fun b a => A a b

/-- The product. -/
def mm (A : α → β → T3) (B : β → γ → T3) : α → γ → T3 := fun a c => ∑' b, A a b * B b c

/-- The trace. -/
def tr (A : α → α → T3) : T3 := ∑' a, A a a

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.Vd

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem vg {u : α → T3} (h : Vd w u) : Vg w u := by
  obtain ⟨C, hC, h1⟩ := h 0
  refine ⟨0, C, hC, fun a => ?_⟩
  have := h1 a; simpa using this

end YMFlow.Lib.Ward.Vd

namespace YMFlow.Lib.Ward.DD

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem gd (hw : IsWt w) {A : α → β → T3} (h : DD w v A) : GD w v A := fun K => by
  obtain ⟨C, hC, h1⟩ := h K
  refine ⟨0, C, hC, fun a b => ?_⟩
  by_cases hv : 0 ≤ n3 (A a b) * v b ^ K
  · have h2 := hw.one_le_pow a K
    calc n3 (A a b) * v b ^ K ≤ n3 (A a b) * v b ^ K * w a ^ K := le_mul_of_one_le_right hv h2
      _ = n3 (A a b) * (w a ^ K * v b ^ K) := by ring
      _ ≤ C := h1 a b
      _ = C * w a ^ 0 := by ring
  · rw [pow_zero, mul_one]; exact (not_le.1 hv).le.trans hC

theorem tp {A : α → β → T3} (h : DD w v A) : DD v w (YMFlow.Lib.Ward.tp A) := fun K => by
  obtain ⟨C, hC, h1⟩ := h K
  exact ⟨C, hC, fun b a => by rw [mul_comm (v b ^ K)]; exact h1 a b⟩

end YMFlow.Lib.Ward.DD

namespace YMFlow.Lib.Ward.GG

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem tp {A : α → β → T3} (h : GG w v A) : GG v w (YMFlow.Lib.Ward.tp A) := by
  obtain ⟨K, C, hC, h1⟩ := h
  exact ⟨K, C, hC, fun b a => by rw [mul_comm (v b ^ K)]; exact h1 a b⟩

end YMFlow.Lib.Ward.GG

namespace YMFlow.Lib.Ward.LL

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem tp {A : α → β → T3} (h : LL w v A) : LL v w (YMFlow.Lib.Ward.tp A) := ⟨h.2, h.1⟩

end YMFlow.Lib.Ward.LL

namespace YMFlow.Lib.Ward.DD

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem ll (hw : IsWt w) (hv : IsWt v) {A : α → β → T3} (h : DD w v A) : LL w v A := ⟨h.gd hw, h.tp.gd hv⟩

end YMFlow.Lib.Ward.DD

namespace YMFlow.Lib.Ward.GD

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem gg (hv : IsWt v) (hw : IsWt w) {A : α → β → T3} (h : GD w v A) : GG w v A := by
  obtain ⟨m, C, hC, h1⟩ := h 0
  refine ⟨m, C, hC, fun a b => ?_⟩
  have h2 := h1 a b
  rw [pow_zero, mul_one] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact le_mul_of_one_le_right (hw.pow_pos a m).le (hv.one_le_pow b m)

end YMFlow.Lib.Ward.GD

namespace YMFlow.Lib.Ward.LL

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem gg (hw : IsWt w) (hv : IsWt v) {A : α → β → T3} (h : LL w v A) : GG w v A := h.1.gg hv hw

end YMFlow.Lib.Ward.LL

namespace YMFlow.Lib.Ward.DD

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem gg (hw : IsWt w) (hv : IsWt v) {A : α → β → T3} (h : DD w v A) : GG w v A := (h.gd hw).gg hv hw

end YMFlow.Lib.Ward.DD

namespace YMFlow.Lib.Ward.GD

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem row {A : α → β → T3} (hw : IsWt w) (h : GD w v A) (a : α) : Vd v (A a) := fun K => by
  obtain ⟨m, C, hC, h1⟩ := h K
  exact ⟨C * w a ^ m, mul_nonneg hC (hw.pow_pos a m).le, fun b => h1 a b⟩

end YMFlow.Lib.Ward.GD

namespace YMFlow.Lib.Ward.GG

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem row {A : α → β → T3} (hw : IsWt w) (h : GG w v A) (a : α) : Vg v (A a) := by
  obtain ⟨K, C, hC, h1⟩ := h
  exact ⟨K, C * w a ^ K, mul_nonneg hC (hw.pow_pos a K).le, fun b => (h1 a b).trans_eq (by ring)⟩

theorem col {A : α → β → T3} (hv : IsWt v) (h : GG w v A) (b : β) : Vg w (fun a => A a b) := h.tp.row hv b

end YMFlow.Lib.Ward.GG

namespace YMFlow.Lib.Ward.DD

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem row {A : α → β → T3} (hw : IsWt w) (h : DD w v A) (a : α) : Vd v (A a) := (h.gd hw).row hw a

theorem col {A : α → β → T3} (hv : IsWt v) (h : DD w v A) (b : β) : Vd w (fun a => A a b) := h.tp.row hv b

end YMFlow.Lib.Ward.DD

namespace YMFlow.Lib.Ward.LL

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem row {A : α → β → T3} (hw : IsWt w) (h : LL w v A) (a : α) : Vd v (A a) := h.1.row hw a

theorem col {A : α → β → T3} (hv : IsWt v) (h : LL w v A) (b : β) : Vd w (fun a => A a b) := h.2.row hv b

end YMFlow.Lib.Ward.LL

namespace YMFlow.Lib.Ward.GD

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem add {A B : α → β → T3} (hw : IsWt w) (hv : IsWt v) (hA : GD w v A) (hB : GD w v B) :
    GD w v fun a b => A a b + B a b := fun K => by
  obtain ⟨m, C, hC, h1⟩ := hA K
  obtain ⟨m', C', hC', h1'⟩ := hB K
  refine ⟨m + m', C + C', add_nonneg hC hC', fun a b => ?_⟩
  have hv0 := (hv.pow_pos b K).le
  have e1 : C * w a ^ m ≤ C * w a ^ (m + m') := mul_le_mul_of_nonneg_left (hw.pow_le a (by omega)) hC
  have e2 : C' * w a ^ m' ≤ C' * w a ^ (m + m') := mul_le_mul_of_nonneg_left (hw.pow_le a (by omega)) hC'
  have := mul_le_mul_of_nonneg_right (n3_add_le (A a b) (B a b)) hv0
  have h3 := h1 a b; have h4 := h1' a b
  rw [add_mul] at this ⊢
  linarith

theorem smul {A : α → β → T3} (r : ℝ) (hA : GD w v A) : GD w v fun a b => r • A a b := fun K => by
  obtain ⟨m, C, hC, h1⟩ := hA K
  refine ⟨m, |r| * C, mul_nonneg (abs_nonneg r) hC, fun a b => ?_⟩
  rw [n3_smul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 a b) (abs_nonneg r)

end YMFlow.Lib.Ward.GD

namespace YMFlow.Lib.Ward.LL

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem add {A B : α → β → T3} (hw : IsWt w) (hv : IsWt v) (hA : LL w v A) (hB : LL w v B) :
    LL w v fun a b => A a b + B a b := ⟨hA.1.add hw hv hB.1, hA.2.add hv hw hB.2⟩

theorem smul {A : α → β → T3} (r : ℝ) (hA : LL w v A) : LL w v fun a b => r • A a b :=
  ⟨hA.1.smul r, hA.2.smul r⟩

end YMFlow.Lib.Ward.LL

namespace YMFlow.Lib.Ward.DD

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem add {A B : α → β → T3} (hw : IsWt w) (hv : IsWt v) (hA : DD w v A) (hB : DD w v B) :
    DD w v fun a b => A a b + B a b := fun K => by
  obtain ⟨C, hC, h1⟩ := hA K
  obtain ⟨C', hC', h1'⟩ := hB K
  refine ⟨C + C', add_nonneg hC hC', fun a b => ?_⟩
  have := mul_le_mul_of_nonneg_right (n3_add_le (A a b) (B a b))
    (mul_pos (hw.pow_pos a K) (hv.pow_pos b K)).le
  have h3 := h1 a b; have h4 := h1' a b
  rw [add_mul] at this
  linarith

theorem smul {A : α → β → T3} (r : ℝ) (hA : DD w v A) : DD w v fun a b => r • A a b := fun K => by
  obtain ⟨C, hC, h1⟩ := hA K
  refine ⟨|r| * C, mul_nonneg (abs_nonneg r) hC, fun a b => ?_⟩
  rw [n3_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 a b) (abs_nonneg r)

theorem mul {A : α → β → T3} (c : T3) (hw : IsWt w) (hv : IsWt v) (hA : DD w v A) :
    DD w v fun a b => c * A a b := fun K => by
  obtain ⟨C, hC, h1⟩ := hA K
  refine ⟨n3 c * C, mul_nonneg (n3_nonneg c) hC, fun a b => ?_⟩
  have h0 := mul_pos (hw.pow_pos a K) (hv.pow_pos b K)
  calc n3 (c * A a b) * (w a ^ K * v b ^ K) ≤ n3 c * n3 (A a b) * (w a ^ K * v b ^ K) :=
        mul_le_mul_of_nonneg_right (n3_mul_le _ _) h0.le
    _ = n3 c * (n3 (A a b) * (w a ^ K * v b ^ K)) := by ring
    _ ≤ n3 c * C := mul_le_mul_of_nonneg_left (h1 a b) (n3_nonneg c)

theorem zero : DD w v fun _ _ => 0 := fun _ => ⟨0, le_rfl, fun a b => by simp [n3_zero]⟩

theorem sum {ι : Type*} (hw : IsWt w) (hv : IsWt v) (s : Finset ι) {A : ι → α → β → T3}
    (h : ∀ i ∈ s, DD w v (A i)) : DD w v fun a b => ∑ i ∈ s, A i a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DD.zero
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add hw hv (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end YMFlow.Lib.Ward.DD

namespace YMFlow.Lib.Ward.GG

open Filter Topology
open YMFlow
variable {α β γ : Type}
variable {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ}

theorem add {A B : α → β → T3} (hw : IsWt w) (hv : IsWt v) (hA : GG w v A) (hB : GG w v B) :
    GG w v fun a b => A a b + B a b := by
  obtain ⟨K, C, hC, h1⟩ := hA
  obtain ⟨K', C', hC', h1'⟩ := hB
  refine ⟨K + K', C + C', add_nonneg hC hC', fun a b => ?_⟩
  have e1 : w a ^ K * v b ^ K ≤ w a ^ (K + K') * v b ^ (K + K') :=
    mul_le_mul (hw.pow_le a (by omega)) (hv.pow_le b (by omega)) (hv.pow_pos b _).le (hw.pow_pos a _).le
  have e2 : w a ^ K' * v b ^ K' ≤ w a ^ (K + K') * v b ^ (K + K') :=
    mul_le_mul (hw.pow_le a (by omega)) (hv.pow_le b (by omega)) (hv.pow_pos b _).le (hw.pow_pos a _).le
  have h3 := (h1 a b).trans (mul_le_mul_of_nonneg_left e1 hC)
  have h4 := (h1' a b).trans (mul_le_mul_of_nonneg_left e2 hC')
  have := n3_add_le (A a b) (B a b)
  rw [add_mul]; linarith

theorem smul {A : α → β → T3} (r : ℝ) (hA : GG w v A) : GG w v fun a b => r • A a b := by
  obtain ⟨K, C, hC, h1⟩ := hA
  refine ⟨K, |r| * C, mul_nonneg (abs_nonneg r) hC, fun a b => ?_⟩
  rw [n3_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 a b) (abs_nonneg r)

end YMFlow.Lib.Ward.GG

namespace YMFlow.Lib.Ward

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

theorem n3_mul3_le (a b : T3) {x : ℝ} (hx : 0 ≤ x) : n3 (a * b) * x ≤ n3 a * n3 b * x :=
  mul_le_mul_of_nonneg_right (n3_mul_le a b) hx

/-- Pairing of a decaying and a growing vector. -/
theorem sm_vd_vg (hw : IsWt w) {u u' : α → T3} (h : Vd w u) (h' : Vg w u') : Sm fun a => u a * u' a := by
  obtain ⟨K, C, hC, h1⟩ := h'
  obtain ⟨C', hC', h2⟩ := h (K + 6)
  refine (hw.sm_of (C := C' * C) fun a => ?_).1
  have p6 := (hw.pow_pos a 6).le
  calc n3 (u a * u' a) * w a ^ 6 ≤ n3 (u a) * n3 (u' a) * w a ^ 6 := n3_mul3_le _ _ p6
    _ ≤ n3 (u a) * (C * w a ^ K) * w a ^ 6 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1 a) (n3_nonneg _)) p6
    _ = n3 (u a) * w a ^ (K + 6) * C := by ring
    _ ≤ C' * C := mul_le_mul_of_nonneg_right (h2 a) hC

theorem sm_vg_vd (hw : IsWt w) {u u' : α → T3} (h : Vg w u) (h' : Vd w u') : Sm fun a => u a * u' a := by
  simpa only [mul_comm] using sm_vd_vg hw h' h

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.GG

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

/-- `GG · LL` grows polynomially. -/
theorem mm_ll (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {A : α → β → T3} {B : β → γ → T3}
    (hA : GG w v A) (hB : LL v z B) : GG w z (mm A B) := by
  obtain ⟨K, C, hC, h1⟩ := hA
  obtain ⟨m, C', hC', h2⟩ := hB.2 (K + 6)
  refine ⟨K + m, C * C' * IsWt.Z v, mul_nonneg (mul_nonneg hC hC') hv.Z_nonneg, fun a c => ?_⟩
  refine ((hv.sm_of (C := C * C' * (w a ^ K * z c ^ m)) fun b => ?_).2).trans ?_
  · have p6 := (hv.pow_pos b 6).le
    calc n3 (A a b * B b c) * v b ^ 6 ≤ n3 (A a b) * n3 (B b c) * v b ^ 6 := n3_mul3_le _ _ p6
      _ ≤ C * (w a ^ K * v b ^ K) * n3 (B b c) * v b ^ 6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1 a b) (n3_nonneg _)) p6
      _ = C * w a ^ K * (n3 (B b c) * v b ^ (K + 6)) := by ring
      _ ≤ C * w a ^ K * (C' * z c ^ m) :=
          mul_le_mul_of_nonneg_left (h2 c b) (mul_nonneg hC (hw.pow_pos a K).le)
      _ = C * C' * (w a ^ K * z c ^ m) := by ring
  · have e : w a ^ K * z c ^ m ≤ w a ^ (K + m) * z c ^ (K + m) :=
      mul_le_mul (hw.pow_le a (by omega)) (hz.pow_le c (by omega)) (hz.pow_pos c _).le (hw.pow_pos a _).le
    calc C * C' * (w a ^ K * z c ^ m) * IsWt.Z v = C * C' * IsWt.Z v * (w a ^ K * z c ^ m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e (mul_nonneg (mul_nonneg hC hC') hv.Z_nonneg)

end YMFlow.Lib.Ward.GG

namespace YMFlow.Lib.Ward

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

theorem tp_mm (A : α → β → T3) (B : β → γ → T3) : tp (mm A B) = mm (tp B) (tp A) := by
  funext c a; unfold tp mm; simp only [mul_comm]

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.LL

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

theorem mm_gg (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {A : α → β → T3} {B : β → γ → T3}
    (hA : LL w v A) (hB : GG v z B) : GG w z (mm A B) := by
  have := (GG.mm_ll hz hv hw hB.tp hA.tp).tp
  rwa [← tp_mm] at this

end YMFlow.Lib.Ward.LL

namespace YMFlow.Lib.Ward.GG

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

/-- `GG · GD` is `GD`. -/
theorem mm_dd (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {A : α → β → T3} {B : β → γ → T3}
    (hA : GG w v A) (hB : DD v z B) : GD w z (mm A B) := fun Q => by
  obtain ⟨K, C, hC, h1⟩ := hA
  obtain ⟨C', hC', h2⟩ := hB (Q + K + 6)
  refine ⟨K, C * C' * IsWt.Z v, mul_nonneg (mul_nonneg hC hC') hv.Z_nonneg, fun a c => ?_⟩
  have hzQ := hz.pow_pos c Q
  rw [← le_div_iff₀ hzQ]
  refine ((hv.sm_of (C := C * C' * w a ^ K / z c ^ Q) fun b => ?_).2).trans (le_of_eq (by ring))
  rw [le_div_iff₀ hzQ]
  have p6 := (hv.pow_pos b 6).le
  have hA0 := mul_nonneg hC (hw.pow_pos a K).le
  calc n3 (A a b * B b c) * v b ^ 6 * z c ^ Q ≤ n3 (A a b) * n3 (B b c) * v b ^ 6 * z c ^ Q :=
        mul_le_mul_of_nonneg_right (n3_mul3_le _ _ p6) hzQ.le
    _ ≤ C * (w a ^ K * v b ^ K) * n3 (B b c) * v b ^ 6 * z c ^ Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1 a b)
          (n3_nonneg _)) p6) hzQ.le
    _ = C * w a ^ K * (n3 (B b c) * (v b ^ (K + 6) * z c ^ Q)) := by ring
    _ ≤ C * w a ^ K * (n3 (B b c) * (v b ^ (Q + K + 6) * z c ^ (Q + K + 6))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul (hv.pow_le b (by omega))
          (hz.pow_le c (by omega)) hzQ.le (hv.pow_pos b _).le) (n3_nonneg _)) hA0
    _ ≤ C * w a ^ K * C' := mul_le_mul_of_nonneg_left (h2 b c) hA0
    _ = C * C' * w a ^ K := by ring

end YMFlow.Lib.Ward.GG

namespace YMFlow.Lib.Ward.DD

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

/-- `DD · GD` is `DD`. -/
theorem mm_gd (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {A : α → β → T3} {B : β → γ → T3}
    (hA : DD w v A) (hB : GD v z B) : DD w z (mm A B) := fun Q => by
  obtain ⟨m, C, hC, h1⟩ := hB Q
  obtain ⟨C', hC', h2⟩ := hA (Q + m + 6)
  refine ⟨C * C' * IsWt.Z v, mul_nonneg (mul_nonneg hC hC') hv.Z_nonneg, fun a c => ?_⟩
  have hzQ := hz.pow_pos c Q
  have hwQ := hw.pow_pos a Q
  rw [← le_div_iff₀ (mul_pos hwQ hzQ)]
  refine ((hv.sm_of (C := C * C' / (w a ^ Q * z c ^ Q)) fun b => ?_).2).trans (le_of_eq (by ring))
  rw [le_div_iff₀ (mul_pos hwQ hzQ)]
  have p6 := (hv.pow_pos b 6).le
  calc n3 (A a b * B b c) * v b ^ 6 * (w a ^ Q * z c ^ Q)
      ≤ n3 (A a b) * n3 (B b c) * v b ^ 6 * (w a ^ Q * z c ^ Q) :=
        mul_le_mul_of_nonneg_right (n3_mul3_le _ _ p6) (mul_pos hwQ hzQ).le
    _ = n3 (A a b) * w a ^ Q * v b ^ 6 * (n3 (B b c) * z c ^ Q) := by ring
    _ ≤ n3 (A a b) * w a ^ Q * v b ^ 6 * (C * v b ^ m) :=
        mul_le_mul_of_nonneg_left (h1 b c) (mul_nonneg (mul_nonneg (n3_nonneg _) hwQ.le) p6)
    _ = n3 (A a b) * (w a ^ Q * v b ^ (m + 6)) * C := by ring
    _ ≤ n3 (A a b) * (w a ^ (Q + m + 6) * v b ^ (Q + m + 6)) * C :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul (hw.pow_le a (by omega))
          (hv.pow_le b (by omega)) (hv.pow_pos b _).le (hw.pow_pos a _).le) (n3_nonneg _)) hC
    _ ≤ C' * C := mul_le_mul_of_nonneg_right (h2 a b) hC
    _ = C * C' := by ring

theorem mm_ll (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {A : α → β → T3} {B : β → γ → T3}
    (hA : DD w v A) (hB : LL v z B) : DD w z (mm A B) := hA.mm_gd hw hv hz hB.1

theorem mm_dd (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {A : α → β → T3} {B : β → γ → T3}
    (hA : DD w v A) (hB : DD v z B) : DD w z (mm A B) := hA.mm_gd hw hv hz (hB.gd hv)

end YMFlow.Lib.Ward.DD

namespace YMFlow.Lib.Ward.LL

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

theorem mm_dd (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {A : α → β → T3} {B : β → γ → T3}
    (hA : LL w v A) (hB : DD v z B) : DD w z (mm A B) := by
  have := (hB.tp.mm_ll hz hv hw hA.tp).tp
  rwa [← tp_mm] at this

end YMFlow.Lib.Ward.LL

namespace YMFlow.Lib.Ward.GD

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

/-- `GD · GD` is `GD`. -/
theorem mm_gd (hv : IsWt v) (hz : IsWt z) {A : α → β → T3} {B : β → γ → T3}
    (hA : GD w v A) (hB : GD v z B) : GD w z (mm A B) := fun Q => by
  obtain ⟨m, C, hC, h1⟩ := hB Q
  obtain ⟨m', C', hC', h2⟩ := hA (m + 6)
  refine ⟨m', C * C' * IsWt.Z v, mul_nonneg (mul_nonneg hC hC') hv.Z_nonneg, fun a c => ?_⟩
  have hzQ := hz.pow_pos c Q
  rw [← le_div_iff₀ hzQ]
  refine ((hv.sm_of (C := C * C' * w a ^ m' / z c ^ Q) fun b => ?_).2).trans (le_of_eq (by ring))
  rw [le_div_iff₀ hzQ]
  have p6 := (hv.pow_pos b 6).le
  calc n3 (A a b * B b c) * v b ^ 6 * z c ^ Q ≤ n3 (A a b) * n3 (B b c) * v b ^ 6 * z c ^ Q :=
        mul_le_mul_of_nonneg_right (n3_mul3_le _ _ p6) hzQ.le
    _ = n3 (A a b) * v b ^ 6 * (n3 (B b c) * z c ^ Q) := by ring
    _ ≤ n3 (A a b) * v b ^ 6 * (C * v b ^ m) :=
        mul_le_mul_of_nonneg_left (h1 b c) (mul_nonneg (n3_nonneg _) p6)
    _ = n3 (A a b) * v b ^ (m + 6) * C := by ring
    _ ≤ C' * w a ^ m' * C := mul_le_mul_of_nonneg_right (h2 a b) hC
    _ = C * C' * w a ^ m' := by ring

end YMFlow.Lib.Ward.GD

namespace YMFlow.Lib.Ward.LL

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

theorem mm_ll (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) {A : α → β → T3} {B : β → γ → T3}
    (hA : LL w v A) (hB : LL v z B) : LL w z (mm A B) := by
  refine ⟨hA.1.mm_gd hv hz hB.1, ?_⟩
  have := hB.2.mm_gd hv hw hA.2
  have e : mm (fun b a => B a b) (fun b a => A a b) = fun c a => mm A B a c := by
    funext c a; unfold mm; simp only [mul_comm]
  rwa [e] at this

end YMFlow.Lib.Ward.LL

namespace YMFlow.Lib.Ward.DD

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

/-- `DD · GG · DD` is `DD`. -/
theorem sandwich (hw : IsWt w) (hv : IsWt v) (hz : IsWt z) (hy : IsWt y) {A : α → β → T3} {P : β → γ → T3}
    {B : γ → δ → T3} (hA : DD w v A) (hP : GG v z P) (hB : DD z y B) : DD w y (mm A (mm P B)) :=
  hA.mm_gd hw hv hy (hP.mm_dd hv hz hy hB)

end YMFlow.Lib.Ward.DD

namespace YMFlow.Lib.Ward

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

theorem n3_mul4_le (a b c : T3) {x : ℝ} (hx : 0 ≤ x) : n3 (a * b * c) * x ≤ n3 a * n3 b * n3 c * x :=
  mul_le_mul_of_nonneg_right ((n3_mul_le _ _).trans (mul_le_mul_of_nonneg_right (n3_mul_le a b) (n3_nonneg c))) hx

/-- The data for exchanging the two sums in `u B u'`. -/
def Trip (u : β → T3) (B : β → γ → T3) (u' : γ → T3) : Prop :=
  (∀ c, Sm fun b => u b * B b c) ∧ (∀ b, Sm fun c => B b c * u' c) ∧ Sm fun p : β × γ => u p.1 * B p.1 p.2 * u' p.2

end YMFlow.Lib.Ward

namespace YMFlow.Lib.Ward.Trip

variable {α β γ δ : Type} {w : α → ℝ} {v : β → ℝ} {z : γ → ℝ} {y : δ → ℝ}

theorem assoc {u : β → T3} {B : β → γ → T3} {u' : γ → T3} (h : Trip u B u') :
    ∑' c, (∑' b, u b * B b c) * u' c = ∑' b, u b * ∑' c, B b c * u' c := by
  have e1 : ∀ c, (∑' b, u b * B b c) * u' c = ∑' b, u b * B b c * u' c := fun c =>
    ((h.1 c).summable.tsum_mul_right (u' c)).symm
  have e2 : ∀ b, u b * ∑' c, B b c * u' c = ∑' c, u b * B b c * u' c := fun b => by
    rw [← (h.2.1 b).summable.tsum_mul_left]
    exact tsum_congr fun c => (mul_assoc _ _ _).symm
  simp only [e1, e2]
  exact (Sm.tsum_comm (f := fun p : β × γ => u p.1 * B p.1 p.2 * u' p.2) h.2.2).symm

end YMFlow.Lib.Ward.Trip
