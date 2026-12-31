module

public import YMFlow.M2.Proofs.TreePolyN.Words
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor03

/-!
# TreePolyN: series of word polynomials

Sequences `ℕ → MonoidAlgebra k (Word N)` (the term of degree `m` at index `m`), their Cauchy products
`cprod`, the series `yK x` of `exp x - 1`, the series `gK xs` of `Π_a exp(x_a) - 1`, the Cauchy powers
`hpow h j` (`h^{*(j+1)}`) and the logarithm `logK h = Σ_j (-1)^j/(j+1) h^{*(j+1)}`, with the bounds of the
weighted sizes `Nw` and the values under `ev` (12:77-79, by majorants).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow Finset

variable {N : ℕ} {k : Type} [NormedRing k]
variable {φ ψ : Lib.Taylor.Slot N → ℝ}

/-- The Cauchy product of two sequences. -/
def cprod (f g : ℕ → MonoidAlgebra k (Word N)) (m : ℕ) : MonoidAlgebra k (Word N) :=
  ∑ p ∈ antidiagonal m, f p.1 * g p.2

theorem Nw_cprod_le (hφ : ∀ x, 0 ≤ φ x) (f g : ℕ → MonoidAlgebra k (Word N)) (m : ℕ) :
    Nw φ (cprod f g m) ≤ ∑ p ∈ antidiagonal m, Nw φ (f p.1) * Nw φ (g p.2) :=
  (Nw_sum_le hφ _ _).trans (sum_le_sum fun _ _ => Nw_mul_le hφ _ _)

theorem summable_norm_of_Nw (hφ : ∀ x, 0 ≤ φ x) {f : ℕ → MonoidAlgebra k (Word N)}
    (hf : Summable fun m => Nw φ (f m)) : Summable fun m => ‖Nw φ (f m)‖ :=
  hf.congr fun m => by rw [Real.norm_eq_abs, abs_of_nonneg (Nw_nonneg hφ _)]

theorem cprod_summable (hφ : ∀ x, 0 ≤ φ x) {f g : ℕ → MonoidAlgebra k (Word N)}
    (hf : Summable fun m => Nw φ (f m)) (hg : Summable fun m => Nw φ (g m)) :
    Summable (fun m => Nw φ (cprod f g m)) ∧
      ∑' m, Nw φ (cprod f g m) ≤ (∑' m, Nw φ (f m)) * ∑' m, Nw φ (g m) := by
  have hf' := summable_norm_of_Nw hφ hf
  have hg' := summable_norm_of_Nw hφ hg
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm hf' hg').of_norm
  have heq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf' hg'
  have hle := Nw_cprod_le hφ f g
  refine ⟨Summable.of_nonneg_of_le (fun _ => Nw_nonneg hφ _) hle hs, ?_⟩
  rw [heq]
  exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => Nw_nonneg hφ _) hle hs) hs

theorem cprod_hom {f g : ℕ → MonoidAlgebra k (Word N)} (hf : ∀ m, Hom m (f m))
    (hg : ∀ m, Hom m (g m)) (m : ℕ) : Hom m (cprod f g m) := by
  refine Hom.sum _ fun p hp => ?_
  rw [mem_antidiagonal] at hp
  rw [← hp]
  exact (hf p.1).mul (hg p.2)

theorem cprod_lett {S : Set (Lib.Taylor.Slot N)} {f g : ℕ → MonoidAlgebra k (Word N)} (hf : ∀ m, Lett S (f m))
    (hg : ∀ m, Lett S (g m)) (m : ℕ) : Lett S (cprod f g m) :=
  Lett.sum _ fun p _ => (hf p.1).mul (hg p.2)

theorem Nw_pow_succ_le (hφ : ∀ x, 0 ≤ φ x) (x : MonoidAlgebra k (Word N)) (n : ℕ) :
    Nw φ (x ^ (n + 1)) ≤ Nw φ x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ x, pow_succ (Nw φ x)]
    exact (Nw_mul_le hφ _ _).trans (mul_le_mul_of_nonneg_right ih (Nw_nonneg hφ x))

variable [NormedAlgebra ℝ k]

theorem summable_norm_ev (hψ : ∀ x, |ψ x| ≤ φ x) {f : ℕ → MonoidAlgebra k (Word N)}
    (hf : Summable fun m => Nw φ (f m)) : Summable fun m => ‖ev ψ (f m)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_ev_le hψ _) hf

theorem norm_tsum_ev_le [CompleteSpace k] (hψ : ∀ x, |ψ x| ≤ φ x) {f : ℕ → MonoidAlgebra k (Word N)}
    (hf : Summable fun m => Nw φ (f m)) {a : k} (ha : HasSum (fun m => ev ψ (f m)) a) :
    ‖a‖ ≤ ∑' m, Nw φ (f m) := by
  have hn := summable_norm_ev hψ hf
  have h1 : ‖a‖ ≤ ∑' m, ‖ev ψ (f m)‖ := by
    rw [← ha.tsum_eq]; exact norm_tsum_le_tsum_norm hn
  have h2 : ∑' m, ‖ev ψ (f m)‖ ≤ ∑' m, Nw φ (f m) :=
    Summable.tsum_le_tsum (fun m => norm_ev_le hψ _) hn hf
  exact h1.trans h2

theorem cprod_hasSum [CompleteSpace k] (hψ : ∀ x, |ψ x| ≤ φ x) {f g : ℕ → MonoidAlgebra k (Word N)}
    (hf : Summable fun m => Nw φ (f m)) (hg : Summable fun m => Nw φ (g m)) {a b : k}
    (ha : HasSum (fun m => ev ψ (f m)) a) (hb : HasSum (fun m => ev ψ (g m)) b) :
    HasSum (fun m => ev ψ (cprod f g m)) (a * b) := by
  have nf := summable_norm_ev hψ hf
  have ng := summable_norm_ev hψ hg
  have h1 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm nf ng
  have h2 := (summable_norm_sum_mul_antidiagonal_of_summable_norm nf ng).of_norm
  rw [ha.tsum_eq, hb.tsum_eq] at h1
  have e : (fun m => ev ψ (cprod f g m)) =
      fun m => ∑ p ∈ antidiagonal m, ev ψ (f p.1) * ev ψ (g p.2) := by
    funext m; simp [cprod, map_sum, map_mul]
  rw [e, h1]
  exact h2.hasSum

/-! ## `exp x - 1` -/

/-- The terms of `exp x - 1`. -/
def yK (x : MonoidAlgebra k (Word N)) (n : ℕ) : MonoidAlgebra k (Word N) :=
  if n = 0 then 0 else ((n.factorial : ℝ)⁻¹) • x ^ n

theorem exp_hasSum' [CompleteSpace k] (X : k) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • X ^ n) (NormedSpace.exp X) := by
  have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) X
  have e : ∀ n, (NormedSpace.expSeries ℝ k n) (fun _ => X) =
      ((n.factorial : ℝ)⁻¹) • X ^ n := fun n => NormedSpace.expSeries_apply_eq _ _
  simp only [e] at h
  exact h

theorem yK_spec (hφ : ∀ x, 0 ≤ φ x) (x : MonoidAlgebra k (Word N)) :
    Summable (fun n => Nw φ (yK x n)) ∧ ∑' n, Nw φ (yK x n) ≤ Real.exp (Nw φ x) - 1 := by
  have ht : HasSum (fun n : ℕ => Nw φ x ^ n / (n.factorial : ℝ) - if n = 0 then 1 else 0)
      (Real.exp (Nw φ x) - 1) := (Lib.SUChart.real_exp_hasSum _).sub (hasSum_ite_eq 0 1)
  have hle : ∀ n, Nw φ (yK x n) ≤ Nw φ x ^ n / (n.factorial : ℝ) - if n = 0 then 1 else 0 := by
    intro n
    rcases n with _ | n
    · simp [yK, Nw_zero]
    · simp only [yK, Nat.succ_ne_zero, if_false, sub_zero]
      refine (Nw_smul _ _).trans ?_
      rw [abs_of_nonneg (by positivity), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (Nw_pow_succ_le hφ x n) (by positivity)
  have hs := Summable.of_nonneg_of_le (fun n => Nw_nonneg hφ _) hle ht.summable
  exact ⟨hs, (Summable.tsum_le_tsum hle hs ht.summable).trans ht.tsum_eq.le⟩

theorem yK_hasSum [CompleteSpace k] (ψ : Lib.Taylor.Slot N → ℝ) (x : MonoidAlgebra k (Word N)) :
    HasSum (fun n => ev ψ (yK x n)) (NormedSpace.exp (ev ψ x) - 1) := by
  have h := (exp_hasSum' (ev ψ x)).sub (hasSum_ite_eq (0 : ℕ) (1 : k))
  have e : (fun n => ev ψ (yK x n)) =
      fun n => ((n.factorial : ℝ)⁻¹) • (ev ψ x) ^ n - if n = 0 then (1 : k) else 0 := by
    funext n
    rcases n with _ | n
    · simp [yK]
    · simp [yK, ev_smul, map_pow]
  rw [e]
  exact h

theorem yK_hom {x : MonoidAlgebra k (Word N)} (hx : Hom 1 x) (n : ℕ) : Hom n (yK x n) := by
  unfold yK
  split_ifs
  · exact Hom.zero n
  · simpa using (hx.pow n).smul _

theorem yK_lett {S : Set (Lib.Taylor.Slot N)} {x : MonoidAlgebra k (Word N)} (hx : Lett S x) (n : ℕ) :
    Lett S (yK x n) := by
  unfold yK
  split_ifs
  · exact Lett.zero S
  · exact (hx.pow n).smul _

/-! ## `Π_a exp(x_a) - 1` -/

/-- The terms of `Π_a exp(x_a) - 1` for a list of letters: `(1+y)(1+g) - 1 = y + g + yg`. -/
def gK : List (MonoidAlgebra k (Word N)) → ℕ → MonoidAlgebra k (Word N)
  | [] => fun _ => 0
  | x :: xs => fun m => yK x m + gK xs m + cprod (yK x) (gK xs) m

theorem gK_cons (x : MonoidAlgebra k (Word N)) (xs : List (MonoidAlgebra k (Word N))) (m : ℕ) :
    gK (x :: xs) m = yK x m + gK xs m + cprod (yK x) (gK xs) m := by
  simp only [gK]

theorem gK_spec [CompleteSpace k] (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, |ψ x| ≤ φ x)
    (xs : List (MonoidAlgebra k (Word N))) :
    Summable (fun m => Nw φ (gK xs m)) ∧
      ∑' m, Nw φ (gK xs m) ≤ Real.exp ((xs.map (Nw φ)).sum) - 1 ∧
      HasSum (fun m => ev ψ (gK xs m)) ((xs.map fun x => NormedSpace.exp (ev ψ x)).prod - 1) := by
  induction xs with
  | nil => simp [gK, Nw_zero, hasSum_zero]
  | cons x xs ih =>
    obtain ⟨hs, hle, hsum⟩ := ih
    obtain ⟨ys, yle⟩ := yK_spec hφ x
    obtain ⟨cs, cle⟩ := cprod_summable hφ ys hs
    have hb : ∀ m, Nw φ (gK (x :: xs) m) ≤
        Nw φ (yK x m) + Nw φ (gK xs m) + Nw φ (cprod (yK x) (gK xs) m) := fun m => by
      rw [gK_cons]
      have h1 := Nw_add_le hφ (yK x m + gK xs m) (cprod (yK x) (gK xs) m)
      have h2 := Nw_add_le hφ (yK x m) (gK xs m)
      linarith
    have s3 := (ys.add hs).add cs
    have hsum' := Summable.of_nonneg_of_le (fun m => Nw_nonneg hφ _) hb s3
    refine ⟨hsum', ?_, ?_⟩
    · refine (Summable.tsum_le_tsum hb hsum' s3).trans ?_
      rw [Summable.tsum_add (ys.add hs) cs, Summable.tsum_add ys hs]
      have h0 : 0 ≤ ∑' m, Nw φ (yK x m) := tsum_nonneg fun m => Nw_nonneg hφ _
      have h1 : 0 ≤ ∑' m, Nw φ (gK xs m) := tsum_nonneg fun m => Nw_nonneg hφ _
      have e : Real.exp ((List.map (Nw φ) (x :: xs)).sum) - 1 =
          (Real.exp (Nw φ x) - 1) + (Real.exp ((xs.map (Nw φ)).sum) - 1) +
            (Real.exp (Nw φ x) - 1) * (Real.exp ((xs.map (Nw φ)).sum) - 1) := by
        rw [List.map_cons, List.sum_cons, Real.exp_add]; ring
      rw [e]
      have hm : (∑' m, Nw φ (yK x m)) * ∑' m, Nw φ (gK xs m) ≤
          (Real.exp (Nw φ x) - 1) * (Real.exp ((xs.map (Nw φ)).sum) - 1) :=
        mul_le_mul yle hle h1 (h0.trans yle)
      linarith
    · have hy := yK_hasSum ψ x
      have hc := cprod_hasSum hψ ys hs hy hsum
      have := (hy.add hsum).add hc
      convert this using 1
      · funext m; simp [gK, map_add]
      · simp only [List.map_cons, List.prod_cons]
        noncomm_ring

theorem gK_hom {xs : List (MonoidAlgebra k (Word N))} (hx : ∀ x ∈ xs, Hom 1 x) (m : ℕ) :
    Hom m (gK xs m) := by
  induction xs generalizing m with
  | nil => exact Hom.zero m
  | cons x xs ih =>
    have hx1 := hx x List.mem_cons_self
    have ih' := fun m => ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) m
    exact ((yK_hom hx1 m).add (ih' m)).add (cprod_hom (yK_hom hx1) ih' m)

theorem gK_lett {S : Set (Lib.Taylor.Slot N)} {xs : List (MonoidAlgebra k (Word N))} (hx : ∀ x ∈ xs, Lett S x)
    (m : ℕ) : Lett S (gK xs m) := by
  induction xs generalizing m with
  | nil => exact Lett.zero S
  | cons x xs ih =>
    have hx1 := hx x List.mem_cons_self
    have ih' := fun m => ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) m
    exact ((yK_lett hx1 m).add (ih' m)).add (cprod_lett (yK_lett hx1) ih' m)

theorem gK_zero (xs : List (MonoidAlgebra k (Word N))) : gK xs 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [gK, ih, yK, cprod]

theorem gK_one (xs : List (MonoidAlgebra k (Word N))) : gK xs 1 = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hc : cprod (yK x) (gK xs) 1 = 0 := by
      simp [cprod, Finset.Nat.antidiagonal_succ, yK, gK_zero]
    simp only [gK, ih, hc, add_zero, List.sum_cons, yK, one_ne_zero, if_false,
      Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one]

/-! ## Cauchy powers and the logarithm -/

/-- `hpow h j = h^{*(j+1)}`. -/
def hpow (h : ℕ → MonoidAlgebra k (Word N)) : ℕ → ℕ → MonoidAlgebra k (Word N)
  | 0 => h
  | j + 1 => cprod h (hpow h j)

theorem hpow_spec [CompleteSpace k] (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, |ψ x| ≤ φ x)
    {h : ℕ → MonoidAlgebra k (Word N)} (hh : Summable fun m => Nw φ (h m)) {q : ℝ}
    (hq : ∑' m, Nw φ (h m) ≤ q) {G : k} (hG : HasSum (fun m => ev ψ (h m)) G) (j : ℕ) :
    Summable (fun m => Nw φ (hpow h j m)) ∧ ∑' m, Nw φ (hpow h j m) ≤ q ^ (j + 1) ∧
      HasSum (fun m => ev ψ (hpow h j m)) (G ^ (j + 1)) := by
  induction j with
  | zero => simp only [hpow, zero_add, pow_one]; exact ⟨hh, hq, hG⟩
  | succ j ih =>
    obtain ⟨s, le, hs⟩ := ih
    obtain ⟨cs, cle⟩ := cprod_summable hφ hh s
    have h0 : 0 ≤ ∑' m, Nw φ (h m) := tsum_nonneg fun m => Nw_nonneg hφ _
    refine ⟨cs, cle.trans ?_, ?_⟩
    · rw [pow_succ' q (j + 1)]
      exact mul_le_mul hq le (tsum_nonneg fun m => Nw_nonneg hφ _) (h0.trans hq)
    · rw [pow_succ' G (j + 1)]
      exact cprod_hasSum hψ hh s hG hs

omit [NormedAlgebra ℝ k] in
theorem hpow_eq_zero {h : ℕ → MonoidAlgebra k (Word N)} (h0 : h 0 = 0) :
    ∀ j m, m ≤ j → hpow h j m = 0 := by
  intro j
  induction j with
  | zero => intro m hm; rw [Nat.le_zero.1 hm]; exact h0
  | succ j ih =>
    intro m hm
    show cprod h (hpow h j) m = 0
    refine sum_eq_zero fun p hp => ?_
    rw [mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.1 with h1 | h1
    · rw [h1, h0, zero_mul]
    · rw [ih p.2 (by omega), mul_zero]

omit [NormedAlgebra ℝ k] in
theorem hpow_hom {h : ℕ → MonoidAlgebra k (Word N)} (hh : ∀ m, Hom m (h m)) (j m : ℕ) :
    Hom m (hpow h j m) := by
  induction j generalizing m with
  | zero => exact hh m
  | succ j ih => exact cprod_hom hh ih m

omit [NormedAlgebra ℝ k] in
theorem hpow_lett {S : Set (Lib.Taylor.Slot N)} {h : ℕ → MonoidAlgebra k (Word N)} (hh : ∀ m, Lett S (h m))
    (j m : ℕ) : Lett S (hpow h j m) := by
  induction j generalizing m with
  | zero => exact hh m
  | succ j ih => exact cprod_lett hh ih m

/-- The coefficient `(-1)^j/(j+1)` of the logarithm series. -/
def lc (j : ℕ) : ℝ := (-1 : ℝ) ^ j / (j + 1)

theorem abs_lc_le (j : ℕ) : |lc j| ≤ 1 := by
  have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [lc, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hpos, div_le_one hpos]
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  linarith

/-- The term of degree `m` of `log(1 + Σ h)`. -/
def logK (h : ℕ → MonoidAlgebra k (Word N)) (m : ℕ) : MonoidAlgebra k (Word N) :=
  ∑ j ∈ range m, lc j • hpow h j m

theorem logK_hom {h : ℕ → MonoidAlgebra k (Word N)} (hh : ∀ m, Hom m (h m)) (m : ℕ) :
    Hom m (logK h m) :=
  Hom.sum _ fun j _ => (hpow_hom hh j m).smul _

theorem logK_lett {S : Set (Lib.Taylor.Slot N)} {h : ℕ → MonoidAlgebra k (Word N)} (hh : ∀ m, Lett S (h m))
    (m : ℕ) : Lett S (logK h m) :=
  Lett.sum _ fun j _ => (hpow_lett hh j m).smul _

theorem logK_one (h : ℕ → MonoidAlgebra k (Word N)) : logK h 1 = h 1 := by
  simp [logK, lc, hpow]

theorem geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    Summable (fun j : ℕ => q ^ (j + 1)) ∧ ∑' j : ℕ, q ^ (j + 1) ≤ 2 * q := by
  have hlt : q < 1 := by linarith
  have hs := (summable_geometric_of_lt_one hq0 hlt).mul_left q
  have e : (fun j : ℕ => q ^ (j + 1)) = fun j => q * q ^ j := funext fun j => pow_succ' q j
  rw [e]
  refine ⟨hs, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hlt]
  have h2 : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  nlinarith

theorem logK_spec [CompleteSpace k] (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, |ψ x| ≤ φ x)
    {h : ℕ → MonoidAlgebra k (Word N)} (hh : Summable fun m => Nw φ (h m)) {q : ℝ}
    (hq : ∑' m, Nw φ (h m) ≤ q) (hq1 : q ≤ 1 / 2) (h0 : h 0 = 0) {G : k}
    (hG : HasSum (fun m => ev ψ (h m)) G) :
    Summable (fun m => Nw φ (logK h m)) ∧ ∑' m, Nw φ (logK h m) ≤ 2 * q ∧
      HasSum (fun m => ev ψ (logK h m)) (∑' j, lc j • G ^ (j + 1)) := by
  have hq0 : 0 ≤ q := (tsum_nonneg fun m => Nw_nonneg hφ _).trans hq
  let F : ℕ → ℕ → ℝ := fun j m => Nw φ (hpow h j m)
  have spec := hpow_spec hφ hψ hh hq hG
  have hF0 : ∀ j m, 0 ≤ F j m := fun j m => Nw_nonneg hφ _
  obtain ⟨hgeo, hgeo2⟩ := geom_le hq0 hq1
  have hFs : Summable (Function.uncurry F) := by
    refine (summable_prod_of_nonneg (f := Function.uncurry F) (fun p => hF0 p.1 p.2)).2
      ⟨fun j => (spec j).1, ?_⟩
    exact (
      Summable.of_nonneg_of_le (fun j => tsum_nonneg (hF0 j)) (fun j => (spec j).2.1) hgeo)
  have hz := hpow_eq_zero h0
  have hrange : ∀ m, ∑' j, F j m = ∑ j ∈ range m, F j m := fun m =>
    tsum_eq_sum fun j hj => by
      simp only [mem_range, not_lt] at hj
      simp only [F, hz j m hj, Nw_zero]
  have hlog : ∀ m, Nw φ (logK h m) ≤ ∑' j, F j m := by
    intro m
    rw [hrange]
    refine (Nw_sum_le hφ _ _).trans (sum_le_sum fun j _ => (Nw_smul _ _).trans ?_)
    exact mul_le_of_le_one_left (hF0 j m) (abs_lc_le j)
  have hHs : Summable fun m => ∑' j, F j m := hFs.prod_symm.prod
  have hsum := Summable.of_nonneg_of_le (fun m => Nw_nonneg hφ _) hlog hHs
  refine ⟨hsum, ?_, ?_⟩
  · calc ∑' m, Nw φ (logK h m) ≤ ∑' m, ∑' j, F j m := Summable.tsum_le_tsum hlog hsum hHs
      _ = ∑' j, ∑' m, F j m := hFs.tsum_comm
      _ ≤ ∑' j : ℕ, q ^ (j + 1) :=
        Summable.tsum_le_tsum (fun j => (spec j).2.1) (hFs.prod) hgeo
      _ ≤ 2 * q := hgeo2
  · let T : ℕ → ℕ → k := fun j m => lc j • ev ψ (hpow h j m)
    have hT : ∀ j m, ‖T j m‖ ≤ F j m := fun j m => by
      simp only [T, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_lc_le j) |>.trans (norm_ev_le hψ _)
    have hTs : Summable (Function.uncurry T) :=
      Summable.of_norm_bounded hFs fun p => hT p.1 p.2
    have hev : ∀ m, ev ψ (logK h m) = ∑' j, T j m := fun m => by
      rw [tsum_eq_sum (s := range m) fun j hj => by
        simp only [mem_range, not_lt] at hj
        simp only [T, hz j m hj, map_zero, smul_zero]]
      simp only [logK, map_sum, ev_smul, T]
    have e : (fun m => ev ψ (logK h m)) = fun m => ∑' j, T j m := funext hev
    rw [e]
    have hj : ∀ j, ∑' m, T j m = lc j • G ^ (j + 1) := fun j =>
      ((spec j).2.2.const_smul (lc j)).tsum_eq
    have hsw : Summable fun m => ∑' j, T j m := hTs.prod_symm.prod
    have := hsw.hasSum
    rwa [hTs.tsum_comm, tsum_congr hj] at this

end YMFlow.M2.Proofs.TreePolyN
