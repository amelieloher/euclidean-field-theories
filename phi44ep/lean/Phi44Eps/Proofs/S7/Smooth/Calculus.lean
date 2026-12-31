module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Phi44Eps.Proofs.S7.Smooth.Series

/-!
# Smooth functions with bounded derivatives

For the last sentence of Step 3 in the proof of Proposition 7.1 (`paper/phi44eps.tex`, lines 1742–1744). `BoundedSmooth K k f u`: the function `f` is of class `C^k` on `K ⊂ ℝ²`, and its derivatives up to the order
`k`, one-sided on the boundary, are at most `u ∈ [0,∞]`.

* `BoundedSmooth.tsum`: sums with summable bounds.
* `BoundedSmooth.mul`, `.add`, `.sum`: products and finite sums.
* `BoundedSmooth.succ_of_hasFDerivWithinAt`: a function with a derivative of class `C^k` is of class `C^{k+1}`.
-/

public section

open Filter Set
open scoped ENNReal Topology ContDiff

namespace Phi44Eps.Proofs.FlowSmooth

/-- `f` is of class `C^k` on `K`, and the derivatives of order at most `k` are at most `u`. -/
@[expose] def BoundedSmooth (K : Set (ℝ × ℝ)) (k : ℕ) (f : ℝ × ℝ → ℝ) (u : ℝ≥0∞) : Prop :=
  ContDiffOn ℝ k f K ∧ ∀ j ≤ k, ∀ p ∈ K, ‖iteratedFDerivWithin ℝ j f K p‖ₑ ≤ u

variable {K : Set (ℝ × ℝ)} {k : ℕ} {f f₁ f₂ : ℝ × ℝ → ℝ} {u u₁ u₂ : ℝ≥0∞}

private theorem enorm_add_le' {G : Type*} [NormedAddCommGroup G] {x y : G} {a b : ℝ≥0∞} (hx : ‖x‖ₑ ≤ a) (hy : ‖y‖ₑ ≤ b) : ‖x + y‖ₑ ≤ a + b :=
  (enorm_add_le x y).trans (add_le_add hx hy)

private theorem enorm_tsum_le' {G T : Type*} [NormedAddCommGroup G] {x : T → G} {a : T → ℝ≥0∞} (h : ∀ t, ‖x t‖ₑ ≤ a t) : ‖∑' t, x t‖ₑ ≤ ∑' t, a t :=
  enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum h)

private theorem enorm_zero_eq (f : ℝ × ℝ → ℝ) (K : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ‖iteratedFDerivWithin ℝ 0 f K p‖ₑ = ‖f p‖ₑ := by
  rw [← ofReal_norm, norm_iteratedFDerivWithin_zero, ofReal_norm]

theorem BoundedSmooth.bound (h : BoundedSmooth K k f u) {p : ℝ × ℝ} (hp : p ∈ K) : ‖f p‖ₑ ≤ u := by
  rw [← enorm_zero_eq f K p]
  exact h.2 0 (Nat.zero_le _) p hp

theorem BoundedSmooth.mono (h : BoundedSmooth K k f u) (hu : u ≤ u₁) : BoundedSmooth K k f u₁ := ⟨h.1, fun j hj p hp => (h.2 j hj p hp).trans hu⟩

theorem BoundedSmooth.congr (h : BoundedSmooth K k f u) (he : ∀ p ∈ K, f₁ p = f p) : BoundedSmooth K k f₁ u :=
  ⟨h.1.congr he, fun j hj p hp => by
    rw [iteratedFDerivWithin_congr he hp]
    exact h.2 j hj p hp⟩

theorem boundedSmooth_zero (hc : ContinuousOn f K) (hb : ∀ p ∈ K, ‖f p‖ₑ ≤ u) : BoundedSmooth K 0 f u :=
  ⟨by exact_mod_cast contDiffOn_zero.2 hc, fun j hj p hp => by
    obtain rfl : j = 0 := by omega
    rw [enorm_zero_eq]
    exact hb p hp⟩

theorem boundedSmooth_const (K : Set (ℝ × ℝ)) (k : ℕ) (a : ℝ) : BoundedSmooth K k (fun _ => a) ‖a‖ₑ :=
  ⟨contDiffOn_const, fun j _ p _ => by
    rcases j with _ | j
    · rw [enorm_zero_eq]
    · rw [iteratedFDerivWithin_succ_const, ← ofReal_norm]
      simp⟩

theorem BoundedSmooth.add (hd : UniqueDiffOn ℝ K) (h₁ : BoundedSmooth K k f₁ u₁) (h₂ : BoundedSmooth K k f₂ u₂) :
    BoundedSmooth K k (fun p => f₁ p + f₂ p) (u₁ + u₂) := by
  refine ⟨h₁.1.add h₂.1, fun j hj p hp => ?_⟩
  have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast hj
  have h := iteratedFDerivWithin_add_apply ((h₁.1.of_le hj') p hp) ((h₂.1.of_le hj') p hp) hd hp
  have h' : iteratedFDerivWithin ℝ j (fun p => f₁ p + f₂ p) K p = iteratedFDerivWithin ℝ j f₁ K p + iteratedFDerivWithin ℝ j f₂ K p := h
  rw [h']
  exact enorm_add_le' (h₁.2 j hj p hp) (h₂.2 j hj p hp)

theorem BoundedSmooth.mul (hd : UniqueDiffOn ℝ K) (h₁ : BoundedSmooth K k f₁ u₁) (h₂ : BoundedSmooth K k f₂ u₂) :
    BoundedSmooth K k (fun p => f₁ p * f₂ p) (2 ^ k * (u₁ * u₂)) := by
  refine ⟨h₁.1.mul h₂.1, fun j hj p hp => ?_⟩
  have h := norm_iteratedFDerivWithin_mul_le h₁.1 h₂.1 hd hp (n := j) (by exact_mod_cast hj)
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ≥0∞) * (u₁ * u₂) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ofReal_norm, ofReal_norm, mul_assoc]
        have hi' := Finset.mem_range.1 hi
        exact mul_le_mul_right (mul_le_mul' (h₁.2 i (by omega) p hp) (h₂.2 (j - i) (by omega) p hp)) _
    _ = 2 ^ j * (u₁ * u₂) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast congrArg (Nat.cast (R := ℝ≥0∞)) (Nat.sum_range_choose j)
    _ ≤ _ := mul_le_mul_left (pow_le_pow_right₀ (by norm_num) hj) _

theorem BoundedSmooth.sum (hd : UniqueDiffOn ℝ K) {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ} {u : ι → ℝ≥0∞} (h : ∀ i ∈ s, BoundedSmooth K k (f i) (u i)) :
    BoundedSmooth K k (fun p => ∑ i ∈ s, f i p) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedSmooth_const K k 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add hd (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Sums with summable bounds. -/
theorem BoundedSmooth.tsum (hK : Convex ℝ K) (hd : UniqueDiffOn ℝ K) {T : Type*} {f : T → ℝ × ℝ → ℝ} {u : T → ℝ≥0∞} (h : ∀ t, BoundedSmooth K k (f t) (u t))
    (hu : ∑' t, u t ≠ ⊤) : BoundedSmooth K k (fun p => ∑' t, f t p) (∑' t, u t) := by
  have hs := ENNReal.summable_toReal hu
  have ht (t : T) : u t ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hu t
  have hb (t : T) (j : ℕ) (hj : j ≤ k) (p : ℝ × ℝ) (hp : p ∈ K) : ‖iteratedFDerivWithin ℝ j (f t) K p‖ ≤ (u t).toReal := by
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono (ht t) ((h t).2 j hj p hp)
  refine ⟨contDiffOn_tsum hK hd (fun t => (h t).1) hs hb, fun j hj p hp => ?_⟩
  rw [iteratedFDerivWithin_tsum hK hd (fun t => (h t).1) hs hb hj p hp]
  exact enorm_tsum_le' fun t => (h t).2 j hj p hp

/-- On a compact set every smooth function has bounded derivatives. -/
theorem exists_boundedSmooth (hc : IsCompact K) (hd : UniqueDiffOn ℝ K) (hf : ContDiffOn ℝ ∞ f K) (k : ℕ) : ∃ u, u ≠ ⊤ ∧ BoundedSmooth K k f u := by
  have h (j : ℕ) : ∃ C : ℝ, ∀ p ∈ K, ‖iteratedFDerivWithin ℝ j f K p‖ ≤ C :=
    hc.exists_bound_of_continuousOn (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hd)
  choose C hC using h
  refine ⟨∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (C j), ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top, hf.of_le (by exact_mod_cast le_top), fun j hj p hp => ?_⟩
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal (hC j p hp)).trans
    (Finset.single_le_sum (f := fun j => ENNReal.ofReal (C j)) (fun _ _ => zero_le) (Finset.mem_range.2 (by omega)))

private theorem enorm_smul_clm_le (hd : UniqueDiffOn ℝ K) (h : BoundedSmooth K k f u) (L : ℝ × ℝ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) {j : ℕ} (hj : j ≤ k) {p : ℝ × ℝ} (hp : p ∈ K) :
    ‖iteratedFDerivWithin ℝ j (fun p => f p • L) K p‖ₑ ≤ u := by
  have h1 := (ContinuousLinearMap.toSpanSingleton ℝ L).norm_iteratedFDerivWithin_comp_left (h.1 p hp) hd hp (n := j) (by exact_mod_cast hj)
  refine le_trans ?_ (h.2 j hj p hp)
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (h1.trans (mul_le_of_le_one_left (norm_nonneg _) ?_))
  rwa [ContinuousLinearMap.norm_toSpanSingleton]

/-- A function with a derivative of class `C^k` is of class `C^{k+1}`. -/
theorem BoundedSmooth.succ_of_hasFDerivWithinAt (hd : UniqueDiffOn ℝ K)
    (h : ∀ p ∈ K, HasFDerivWithinAt f (f₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ + f₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) K p) (h0 : ∀ p ∈ K, ‖f p‖ₑ ≤ u)
    (h₁ : BoundedSmooth K k f₁ u₁) (h₂ : BoundedSmooth K k f₂ u₂) : BoundedSmooth K (k + 1) f (u + (u₁ + u₂)) := by
  have hs₁ : ContDiffOn ℝ k (fun p => f₁ p • ContinuousLinearMap.fst ℝ ℝ ℝ) K := h₁.1.smul contDiffOn_const
  have hs₂ : ContDiffOn ℝ k (fun p => f₂ p • ContinuousLinearMap.snd ℝ ℝ ℝ) K := h₂.1.smul contDiffOn_const
  refine ⟨?_, fun j hj p hp => ?_⟩
  · push_cast
    rw [contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hd]
    exact ⟨fun h => absurd h (by simp), _, hs₁.add hs₂, h⟩
  · rcases j with _ | j
    · rw [enorm_zero_eq]
      exact (h0 p hp).trans le_self_add
    · refine le_trans ?_ le_add_self
      have hj' : (j : ℕ∞ω) ≤ k := by exact_mod_cast (by omega : j ≤ k)
      have h3 := iteratedFDerivWithin_add_apply ((hs₁.of_le hj') p hp) ((hs₂.of_le hj') p hp) hd hp
      rw [← ofReal_norm, ← norm_iteratedFDerivWithin_fderivWithin hd hp, ofReal_norm,
        iteratedFDerivWithin_congr (fun q hq => (h q hq).fderivWithin (hd q hq)) hp]
      refine (le_of_eq (congrArg _ h3)).trans (enorm_add_le' ?_ ?_)
      · exact enorm_smul_clm_le hd h₁ _ (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by simpa using norm_fst_le p) (by omega) hp
      · exact enorm_smul_clm_le hd h₂ _ (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by simpa using norm_snd_le p) (by omega) hp

end Phi44Eps.Proofs.FlowSmooth
