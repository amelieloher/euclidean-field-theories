module

public import YMFlow.Paper.Defs.S13
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# x.filters: kernels acting on functions of a countable index

A real kernel `k` on an index type `I` acts on functions `I → H` by `(kv)_i = Σ_{i'} k(i,i') v_{i'}`
(`kact`; M1 `Kern.act` for `I = Link ℤ`). On the summable functions it is linear, so a polynomial identity
`X ψ = 1 - χ` gives `k ψ(k) v = v - χ(k) v` (13:178). Weighted sums of absolute values (13:176) are
bounded through the columns of `k`.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ENNReal

namespace YMFlow.M456.Proofs.Filters

variable {I H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `(kv)_i = Σ_{i'} k(i,i') v_{i'}`. -/
def kact (k : I → I → ℝ) (v : I → H) : I → H := fun i => ∑' i', k i i' • v i'

/-! ## Weighted sums -/

theorem enorm_kact_le (k : I → I → ℝ) (v : I → H) (i : I) :
    ‖kact k v i‖ₑ ≤ ∑' i', ‖k i i'‖ₑ * ‖v i'‖ₑ :=
  enorm_tsum_le_tsum_enorm.trans (le_of_eq (by simp only [enorm_smul]))

/-- The weighted sum `Σ_i w_i ‖(kv)_i‖ ≤ M Σ_i w_i ‖v_i‖` when `Σ_i w_i |k(i,i')| ≤ M w_{i'}`. -/
theorem wsum_kact_le (k : I → I → ℝ) (w : I → ℝ≥0∞) (M : ℝ≥0∞)
    (hw : ∀ i', ∑' i, w i * ‖k i i'‖ₑ ≤ M * w i') (v : I → H) :
    ∑' i, w i * ‖kact k v i‖ₑ ≤ M * ∑' i, w i * ‖v i‖ₑ := by
  calc ∑' i, w i * ‖kact k v i‖ₑ ≤ ∑' i, w i * ∑' i', ‖k i i'‖ₑ * ‖v i'‖ₑ :=
        ENNReal.tsum_le_tsum fun i => by gcongr; exact enorm_kact_le k v i
    _ = ∑' i', (∑' i, w i * ‖k i i'‖ₑ) * ‖v i'‖ₑ := by
        simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun _ => tsum_congr fun _ => by ring
    _ ≤ ∑' i', M * w i' * ‖v i'‖ₑ := ENNReal.tsum_le_tsum fun i' => by gcongr; exact hw i'
    _ = M * ∑' i, w i * ‖v i‖ₑ := by
        rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ => by ring

theorem wsum_iterate_le (k : I → I → ℝ) (w : I → ℝ≥0∞) (M : ℝ≥0∞)
    (hw : ∀ i', ∑' i, w i * ‖k i i'‖ₑ ≤ M * w i') (v : I → H) (n : ℕ) :
    ∑' i, w i * ‖(kact k)^[n] v i‖ₑ ≤ M ^ n * ∑' i, w i * ‖v i‖ₑ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm (M ^ n) M, mul_assoc]
    exact (wsum_kact_le k w M hw _).trans (by gcongr)

theorem polyApply_apply (p : ℝ[X]) (T : (I → H) → (I → H)) (v : I → H) (i : I) :
    polyApply p T v i = ∑ n ∈ p.support, p.coeff n • T^[n] v i := by
  simp only [polyApply, Finset.sum_apply, Pi.smul_apply]

/-- `Σ_i w_i ‖p(k)v_i‖ ≤ (Σ_n |p_n| M^n) Σ_i w_i ‖v_i‖`. -/
theorem wsum_polyApply_le (k : I → I → ℝ) (w : I → ℝ≥0∞) (M : ℝ≥0∞)
    (hw : ∀ i', ∑' i, w i * ‖k i i'‖ₑ ≤ M * w i') (p : ℝ[X]) (v : I → H) :
    ∑' i, w i * ‖polyApply p (kact k) v i‖ₑ ≤
      (∑ n ∈ p.support, ‖p.coeff n‖ₑ * M ^ n) * ∑' i, w i * ‖v i‖ₑ := by
  calc ∑' i, w i * ‖polyApply p (kact k) v i‖ₑ
      ≤ ∑' i, ∑ n ∈ p.support, ‖p.coeff n‖ₑ * (w i * ‖(kact k)^[n] v i‖ₑ) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [polyApply_apply]
        calc w i * ‖∑ n ∈ p.support, p.coeff n • (kact k)^[n] v i‖ₑ
            ≤ w i * ∑ n ∈ p.support, ‖p.coeff n • (kact k)^[n] v i‖ₑ := by gcongr; exact enorm_sum_le _ _
          _ = _ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by rw [enorm_smul]; ring
    _ = ∑ n ∈ p.support, ‖p.coeff n‖ₑ * ∑' i, w i * ‖(kact k)^[n] v i‖ₑ := by
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        exact Finset.sum_congr rfl fun n _ => ENNReal.tsum_mul_left
    _ ≤ ∑ n ∈ p.support, ‖p.coeff n‖ₑ * (M ^ n * ∑' i, w i * ‖v i‖ₑ) :=
        Finset.sum_le_sum fun n _ => by gcongr; exact wsum_iterate_le k w M hw v n
    _ = (∑ n ∈ p.support, ‖p.coeff n‖ₑ * M ^ n) * ∑' i, w i * ‖v i‖ₑ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun n _ => by ring

/-! ## Linearity on the summable functions -/

/-- The summable functions `I → H`. -/
def L1sub (I H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] : Submodule ℝ (I → H) where
  carrier := {v | Summable fun i => ‖v i‖}
  add_mem' {u v} hu hv := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => norm_add_le (u i) (v i)) (hu.add hv)
  zero_mem' := by simp only [Set.mem_setOf_eq, Pi.zero_apply, norm_zero]; exact summable_zero
  smul_mem' a v hv := by
    simp only [Set.mem_setOf_eq, Pi.smul_apply, norm_smul]; exact hv.mul_left _

theorem summable_of_wsum_ne_top {v : I → H} (h : ∑' i, ‖v i‖ₑ ≠ ⊤) : v ∈ L1sub I H := by
  have := ENNReal.summable_toReal h
  show Summable fun i => ‖v i‖
  simpa only [toReal_enorm] using this

/-- The kernel is bounded (`|k(i,i')| ≤ S`) and its columns are summable (`Σ_i |k(i,i')| ≤ S`). -/
structure KBound (k : I → I → ℝ) (S : ℝ) : Prop where
  entry : ∀ i i', |k i i'| ≤ S
  col : ∀ i', ∑' i, ‖k i i'‖ₑ ≤ ENNReal.ofReal S

variable {k : I → I → ℝ} {S : ℝ}

theorem kact_smul (a : ℝ) (v : I → H) : kact k (a • v) = a • kact k v := by
  funext i
  simp only [kact, Pi.smul_apply]
  rw [← tsum_const_smul'']
  exact tsum_congr fun i' => smul_comm _ _ _

variable [CompleteSpace H]

theorem KBound.summable_row (hk : KBound k S) {v : I → H} (hv : v ∈ L1sub I H) (i : I) :
    Summable fun i' => k i i' • v i' :=
  Summable.of_norm_bounded (hv.mul_left S) fun i' => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hk.entry i i') (norm_nonneg _)

omit [CompleteSpace H] in
theorem KBound.kact_mem (hk : KBound k S) {v : I → H} (hv : v ∈ L1sub I H) : kact k v ∈ L1sub I H := by
  refine summable_of_wsum_ne_top ?_
  have h := wsum_kact_le k (fun _ => 1) (ENNReal.ofReal S) (fun i' => by simpa using hk.col i') v
  simp only [one_mul] at h
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) h
  have := ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (v i)) hv
  simp only [ofReal_norm] at this
  rw [← this]; exact ENNReal.ofReal_ne_top

theorem KBound.kact_add (hk : KBound k S) {u v : I → H} (hu : u ∈ L1sub I H) (hv : v ∈ L1sub I H) :
    kact k (u + v) = kact k u + kact k v := by
  funext i
  simp only [kact, Pi.add_apply, smul_add]
  exact (hk.summable_row hu i).tsum_add (hk.summable_row hv i)

/-- The kernel as a linear map of the summable functions. -/
def KBound.toLin (hk : KBound k S) : L1sub I H →ₗ[ℝ] L1sub I H where
  toFun v := ⟨kact k v, hk.kact_mem v.2⟩
  map_add' u v := Subtype.ext (hk.kact_add u.2 v.2)
  map_smul' a v := Subtype.ext (kact_smul (k := k) a (v : I → H))

theorem KBound.toLin_apply (hk : KBound k S) (v : L1sub I H) :
    ((hk.toLin v : L1sub I H) : I → H) = kact k v := rfl

theorem KBound.iterate_eq (hk : KBound k S) (v : L1sub I H) (n : ℕ) :
    (kact k)^[n] (v : I → H) = ((hk.toLin ^ n) v : L1sub I H) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Module.End.mul_apply, hk.toLin_apply]

theorem KBound.polyApply_eq (hk : KBound k S) (p : ℝ[X]) (v : L1sub I H) :
    polyApply p (kact k) (v : I → H) = ((aeval hk.toLin p) v : L1sub I H) := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def, LinearMap.coe_sum, Finset.sum_apply,
    Submodule.coe_sum, polyApply]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Module.End.mul_apply, Module.algebraMap_end_apply, Submodule.coe_smul, hk.iterate_eq]

theorem KBound.polyApply_mem (hk : KBound k S) (p : ℝ[X]) {v : I → H} (hv : v ∈ L1sub I H) :
    polyApply p (kact k) v ∈ L1sub I H := by
  have := hk.polyApply_eq p ⟨v, hv⟩
  simp only at this
  rw [this]; exact Subtype.property _

/-- `X ψ = 1 - χ` gives `k ψ(k) v = v - χ(k) v` on the summable functions (13:178). -/
theorem KBound.identity (hk : KBound k S) {ψ χ : ℝ[X]} (h : X * ψ = 1 - χ) {v : I → H}
    (hv : v ∈ L1sub I H) : kact k (polyApply ψ (kact k) v) = v - polyApply χ (kact k) v := by
  have e1 := hk.polyApply_eq ψ ⟨v, hv⟩
  have e2 := hk.polyApply_eq χ ⟨v, hv⟩
  simp only at e1 e2
  rw [e1, e2]
  have hA := congrArg (aeval (R := ℝ) (hk.toLin (H := H))) h
  rw [map_mul, aeval_X, map_sub, map_one] at hA
  have h2 := congrArg Subtype.val (LinearMap.congr_fun hA ⟨v, hv⟩)
  rw [Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, hk.toLin_apply] at h2
  exact h2

end YMFlow.M456.Proofs.Filters
