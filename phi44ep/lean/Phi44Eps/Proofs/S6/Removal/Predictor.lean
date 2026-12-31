module

public import Phi44Eps.Proofs.S6.Removal.SecondOrder
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Order.Field

/-!
# The minimiser `a` (paper, proof of Lemma 6.6, lines 1376–1399)

`predictLoss J a = E[X_a²]` with `X_a = ∑ (1-a(v)) σ(v)`, and `predictCorr J a v = E[X_a σ(v)]`, the paper's `r(v)`. The functions `a` run over the box of the functions with
values in `[0,M]` which vanish outside `𝒯`; for `M > 2|𝒱|²` a minimiser does not reach `M`, so it is a minimiser among all `a ≥ 0`.

* `corr_nonpos`, `corr_nonneg_of_pos`: `r ≤ 0` on `𝒯`, and `r(v) = 0` if `a(v) > 0` (line 1398).
* `minimiser_unique` (line 1391), `continuous_loss`.
-/

public section

open Finset

namespace Phi44Eps.Proofs.SetRemoval

open Signs

variable {V : Type} [Fintype V] [DecidableEq V] {J : Matrix V V ℝ}

/-- `E[X_a²]`. -/
@[expose] noncomputable def predictLoss (J : Matrix V V ℝ) (a : V → ℝ) : ℝ := signMean J fun s => signSum (fun v => 1 - a v) s ^ 2

/-- `r(v) = E[X_a σ(v)]`. -/
@[expose] noncomputable def predictCorr (J : Matrix V V ℝ) (a : V → ℝ) (v : V) : ℝ :=
  signMean J fun s => signSum (fun v => 1 - a v) s * signField 1 s v

/-- The functions with values in `[0,M]` which vanish outside `T`. -/
@[expose] def predictBox (T : Finset V) (M : ℝ) : Set (V → ℝ) := Set.Icc 0 fun v => if v ∈ T then M else 0

omit [Fintype V] in
theorem mem_predictBox {T : Finset V} {M : ℝ} {a : V → ℝ} : a ∈ predictBox T M ↔ (∀ v, 0 ≤ a v) ∧ ∀ v, a v ≤ if v ∈ T then M else 0 := Iff.rfl

theorem predictCorr_eq (J : Matrix V V ℝ) (a : V → ℝ) (v : V) : predictCorr J a v = ∑ w, (1 - a w) * signTwoPoint J w v := by
  simp only [predictCorr, signSum, sum_mul, signMean_sum, mul_assoc, signMean_const_mul, signTwoPoint_eq_mean]

theorem predictLoss_eq (J : Matrix V V ℝ) (a : V → ℝ) : predictLoss J a = ∑ v, ∑ w, (1 - a v) * (1 - a w) * signTwoPoint J v w := by
  have e (s : V → ℤˣ) : signSum (fun v => 1 - a v) s ^ 2 = ∑ v, ∑ w, (1 - a v) * (1 - a w) * (signField 1 s v * signField 1 s w) := by
    rw [sq, signSum, sum_mul_sum]
    exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring
  simp only [predictLoss, e, signMean_sum, signMean_const_mul, signTwoPoint_eq_mean]

private theorem loss_update (J : Matrix V V ℝ) (a : V → ℝ) (v : V) (t : ℝ) :
    predictLoss J (a + t • Pi.single v 1) = predictLoss J a - 2 * t * predictCorr J a v + t ^ 2 := by
  have e (s : V → ℤˣ) : signSum (fun w => 1 - (a + t • Pi.single v 1 : V → ℝ) w) s = signSum (fun w => 1 - a w) s - t * signField 1 s v := by
    simp only [signSum, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ← sub_sub, sub_mul _ (ite _ _ _),
      sum_sub_distrib, ite_mul, zero_mul]
    simp
  have e' (s : V → ℤˣ) : (signSum (fun w => 1 - a w) s - t * signField 1 s v) ^ 2 =
      signSum (fun w => 1 - a w) s ^ 2 - 2 * t * (signSum (fun w => 1 - a w) s * signField 1 s v) + t ^ 2 * 1 := by
    linear_combination t ^ 2 * signField_mul_self zero_le_one s v
  simp only [predictLoss, e, e']
  rw [signMean_add, signMean_sub, signMean_const_mul, signMean_const_mul, signMean_one, mul_one]
  rfl

variable {T : Finset V} {M : ℝ} {a : V → ℝ}

omit [Fintype V] in
private theorem update_mem (ha : a ∈ predictBox T M) {v : V} (hv : v ∈ T) {t : ℝ} (h0 : 0 ≤ a v + t) (h1 : a v + t ≤ M) :
    a + t • Pi.single v 1 ∈ predictBox T M := by
  rw [mem_predictBox] at ha ⊢
  have e (w : V) : (a + t • Pi.single v 1 : V → ℝ) w = if w = v then a v + t else a w := by
    by_cases h : w = v
    · subst h; simp
    · simp [h]
  refine ⟨fun w => ?_, fun w => ?_⟩ <;> rw [e]
  · split_ifs
    · exact h0
    · exact ha.1 w
  · by_cases h : w = v
    · subst h
      rw [ite_eq_left rfl, ite_eq_left hv]
      exact h1
    · rw [ite_eq_right h]
      exact ha.2 w

/-- A minimiser stays below the upper end `M > 2|𝒱|²` of the box. -/
private theorem lt_of_minimiser (hJ : IsFerromagnetic J) (hM : 2 * (Fintype.card V : ℝ) ^ 2 < M) (ha : a ∈ predictBox T M)
    (hmin : ∀ b ∈ predictBox T M, predictLoss J a ≤ predictLoss J b) (v : V) : a v < M := by
  have hM0 : 0 < M := lt_of_le_of_lt (by positivity) hM
  obtain ⟨h0, h1⟩ := mem_predictBox.1 ha
  have hle (w : V) : a w ≤ M := (h1 w).trans (by split_ifs; exacts [le_rfl, hM0.le])
  refine lt_of_le_of_ne (hle v) fun hv => ?_
  have hz := hmin 0 (mem_predictBox.2 ⟨fun _ => le_rfl, fun w => (h0 w).trans (h1 w)⟩)
  rw [predictLoss_eq, predictLoss_eq] at hz
  have hN₁ : ∑ x, ∑ y, a x * signTwoPoint J x y ≤ (Fintype.card V : ℝ) ^ 2 * M := by
    calc ∑ x, ∑ y, a x * signTwoPoint J x y ≤ ∑ _x : V, ∑ _y : V, M :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => by
            have := mul_le_mul (hle x) (signTwoPoint_le_one J x y) (signTwoPoint_nonneg hJ x y) hM0.le
            rwa [mul_one] at this
      _ = _ := by simp [sq, mul_assoc]
  have hN₂ : ∑ x, ∑ y, a y * signTwoPoint J x y ≤ (Fintype.card V : ℝ) ^ 2 * M := by
    calc ∑ x, ∑ y, a y * signTwoPoint J x y ≤ ∑ _x : V, ∑ _y : V, M :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => by
            have := mul_le_mul (hle y) (signTwoPoint_le_one J x y) (signTwoPoint_nonneg hJ x y) hM0.le
            rwa [mul_one] at this
      _ = _ := by simp [sq, mul_assoc]
  have hnn (x y : V) : 0 ≤ a x * a y * signTwoPoint J x y := mul_nonneg (mul_nonneg (h0 x) (h0 y)) (signTwoPoint_nonneg hJ x y)
  have hD : M * M ≤ ∑ x, ∑ y, a x * a y * signTwoPoint J x y := by
    have h2 := single_le_sum (f := fun y => a v * a y * signTwoPoint J v y) (fun y _ => hnn v y) (mem_univ v)
    have h3 := single_le_sum (f := fun x => ∑ y, a x * a y * signTwoPoint J x y) (fun x _ => sum_nonneg fun y _ => hnn x y) (mem_univ v)
    have h4 := h2.trans h3
    simp only [signTwoPoint_self, mul_one, hv] at h4
    exact h4
  have e : ∑ x, ∑ y, (1 - a x) * (1 - a y) * signTwoPoint J x y = ∑ x, ∑ y, (1 - (0 : V → ℝ) x) * (1 - (0 : V → ℝ) y) * signTwoPoint J x y -
      ∑ x, ∑ y, a x * signTwoPoint J x y - ∑ x, ∑ y, a y * signTwoPoint J x y + ∑ x, ∑ y, a x * a y * signTwoPoint J x y := by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      rw [Pi.zero_apply, Pi.zero_apply]
      ring
  have h5 : M * M ≤ 2 * (Fintype.card V : ℝ) ^ 2 * M := by linarith
  exact absurd (le_of_mul_le_mul_right h5 hM0) (not_le.2 hM)

/-- `r ≤ 0` on `T` for a minimiser. -/
theorem corr_nonpos (hJ : IsFerromagnetic J) (hM : 2 * (Fintype.card V : ℝ) ^ 2 < M) (ha : a ∈ predictBox T M)
    (hmin : ∀ b ∈ predictBox T M, predictLoss J a ≤ predictLoss J b) {v : V} (hv : v ∈ T) : predictCorr J a v ≤ 0 := by
  by_contra hc
  have hc := not_le.1 hc
  have hlt := sub_pos.2 (lt_of_minimiser hJ hM ha hmin v)
  have ht : 0 < min (M - a v) (predictCorr J a v) := lt_min hlt hc
  have h := hmin _ (update_mem ha hv (add_nonneg ((mem_predictBox.1 ha).1 v) ht.le) (by linarith [min_le_left (M - a v) (predictCorr J a v)]))
  rw [loss_update] at h
  nlinarith [min_le_right (M - a v) (predictCorr J a v)]

/-- `r(v) ≥ 0` if `a(v) > 0`, for a minimiser. -/
theorem corr_nonneg_of_pos (ha : a ∈ predictBox T M) (hmin : ∀ b ∈ predictBox T M, predictLoss J a ≤ predictLoss J b) {v : V} (hv : v ∈ T)
    (hpos : 0 < a v) : 0 ≤ predictCorr J a v := by
  by_contra hc
  have hc := neg_pos.2 (not_le.1 hc)
  have ht : 0 < min (a v) (-predictCorr J a v) := lt_min hpos hc
  have hav := (mem_predictBox.1 ha).2 v
  rw [ite_eq_left hv] at hav
  have h := hmin _ (update_mem ha hv (t := -min (a v) (-predictCorr J a v)) (by linarith [min_le_left (a v) (-predictCorr J a v)]) (by linarith))
  rw [loss_update] at h
  nlinarith [min_le_right (a v) (-predictCorr J a v)]

/-- The minimiser is unique, since every configuration of signs has a positive probability (line 1391). -/
theorem minimiser_unique {b : V → ℝ} (ha : a ∈ predictBox T M) (hb : b ∈ predictBox T M)
    (hmina : ∀ c ∈ predictBox T M, predictLoss J a ≤ predictLoss J c) (hminb : ∀ c ∈ predictBox T M, predictLoss J b ≤ predictLoss J c) : a = b := by
  obtain ⟨ha0, ha1⟩ := mem_predictBox.1 ha
  obtain ⟨hb0, hb1⟩ := mem_predictBox.1 hb
  have hc := hmina (fun v => (a v + b v) / 2) (mem_predictBox.2 ⟨fun v => by linarith [ha0 v, hb0 v], fun v => by linarith [ha1 v, hb1 v]⟩)
  have e (s : V → ℤˣ) : signSum (fun v => 1 - (a v + b v) / 2) s = 1 / 2 * (signSum (fun v => 1 - a v) s + signSum (fun v => 1 - b v) s) := by
    simp only [signSum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun v _ => by ring
  have e' : predictLoss J (fun v => (a v + b v) / 2) = 1 / 2 * predictLoss J a + 1 / 2 * predictLoss J b -
      1 / 4 * signMean J fun s => (signSum (fun v => 1 - a v) s - signSum (fun v => 1 - b v) s) ^ 2 := by
    simp only [predictLoss, e, ← signMean_const_mul, ← signMean_add, ← signMean_sub]
    exact congrArg _ (funext fun s => by ring)
  have hz := eq_zero_of_signMean_nonpos (J := J) (fun s => sq_nonneg (signSum (fun v => 1 - a v) s - signSum (fun v => 1 - b v) s))
    (by linarith [hminb a ha])
  have hd (s : V → ℤˣ) : ∑ v, (b v - a v) * signField 1 s v = 0 := by
    rw [← sq_eq_zero_iff.1 (hz s), signSum, signSum, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by ring
  funext v
  have h1 := hd fun _ => 1
  have h2 := hd (Function.update (fun _ => 1) v (-1))
  rw [← add_sum_erase _ _ (mem_univ v)] at h1 h2
  have h3 : ∑ w ∈ univ.erase v, (b w - a w) * signField 1 (Function.update (fun _ => 1) v (-1)) w =
      ∑ w ∈ univ.erase v, (b w - a w) * signField 1 (fun _ => 1) w :=
    sum_congr rfl fun w hw => by simp [signField, Function.update_of_ne (ne_of_mem_erase hw)]
  rw [h3] at h2
  simp only [signField_one_apply, Function.update_self, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] at h1 h2
  linarith

omit [DecidableEq V] in
private theorem continuous_signSum (s : V → ℤˣ) : Continuous fun a : V → ℝ => signSum (fun v => 1 - a v) s := by
  unfold signSum
  fun_prop

/-- `E[X_a²]` is continuous in the couplings and in `a`. -/
theorem continuous_loss : Continuous fun p : (V → V → ℝ) × (V → ℝ) => predictLoss p.1 p.2 := by
  have hw (s : V → ℤˣ) : Continuous fun p : (V → V → ℝ) × (V → ℝ) => signWeight 1 p.1 0 s := by
    unfold signWeight ferroExponent
    fun_prop
  have hs (s : V → ℤˣ) : Continuous fun p : (V → V → ℝ) × (V → ℝ) => signSum (fun v => 1 - p.2 v) s := (continuous_signSum s).comp continuous_snd
  unfold predictLoss signMean
  exact (continuous_finsetSum _ fun s _ => (hw s).mul ((hs s).pow 2)).div (continuous_finsetSum _ fun s _ => hw s) fun p => (sum_signWeight_pos 1 _ 0).ne'

/-- `cov(X_a², σ(x)σ(y))` is continuous in `a`. -/
theorem continuous_lossCov (J : Matrix V V ℝ) (x y : V) : Continuous fun a : V → ℝ =>
    signMean J (fun s => signSum (fun v => 1 - a v) s ^ 2 * (signField 1 s x * signField 1 s y)) - predictLoss J a * signTwoPoint J x y := by
  have hs := continuous_signSum (V := V)
  unfold predictLoss signMean
  refine Continuous.sub ?_ (Continuous.mul ?_ continuous_const)
  · exact (continuous_finsetSum _ fun s _ => continuous_const.mul (((hs s).pow 2).mul continuous_const)).div_const _
  · exact (continuous_finsetSum _ fun s _ => continuous_const.mul ((hs s).pow 2)).div_const _

end Phi44Eps.Proofs.SetRemoval
