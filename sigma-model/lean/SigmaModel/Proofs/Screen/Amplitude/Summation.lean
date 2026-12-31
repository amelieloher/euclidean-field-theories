module

public import SigmaModel.Defs.Screen.Profiles
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum

/-!
# Summing the residual trials in ScreenAmplitude

Linearity of the residual projection and the geometric summation at L6005–L6009.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenAmplitude

open FormCalc

private theorem arr_rotation_continuous {n t w : ℕ} (X : Finset (Site t w))
    (η : Config (Site t w) n) (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ) :
    Continuous (fun q => arr (boxArr X (rotArr f fun _ => A) η q)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Idx X n 1 => ℝ)).comp
  refine continuous_pi fun I => ?_
  let x : X := (I 0).1
  have hv : Continuous (fun q : Config X n => (q x : Amb n)) :=
    continuous_subtype_val.comp (continuous_apply x)
  have hA := (Matrix.toEuclideanLin A).continuous_of_finiteDimensional
  have hcoord := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) (I 0).2).comp (hA.comp hv)
  change Continuous (fun q : Config X n => ((√(↑(Nat.factorial 1) : ℝ))⁻¹) *
    (f (x : Site t w) * (Matrix.toEuclideanLin A (glue X q η x : Amb n)) (I 0).2))
  simp only [glue, dite_eq_left x.property]
  exact continuous_const.mul (continuous_const.mul hcoord)

private theorem boxPair_add {n t w : ℕ} (hn : 0 < n) (β s : ℝ) (X : Finset (Site t w))
    (η : Config (Site t w) n) (A : Matrix (Fin n) (Fin n) ℝ) (f g : Site t w → ℝ) :
    boxPair β s X (rotArr (f + g) fun _ => A) η =
      boxPair β s X (rotArr f fun _ => A) η + boxPair β s X (rotArr g fun _ => A) η := by
  classical
  have : IsProbabilityMeasure (condLaw β X η) := isProbabilityMeasure_condLaw hn β X η
  let W (a : Site t w → ℝ) (q : Config X n) := boxArr X (rotArr a fun _ => A) η q
  let V (a : Site t w → ℝ) (q : Config X n) := arr (W a q)
  have hV (a : Site t w → ℝ) : MemLp (V a) 2 (condLaw β X η) :=
    (arr_rotation_continuous X η A a).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : V (f + g) = V f + V g := by
    funext q
    apply WithLp.ofLp_injective
    funext I
    simp [V, W, arr, boxArr, rotArr, oneArr, add_mul]
  have hclasses : cls (condLaw β X η) (W (f + g)) =
      cls (condLaw β X η) (W f) + cls (condLaw β X η) (W g) := by
    simp only [cls]
    split_ifs with h₁ h₂ h₃
    · rw [← map_add]
      congr 1
      exact (MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun he))).trans
        (MemLp.toLp_add (hV f) (hV g))
    all_goals first | exact (h₁ (hV (f + g))).elim | exact (h₂ (hV f)).elim |
      exact (h₃ (hV g)).elim
  change minPair _ (cls _ (W (f + g))) = minPair _ (cls _ (W f)) + minPair _ (cls _ (W g))
  rw [hclasses]
  simp only [minPair, ← map_add]
  congr 1
  apply WithLp.ofLp_injective
  simp

private theorem boxPair_zero {n t w : ℕ} (β s : ℝ) (X : Finset (Site t w))
    (η : Config (Site t w) n) (A : Matrix (Fin n) (Fin n) ℝ) :
    boxPair β s X (rotArr (0 : Site t w → ℝ) fun _ => A) η = 0 := by
  have he : boxArr X (rotArr (0 : Site t w → ℝ) fun _ => A) η = 0 := by
    ext q I
    simp [boxArr, rotArr, oneArr]
  simp only [boxPair, boxCls, he]
  have ha : (fun q : Config X n => arr ((0 : Config X n → Idx X n 1 → ℝ) q)) = 0 := by
    funext q
    apply WithLp.ofLp_injective
    funext i
    simp [arr]
  simp only [cls, ha, MemLp.toLp_zero, map_zero, dite_eq_ite, ite_self, minPair]
  change (extGraph ℝ (condLaw β X η) (fun _ => s / √β) 1).starProjection 0 = 0
  exact map_zero _

theorem amplitude_pair_sum {n t w : ℕ} (hn : 0 < n) (β s : ℝ) (X : Finset (Site t w))
    (η : Config (Site t w) n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Site t w → ℝ) (f : ℕ → Site t w → ℝ) (N : ℕ)
    (h : ∀ x ∈ X, (∑ d ∈ Finset.range N, f d x) = g x) :
    boxPair β s X (rotArr g fun _ => A) η =
      ∑ d ∈ Finset.range N, boxPair β s X (rotArr (f d) fun _ => A) η := by
  have hArr : boxArr X (rotArr g fun _ => A) η =
      boxArr X (rotArr (∑ d ∈ Finset.range N, f d) fun _ => A) η := by
    funext q I
    simp only [boxArr, rotArr, oneArr, Finset.sum_apply, h _ (I 0).1.property]
  have heq : boxPair β s X (rotArr g fun _ => A) η =
      boxPair β s X (rotArr (∑ d ∈ Finset.range N, f d) fun _ => A) η := by
    simp only [boxPair, boxCls, hArr]
  rw [heq]
  clear h hArr heq g
  induction N with
  | zero => simpa using boxPair_zero β s X η A
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, boxPair_add hn, ih]

private theorem geom_sum_upper (q : ℝ) (hq : q ≠ 1) (h₀ : 0 ≤ q) (h₁ : q < 1) (N : ℕ) :
    (∑ d ∈ Finset.range N, q ^ d) ≤ (1 - q)⁻¹ := by
  rw [geom_sum_eq hq]
  have he : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
    rw [← neg_sub q 1, div_neg, ← neg_div, neg_sub]
  rw [he, ← one_div]
  exact div_le_div_of_nonneg_right (by have := pow_nonneg h₀ N; linarith) (by linarith)

theorem weighted_pair_sum {E : Type*} [SeminormedAddCommGroup E] (N : ℕ) (v : ℕ → E) :
    ‖∑ d ∈ Finset.range N, v d‖ ^ 2 ≤ 2 * ∑ d ∈ Finset.range N, (2 : ℝ) ^ d * ‖v d‖ ^ 2 := by
  let w (d : ℕ) := (1 / 2 : ℝ) ^ d
  let a (d : ℕ) := √(w d)
  let b (d : ℕ) := ‖v d‖ / a d
  have hw (d : ℕ) : 0 < w d := by dsimp [w]; positivity
  have ha (d : ℕ) : 0 < a d := Real.sqrt_pos.2 (hw d)
  have hab (d : ℕ) : a d * b d = ‖v d‖ := by dsimp [b]; field_simp [(ha d).ne']
  have ha₂ (d : ℕ) : a d ^ 2 = w d := Real.sq_sqrt (hw d).le
  have hb₂ (d : ℕ) : b d ^ 2 = (2 : ℝ) ^ d * ‖v d‖ ^ 2 := by
    rw [show b d = ‖v d‖ / a d from rfl, div_pow, ha₂]
    dsimp [w]
    rw [one_div, inv_pow, div_inv_eq_mul, mul_comm]
  calc
    _ ≤ (∑ d ∈ Finset.range N, ‖v d‖) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (∑ d ∈ Finset.range N, w d) * ∑ d ∈ Finset.range N, (2 : ℝ) ^ d * ‖v d‖ ^ 2 := by
      simpa only [hab, ha₂, hb₂] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) a b
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((geom_sum_upper _ (by norm_num) (by norm_num) (by norm_num) N).trans_eq (by norm_num))
      (Finset.sum_nonneg fun _ _ => by positivity)

theorem log_geometric_sum {L J : ℕ} (hL : 2 ≤ L) :
    (∑ d ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ d *
      screenLog (L ^ J : ℕ) ((L : ℝ) ^ (J - d))) ≤ 8 * (1 + Real.log L) := by
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hLr
  have hlinear (d : ℕ) : (d : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ) ^ d := by
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [pow_succ, Nat.cast_succ]
      have hpow : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      linarith
  have hlevel (d : ℕ) (hd : d ≤ J) :
      screenLog (L ^ J : ℕ) ((L : ℝ) ^ (J - d)) = 1 + d * Real.log L := by
    have he : J - d + d = J := by omega
    unfold screenLog
    push_cast
    nth_rw 1 [← he]
    rw [pow_add, mul_comm, mul_div_cancel_right₀ _ (by positivity), Real.log_pow,
      max_eq_right (mul_nonneg (Nat.cast_nonneg _) hlog)]
  calc
    _ ≤ ∑ d ∈ Finset.range (J + 1), 2 * (1 + Real.log L) * (3 / 4 : ℝ) ^ d := by
      apply Finset.sum_le_sum
      intro d hd
      rw [hlevel d (by have := Finset.mem_range.mp hd; omega)]
      calc
        _ ≤ (1 / 2 : ℝ) ^ d * (((d : ℝ) + 1) * (1 + Real.log L)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
        _ ≤ (1 / 2 : ℝ) ^ d * ((2 * (3 / 2 : ℝ) ^ d) * (1 + Real.log L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hlinear d) (by positivity))
            (by positivity)
        _ = _ := by rw [← show (1 / 2 : ℝ) * (3 / 2) = 3 / 4 by norm_num, mul_pow]; ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hgeom := geom_sum_upper (3 / 4) (by norm_num) (by norm_num) (by norm_num) (J + 1)
      norm_num at hgeom
      linarith [mul_le_mul_of_nonneg_left hgeom (show 0 ≤ 2 * (1 + Real.log L) by positivity)]

end SigmaModel.ScreenAmplitude
