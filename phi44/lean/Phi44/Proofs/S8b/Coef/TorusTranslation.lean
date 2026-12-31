module

public import Phi44.Statements.S8a.StepKernels
public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Proofs.S8b.Coef.ShortestLift
import Phi44.Proofs.S8b.Coef.LiftedLongLine
import Phi44.Proofs.S8b.Coef.PeriodizedDrop
import Phi44.Proofs.S8b.Coef.PeriodizedSandwich
import Mathlib.Tactic.Linarith

/-!
# Translating the torus cubic sandwich

Periodizing the lattice conditional mean preserves simultaneous shifts by
coarse sites. The torus covariance decreases share this symmetry, and the
coarse cubic sandwich is translation invariant (paper line 2150).
-/

open Matrix

namespace Phi44.Proofs

private theorem coef_choose_period_shift (N : ℕ) [NeZero N] (x : Site) :
    ∃ v : Site, x = torusLift (coef_reduce N x) + (N : ℤ) • v := by
  let r := coef_reduce N x
  have h (i : Fin 4) : (N : ℤ) ∣ x i - torusLift r i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    change r i - (torusLift r i : ZMod N) = 0
    simp [torusLift]
  choose v hv using h
  refine ⟨v, ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [hv i]

private theorem coef_reduce_add (N : ℕ) (u v : Site) :
    coef_reduce N (u + v) = coef_reduce N u + coef_reduce N v := by
  funext i
  exact Int.cast_add _ _

private theorem coef_reduce_torusLift (N : ℕ) [NeZero N] (u : TorusSite N) :
    coef_reduce N (torusLift u) = u := by
  simpa only [smul_zero, add_zero] using coef_reduce_lift_period u (0 : Site)

/-- The coarse site in a periodized row may be represented by any lift. -/
public theorem coef_condMean_periodize_both
    (h : ReferenceZ4.limit.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (i m : ℕ) (hi : i ≤ m) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (x y : Site) :
    HasSum (fun w : Site => condMeanZ4 b i m ν t x (y + (N : ℤ) • w))
      (condMean b i m N ν t (coef_reduce (b ^ (m - i) * N) x) (coef_reduce N y)) := by
  obtain ⟨v, hv⟩ := coef_choose_period_shift N y
  have H := coef_condMean_row_periodize_lift h hb ho hN i m hi hν ht x (coef_reduce N y)
  refine ((Equiv.addLeft v).hasSum_iff.mpr H).congr_fun fun w => ?_
  simp only [Function.comp_apply, Equiv.coe_addLeft]
  conv_lhs => rw [hv]
  rw [smul_add, add_assoc]

/-- At positive mass the torus conditional mean is invariant under
translating the coarse site and its fine image simultaneously. -/
public theorem coef_condMean_torus_translate
    (h : ReferenceZ4.limit.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (i m : ℕ) (hi : i ≤ m) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (x : TorusSite (b ^ (m - i) * N)) (y v : TorusSite N) :
    condMean b i m N ν t (x + coef_reduce (b ^ (m - i) * N) ((↑(b ^ (m - i)) : ℤ) • torusLift v)) (y + v) =
      condMean b i m N ν t x y := by
  let L := b ^ (m - i)
  have H := coef_condMean_periodize_both h hb ho hN i m hi hν ht
    (torusLift x + (L : ℤ) • torusLift v) (torusLift y + torusLift v)
  have H₀ := coef_condMean_periodize_both h hb ho hN i m hi hν ht (torusLift x) (torusLift y)
  simp only [coef_reduce_add, coef_reduce_torusLift] at H H₀
  refine H.unique (H₀.congr_fun fun w => ?_)
  rw [add_right_comm (torusLift y), coef_condMeanZ4_shift]

private theorem coef_levelZeroCov_torus_translate
    (h : ReferenceZ4.limit.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (x y : TorusSite (b ^ (m - 0) * N)) (v : TorusSite N) :
    let a := coef_reduce (b ^ (m - 0) * N) ((↑(b ^ (m - 0)) : ℤ) • torusLift v)
    levelZeroCov b m N ν t (x + a) (y + a) = levelZeroCov b m N ν t x y := by
  intro a
  let e := Equiv.addRight v
  simp only [levelZeroCov, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  conv_lhs => rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  apply Finset.sum_congr rfl
  intro p _
  change condMean b 0 m N ν t (x + a) (p + v) * refCov b m N ν t (p + v) (q + v) *
    condMean b 0 m N ν t (y + a) (q + v) = _
  rw [coef_condMean_torus_translate h hb ho hN 0 m (Nat.zero_le _) hν ht x p v,
    coef_condMean_torus_translate h hb ho hN 0 m (Nat.zero_le _) hν ht y q v,
    coef_refCov_difference h hb ho hN m hν ht (p + v) (q + v),
    add_sub_add_right_eq_sub, ← coef_refCov_difference h hb ho hN m hν ht p q]

private theorem coef_block_reduce_mul {N L : ℕ} [NeZero N] (u : Site) :
    (↑L : ℤ) • torusLift (coef_reduce N u) =
      (↑L : ℤ) • u - (↑(L * N) : ℤ) •
        (fun j => (u j - torusLift (coef_reduce N u) j) / (N : ℤ)) := by
  funext j
  have h : (N : ℤ) ∣ u j - torusLift (coef_reduce N u) j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    change coef_reduce N u j - (torusLift (coef_reduce N u) j : ZMod N) = 0
    simp [torusLift]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
  rw [Int.mul_ediv_cancel' h, mul_sub]
  abel

private theorem coef_siteCast_symm_add {A B : ℕ} (h : A = B) (x y : TorusSite B) :
    (siteCast h).symm (x + y) = (siteCast h).symm x + (siteCast h).symm y := by
  subst B
  rfl

/-- At positive mass the cubic contraction on the torus is invariant under
simultaneously translating the two coarse indices. -/
public theorem coef_stepS_torus_translation
    (h : ReferenceZ4.limit.Stmt) {b N : ℕ} [NeZero b] [NeZero N]
    (hb : 3 ≤ b) (ho : Odd b) (hN : Even N) (m : ℕ) {ν t : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Ioc (0 : ℝ) ((b : ℝ) ^ 2)⁻¹) :
    MatrixTranslationInvariant (stepS b m N ν t) := by
  intro v u u'
  let t' := (b : ℝ) ^ 2 * t
  have hb₁ : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have ht₀ : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hb₁))⟩
  have ht' : t' ∈ Set.Ioc (0 : ℝ) 1 := ⟨mul_pos (by positivity) ht.1, by
    dsimp only [t']
    exact (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)).trans_eq (mul_inv_cancel₀ (by positivity))⟩
  let L := b ^ (m + 1 - 0)
  let a := coef_reduce (L * N) ((L : ℤ) • torusLift v)
  let e := Equiv.addRight a
  have hD (x y : TorusSite (L * N)) :
      stepDecrease b m N ν t 3 (x + a) (y + a) = stepDecrease b m N ν t 3 x y := by
    have hnext := coef_levelZeroCov_torus_translate h hb ho hN (m + 1) hν ht' x y v
    let s := b ^ (m - 0)
    let e₀ := (siteCast (levelZero_side_eq b m N)).symm
    let v₀ := coef_reduce (b * N) ((b : ℤ) • torusLift v)
    have hprev := coef_levelZeroCov_torus_translate h hb ho (hN.mul_left b) m hν ht₀ (e₀ x) (e₀ y) v₀
    have htransport (z w : TorusSite (L * N)) : e₀ (z + w) = e₀ z + e₀ w :=
      coef_siteCast_symm_add (levelZero_side_eq b m N) z w
    have ha : e₀ a = coef_reduce (s * (b * N)) ((s : ℤ) • torusLift v₀) := by
      have hside : s * (b * N) = L * N := levelZero_side_eq b m N
      have hel : e₀ a = coef_reduce (s * (b * N)) ((L : ℤ) • torusLift v) := by
        change (siteCast hside).symm (coef_reduce (L * N) _) = _
        rw [← coef_reduce_siteCast hside ((L : ℤ) • torusLift v), Equiv.symm_apply_apply]
      rw [hel]
      have hL : (L : ℤ) = (s : ℤ) * (b : ℤ) := by simp [L, s, pow_succ]
      change _ = coef_reduce (s * (b * N)) ((s : ℤ) • torusLift (coef_reduce (b * N) ((b : ℤ) • torusLift v)))
      rw [coef_block_reduce_mul]
      funext j
      simp only [hL, mul_assoc, coef_reduce, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]
    change levelZeroCov b m (b * N) ν t (e₀ (x + a)) (e₀ (y + a)) ^ 3 -
      levelZeroCov b (m + 1) N ν t' (x + a) (y + a) ^ 3 =
        levelZeroCov b m (b * N) ν t (e₀ x) (e₀ y) ^ 3 -
          levelZeroCov b (m + 1) N ν t' x y ^ 3
    rw [htransport, htransport, ha, hprev, hnext]
  simp only [stepS, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  conv_lhs => rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_lhs => rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
  apply Finset.sum_congr rfl
  intro x _
  change condMean b 0 (m + 1) N ν t' (x + a) (u + v) *
    stepDecrease b m N ν t 3 (x + a) (y + a) *
      condMean b 0 (m + 1) N ν t' (y + a) (u' + v) = _
  rw [coef_condMean_torus_translate h hb ho hN 0 (m + 1) (Nat.zero_le _) hν ht' x u v, hD,
    coef_condMean_torus_translate h hb ho hN 0 (m + 1) (Nat.zero_le _) hν ht' y u' v]

end Phi44.Proofs
