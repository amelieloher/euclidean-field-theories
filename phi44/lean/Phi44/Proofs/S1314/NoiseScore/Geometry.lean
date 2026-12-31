module

public import Phi44.Defs.S12.Chain
import Phi44.Proofs.Foundations.Fnd.Ineq.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Counting-measure bounds for the mean and the first noise of the observation chain
(paper lines 280, 396 and 3831–3833). -/

open Matrix
open scoped Matrix

namespace Phi44.Proofs.NoiseScore

private def blockPoint {s N : ℕ} (r : ℕ) (y : TorusSite N) (j : Fin 4 → Fin s) :
    TorusSite (s * N) :=
  fun k => (((y k).val * s + (j k).val : ℕ) : ZMod (s * N)) - (r : ZMod (s * N))

private theorem blockPoint_injective {s N : ℕ} [NeZero s] [NeZero N] (r : ℕ) :
    Function.Injective (fun p : TorusSite N × (Fin 4 → Fin s) => blockPoint r p.1 p.2) := by
  intro ⟨y, i⟩ ⟨z, j⟩ h
  have hval (a : ZMod N) (k : Fin s) : a.val * s + k.val < s * N := by
    calc
      _ < a.val * s + s := Nat.add_lt_add_left k.isLt _
      _ = (a.val + 1) * s := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ s * N := by rw [Nat.mul_comm s N]; exact Nat.mul_le_mul_right _ a.val_lt
  have hcode (k : Fin 4) : (y k).val * s + (i k).val = (z k).val * s + (j k).val := by
    have he := congrFun h k
    change (↑((y k).val * s + (i k).val) : ZMod (s * N)) - ↑r =
      ↑((z k).val * s + (j k).val) - ↑r at he
    have hv := congrArg ZMod.val (sub_left_injective he)
    rwa [ZMod.val_cast_of_lt (hval (y k) (i k)), ZMod.val_cast_of_lt (hval (z k) (j k))] at hv
  apply Prod.ext
  · funext k
    apply ZMod.val_injective
    have he := congrArg (· / s) (hcode k)
    simpa [Nat.mul_comm _ s, Nat.mul_add_div (NeZero.pos s),
      Nat.div_eq_of_lt (i k).isLt, Nat.div_eq_of_lt (j k).isLt] using he
  · funext k
    apply Fin.ext
    have he := congrArg (· % s) (hcode k)
    simpa [Nat.mul_comm _ s, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (i k).isLt, Nat.mod_eq_of_lt (j k).isLt] using he

private theorem inBlock_point {s N : ℕ} [NeZero s] [NeZero N]
    (y : TorusSite N) (x : TorusSite (s * N)) (hx : inBlock s y x) :
    ∃ j : Fin 4 → Fin s, x = blockPoint ((s - 1) / 2) y j := by
  let r := (s - 1) / 2
  have hr : 2 * r < s := by have := NeZero.pos s; dsimp [r]; omega
  have hcoord (k : Fin 4) : cdist (x k) (scaleSite s y k) ≤ r := by
    have hh := Finset.le_sup (f := fun i => cdist (x i) (scaleSite s y i)) (Finset.mem_univ k)
    unfold inBlock torusDistInf at hx
    have hc : ((cdist (x k) (scaleSite s y k) : ℕ) : ℝ) ≤
        (Finset.univ.sup fun i => cdist (x i) (scaleSite s y i) : ℕ) := by exact_mod_cast hh
    have ht : 2 * cdist (x k) (scaleSite s y k) < s := by
      exact_mod_cast (show 2 * (cdist (x k) (scaleSite s y k) : ℝ) < (s : ℝ) by linarith)
    dsimp [r]
    omega
  have hoff (k : Fin 4) : ∃ t : Fin s,
      x k = scaleSite s y k + (t.val : ZMod (s * N)) - (r : ZMod (s * N)) := by
    have hh := hcoord k
    unfold cdist at hh
    rcases min_le_iff.mp hh with h | h
    · refine ⟨⟨r + (x k - scaleSite s y k).val, by omega⟩, ?_⟩
      simp only [Nat.cast_add, ZMod.natCast_zmod_val]
      abel
    · refine ⟨⟨r - (scaleSite s y k - x k).val, by omega⟩, ?_⟩
      simp only [Nat.cast_sub h, ZMod.natCast_zmod_val]
      abel
  choose j hj using hoff
  exact ⟨j, funext fun k => by simpa only [blockPoint, scaleSite, Nat.cast_add] using hj k⟩

private theorem real_schur_sq {X Y : Type} [Fintype X] [Fintype Y]
    (A : Matrix X Y ℝ) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hrow : ∀ x, ∑ y, |A x y| ≤ α) (hcol : ∀ y, ∑ x, |A x y| ≤ β) (f : Y → ℝ) :
    ∑ x, (A *ᵥ f) x ^ 2 ≤ α * β * ∑ y, f y ^ 2 := by
  let g := A *ᵥ f
  have hh := schurTest X Y A (fun _ => 1) (fun _ => 1) α β (fun _ => zero_lt_one) (fun _ => zero_lt_one)
    (fun x => by simpa only [mul_one] using hrow x) (fun y => by simpa only [mul_one] using hcol y) g f
  have hg : g ⬝ᵥ (A *ᵥ f) = ∑ x, g x ^ 2 := by simp only [g, dotProduct, pow_two]
  rw [hg, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hh
  let a := Real.sqrt (∑ x, g x ^ 2)
  let d := Real.sqrt (α * β) * Real.sqrt (∑ y, f y ^ 2)
  have ha : a ^ 2 = ∑ x, g x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hd : d ^ 2 = α * β * ∑ y, f y ^ 2 := by
    dsimp [d]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hα hβ),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [← ha, Real.sqrt_sq (Real.sqrt_nonneg _)] at hh
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have had : a ≤ d := by
    by_cases h : 0 < a
    · exact le_of_mul_le_mul_right (a := a) (by nlinarith only [hh]) h
    · exact (not_lt.mp h).trans hd0
  rw [← hd]
  exact ha ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) had 2

private theorem smoothing_form {N : ℕ} [NeZero N] (x z : TorusSite N) :
    smoothing N x z = (7 / 8 : ℝ) * (if z = x then 1 else 0) +
      (64 : ℝ)⁻¹ * ∑ k, ((if z = x + unitSite k then 1 else 0) +
        (if z = x - unitSite k then 1 else 0)) := by
  classical
  by_cases h : z = x
  · subst z
    simp only [smoothing, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      smul_eq_mul, laplacian, Matrix.of_apply, ite_true]
    ring
  · simp only [smoothing, Matrix.add_apply, Matrix.one_apply_ne (Ne.symm h), Matrix.smul_apply,
      smul_eq_mul, laplacian, Matrix.of_apply, h, ite_false, sub_zero, mul_zero, zero_add]

private theorem smoothing_contraction {N : ℕ} [NeZero N] (f : TorusSite N → ℝ) :
    ∑ x, ‖(smoothing N *ᵥ f) x‖ ^ 2 ≤ ∑ y, ‖f y‖ ^ 2 := by
  classical
  have hn x z : 0 ≤ smoothing N x z := by
    rw [smoothing_form]
    exact add_nonneg (mul_nonneg (by norm_num) (by split_ifs <;> norm_num))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
        add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)))
  have hr x : ∑ z, |smoothing N x z| ≤ 1 := by
    simp_rw [abs_of_nonneg (hn _ _), smoothing_form]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 4)))]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  have hc z : ∑ x, |smoothing N x z| ≤ 1 := by
    simp_rw [abs_of_nonneg (hn _ _), smoothing_form]
    have hp (x : TorusSite N) (k : Fin 4) : (z = x + unitSite k) = (x = z - unitSite k) :=
      propext ⟨fun h => eq_sub_of_add_eq h.symm, fun h => eq_add_of_sub_eq h.symm⟩
    have hm (x : TorusSite N) (k : Fin 4) : (z = x - unitSite k) = (x = z + unitSite k) :=
      propext ⟨fun h => eq_add_of_sub_eq h.symm, fun h => eq_sub_of_add_eq h.symm⟩
    simp_rw [hp, hm, eq_comm (a := z)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin 4)))]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  simpa only [one_mul, Real.norm_eq_abs, sq_abs] using real_schur_sq _ 1 1 zero_le_one zero_le_one hr hc f

private theorem directional_energy {N : ℕ} [NeZero N] (f : TorusField N) (a : TorusSite N) :
    (∑ x, f x * (2 * f x - f (x + a) - f (x - a))) = ∑ x, (f (x + a) - f x) ^ 2 := by
  have hsq : (∑ x, f (x + a) ^ 2) = ∑ x, f x ^ 2 :=
    Equiv.sum_comp (Equiv.addRight a) (fun x => f x ^ 2)
  have hcross : (∑ x, f x * f (x - a)) = ∑ x, f x * f (x + a) := by
    calc
      _ = ∑ x, f (x + a) * f (x + a - a) :=
        (Equiv.sum_comp (Equiv.addRight a) (fun x => f x * f (x - a))).symm
      _ = _ := by simp only [add_sub_cancel_right, mul_comm (f (_ + a))]
  have hl (x : TorusSite N) : f x * (2 * f x - f (x + a) - f (x - a)) =
      2 * f x ^ 2 - f x * f (x + a) - f x * f (x - a) := by ring
  have hr (x : TorusSite N) : (f (x + a) - f x) ^ 2 =
      f (x + a) ^ 2 + f x ^ 2 - 2 * (f x * f (x + a)) := by ring
  simp_rw [hl, hr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq, hcross]
  ring

private theorem laplacian_energy {N : ℕ} [NeZero N] (f : TorusField N) :
    f ⬝ᵥ (-laplacian N *ᵥ f) = ∑ k : Fin 4, ∑ x, (f (x + unitSite k) - f x) ^ 2 := by
  simp only [dotProduct, neg_mulVec, Pi.neg_apply, laplacian_mulVec_apply]
  simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← directional_energy f (unitSite k)]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem laplacian_energy_le {N : ℕ} [NeZero N] (f : TorusField N) :
    f ⬝ᵥ (-laplacian N *ᵥ f) ≤ 16 * (f ⬝ᵥ f) := by
  rw [laplacian_energy]
  have hdir (k : Fin 4) : (∑ x, (f (x + unitSite k) - f x) ^ 2) ≤ 4 * (f ⬝ᵥ f) := by
    have hshift : (∑ x, f (x + unitSite k) ^ 2) = ∑ x, f x ^ 2 :=
      Equiv.sum_comp (Equiv.addRight (unitSite k)) (fun x => f x ^ 2)
    calc
      _ ≤ ∑ x, (2 * f (x + unitSite k) ^ 2 + 2 * f x ^ 2) := by
        apply Finset.sum_le_sum
        intro x _
        nlinarith only [sq_nonneg (f (x + unitSite k) + f x)]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift]
        simp only [dotProduct, pow_two]
        ring
  calc
    _ ≤ ∑ _ : Fin 4, 4 * (f ⬝ᵥ f) := Finset.sum_le_sum fun k _ => hdir k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring

/-- The covariance at the first observation dominates `1/128` times the identity. -/
public theorem firstNoise_lower {N : ℕ} [NeZero N] (v : TorusField N) :
    (1 / 128 : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((64 : ℝ)⁻¹ • smoothing N) *ᵥ v := by
  have h := laplacian_energy_le v
  have hv : 0 ≤ v ⬝ᵥ v := by simpa only [star_trivial] using dotProduct_star_self_nonneg v
  simp only [neg_mulVec, dotProduct_neg] at h
  simp only [smoothing, smul_mulVec, add_mulVec, one_mulVec, dotProduct_smul,
    dotProduct_add, smul_eq_mul]
  linarith

private theorem block_contraction {s N : ℕ} [NeZero s] [NeZero N]
    (v : TorusField (s * N)) :
    ∑ y, (((s : ℝ) • blockAvg s N) *ᵥ v) y ^ 2 ≤ ∑ x, v x ^ 2 := by
  classical
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hc (y : TorusSite N) : (Finset.univ.filter (inBlock s y)).card ≤ s ^ 4 := by
    let r := (s - 1) / 2
    have hsub : Finset.univ.filter (inBlock s y) ⊆
        Finset.univ.image (blockPoint r y : (Fin 4 → Fin s) → _) := by
      intro x hx
      obtain ⟨j, hj⟩ := inBlock_point y x (Finset.mem_filter.mp hx).2
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj.symm⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    simp [Fintype.card_pi, Finset.prod_const]
  have hu (x : TorusSite (s * N)) :
      (Finset.univ.filter fun y => inBlock s y x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro y hy z hz
    obtain ⟨i, hi⟩ := inBlock_point y x (Finset.mem_filter.mp hy).2
    obtain ⟨j, hj⟩ := inBlock_point z x (Finset.mem_filter.mp hz).2
    exact congrArg Prod.fst (blockPoint_injective _ (a₁ := (y, i)) (a₂ := (z, j)) (hi.symm.trans hj))
  let a := ((s : ℝ) ^ 2)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hentry (y : TorusSite N) (x : TorusSite (s * N)) :
      |((s : ℝ) • blockAvg s N) y x| = if inBlock s y x then a else 0 := by
    simp only [blockAvg, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      dsimp [a]
      field_simp
    · rw [mul_zero, abs_zero]
  have hrow y : ∑ x, |((s : ℝ) • blockAvg s N) y x| ≤ (s : ℝ) ^ 2 := by
    simp_rw [hentry]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter (inBlock s y)).card : ℝ) ≤ (s : ℝ) ^ 4 := by
      exact_mod_cast hc y
    refine (mul_le_mul_of_nonneg_right hcard ha).trans_eq ?_
    dsimp [a]
    field_simp
  have hcol x : ∑ y, |((s : ℝ) • blockAvg s N) y x| ≤ a := by
    simp_rw [hentry]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show ((Finset.univ.filter fun y => inBlock s y x).card : ℝ) ≤ 1 by exact_mod_cast hu x) ha
  have h := real_schur_sq _ _ _ (by positivity) ha hrow hcol v
  rwa [show (s : ℝ) ^ 2 * a = 1 from mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul] at h

private theorem block_cast_contraction {s N L : ℕ} [NeZero s] [NeZero N] [NeZero L]
    (h : L = s * N) (v : TorusField L) :
    ∑ y, (((s : ℝ) • Matrix.of (fun y x => blockAvg s N y (castSite h x))) *ᵥ v) y ^ 2 ≤
      ∑ x, v x ^ 2 := by
  subst L
  exact block_contraction v

private theorem step_contraction (C : ObservationChain) (e : ℕ) (h : e ≤ C.M)
    (v : TorusField (C.extSide e)) :
    ∑ y, (((C.extEll (e + 1) / C.extEll e) • C.stepMean e h) *ᵥ v) y ^ 2 ≤
      ∑ x, v x ^ 2 := by
  cases e with
  | zero =>
    rw [show C.extEll (0 + 1) / C.extEll 0 = 1 by simp [ObservationChain.extEll], one_smul]
    convert smoothing_contraction (N := C.side 0) v using 1 <;>
      simp only [Real.norm_eq_abs, sq_abs]
    all_goals exact Finset.sum_congr (Finset.ext fun x => ⟨fun _ => by apply Finset.mem_univ,
      fun _ => by apply Finset.mem_univ⟩) (fun _ _ => rfl)
  | succ e =>
    have hb : (0 : ℝ) < C.b := Nat.cast_pos.mpr C.b_pos
    rw [show C.extEll (e + 1 + 1) / C.extEll (e + 1) = C.b by
      change ((C.b : ℝ) ^ (e + 1)) / ((C.b : ℝ) ^ e) = _
      rw [pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hb.ne')]]
    exact block_cast_contraction (C.side_step e (Nat.lt_of_succ_le h)) v

private theorem ell_pos (C : ObservationChain) (e : ℕ) : 0 < C.extEll e := by
  cases e with
  | zero => exact zero_lt_one
  | succ e => exact pow_pos (Nat.cast_pos.mpr C.b_pos) e

/-- Composing the normalized mean maps preserves the squared counting norm bound. -/
public theorem mean_contraction (C : ObservationChain) (d : ℕ) (h : 0 + d ≤ C.M + 1)
    (v : TorusField (C.extSide 0)) :
    ∑ y, (C.meanMap 0 d h *ᵥ v) y ^ 2 ≤ (C.extEll d ^ 2)⁻¹ * ∑ x, v x ^ 2 := by
  have hnorm : ∑ y, ((C.extEll (0 + d) • C.meanMap 0 d h) *ᵥ v) y ^ 2 ≤ ∑ x, v x ^ 2 := by
    induction d with
    | zero => simp [ObservationChain.extEll, ObservationChain.meanMap]
    | succ d ih =>
      have hh : C.extEll (0 + (d + 1)) • C.meanMap 0 (d + 1) h =
          ((C.extEll (0 + d + 1) / C.extEll (0 + d)) •
             C.stepMean (0 + d) (by omega)) *
            (C.extEll (0 + d) • C.meanMap 0 d (by omega)) := by
        simp only [ObservationChain.meanMap, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [mul_comm (C.extEll (0 + d)), div_mul_cancel₀ _ (ell_pos C (0 + d)).ne']
        exact congrArg (· • (C.stepMean (0 + d) (by omega) * C.meanMap 0 d (by omega)))
          (congrArg C.extEll (Nat.add_assoc 0 d 1).symm)
      rw [hh, ← mulVec_mulVec]
      exact (step_contraction C (0 + d) (by omega) _).trans (ih (by omega))
  simp only [Nat.zero_add, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum] at hnorm
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (pow_pos (ell_pos C d) 2)).mpr (by rwa [mul_comm])

end Phi44.Proofs.NoiseScore
