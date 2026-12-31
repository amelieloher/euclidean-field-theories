module

public import Phi44.Statements.Foundations.P1b.Walk
public import Phi44.Defs.S1314.Symbol
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed

/-! Comparison of a torus walk with the exponential series for the eight nearest-neighbour steps,
as in (e.walkbound) at paper lines 4474–4478. -/

public section

open Set Filter
open scoped Matrix Topology

namespace Phi44.Proofs.KTorus

variable {L : ℕ} [NeZero L]

private def neighbours (f : TorusField L) (x : TorusSite L) : ℝ :=
  ∑ k : Fin 4, (f (x + unitSite k) + f (x - unitSite k))

omit [NeZero L] in
private theorem neighbours_mono {f g : TorusField L} (h : ∀ x, f x ≤ g x) (x : TorusSite L) :
    neighbours f x ≤ neighbours g x :=
  Finset.sum_le_sum fun _ _ => add_le_add (h _) (h _)

private def pathCount (L : ℕ) [NeZero L] : ℕ → TorusField L
  | 0 => Pi.single 0 1
  | n + 1 => neighbours (pathCount L n)

private theorem pathCount_bounds (n : ℕ) (x : TorusSite L) :
    0 ≤ pathCount L n x ∧ pathCount L n x ≤ 8 ^ n := by
  induction n generalizing x with
  | zero =>
    by_cases h : x = 0 <;> simp [pathCount, h]
  | succ n ih =>
    rw [pathCount]
    refine ⟨Finset.sum_nonneg fun k _ => add_nonneg (ih _).1 (ih _).1, ?_⟩
    calc
      neighbours (pathCount L n) x ≤ neighbours (fun _ => 8 ^ n) x :=
        neighbours_mono (fun y => (ih y).2) x
      _ = 8 ^ (n + 1) := by
        simp [neighbours, pow_succ]
        ring

private noncomputable def partialSum (n : ℕ) (t : ℝ) (x : TorusSite L) : ℝ :=
  ∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ) * pathCount L k x

private theorem partialSum_succ (n : ℕ) (t : ℝ) (x : TorusSite L) :
    partialSum (n + 1) t x =
      pathCount L 0 x + ∑ k ∈ Finset.range n,
        t ^ (k + 1) / ((k + 1).factorial : ℝ) * pathCount L (k + 1) x := by
  rw [partialSum, Finset.sum_range_succ']
  simp [add_comm]

private theorem partialSum_deriv (n : ℕ) (t : ℝ) (x : TorusSite L) :
    HasDerivAt (fun s => partialSum (n + 1) s x) (neighbours (partialSum n t) x) t := by
  simp_rw [partialSum_succ]
  have h (k : ℕ) :
      HasDerivAt (fun s : ℝ => s ^ (k + 1) / ((k + 1).factorial : ℝ) * pathCount L (k + 1) x)
        (t ^ k / (k.factorial : ℝ) * pathCount L (k + 1) x) t := by
    refine ((((hasDerivAt_id t).pow (k + 1)).div_const _).mul_const _).congr_deriv ?_
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    simp only [id_eq, Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp [hk]
  refine ((HasDerivAt.fun_sum fun k _ => h k).const_add _).congr_deriv ?_
  simp only [partialSum, pathCount, neighbours, Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  exact Finset.sum_comm

private theorem remainder_deriv (M : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => M * ((8 * s) ^ (n + 1) / ((n + 1).factorial : ℝ)))
      (8 * (M * ((8 * t) ^ n / (n.factorial : ℝ)))) t := by
  have h := ((((hasDerivAt_id t).const_mul 8).pow (n + 1)).div_const
    ((n + 1).factorial : ℝ)).const_mul M
  refine h.congr_deriv ?_
  have hk : (n.factorial : ℝ) ≠ 0 := by positivity
  simp only [id_eq, Nat.add_sub_cancel, mul_one, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp [hk]

private theorem upper_series {u : ℝ → TorusField L} {T M : ℝ} (hT : 0 ≤ T)
    (hstart : u 0 = Pi.single 0 1)
    (hd : ∀ x t, t ∈ Icc 0 T →
      ∃ v, HasDerivWithinAt (fun s => u s x) v (Icc 0 T) t ∧ v ≤ neighbours (u t) x)
    (hM : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ M) :
    ∀ x, u T x ≤ ∑' k, T ^ k / (k.factorial : ℝ) * pathCount L k x := by
  have hbound : ∀ n t, t ∈ Icc 0 T → ∀ x,
      u t x ≤ partialSum n t x + M * ((8 * t) ^ n / (n.factorial : ℝ)) := by
    intro n
    induction n with
    | zero => simpa [partialSum] using hM
    | succ n ih =>
      intro t ht x
      let F (s : ℝ) := partialSum (n + 1) s x + M * ((8 * s) ^ (n + 1) / ((n + 1).factorial : ℝ))
      have hF (s : ℝ) : HasDerivAt F
          (neighbours (partialSum n s) x + 8 * (M * ((8 * s) ^ n / (n.factorial : ℝ)))) s :=
        (partialSum_deriv n s x).add (remainder_deriv M n s)
      have hdiff : ∀ s ∈ Icc 0 T, ∃ d,
          HasDerivWithinAt (fun r => F r - u r x) d (Icc 0 T) s ∧ 0 ≤ d := by
        intro s hs
        obtain ⟨v, hv, hle⟩ := hd x s hs
        refine ⟨_, (hF s).hasDerivWithinAt.sub hv, sub_nonneg.mpr (hle.trans ?_)⟩
        refine (neighbours_mono (ih s hs) x).trans_eq ?_
        simp [neighbours, Finset.sum_add_distrib]
        ring
      have hmono : MonotoneOn (fun s => F s - u s x) (Icc 0 T) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
          (fun s hs => (hdiff s hs).choose_spec.1.continuousWithinAt)
          (fun s hs => (hdiff s (interior_subset hs)).choose_spec.1.differentiableWithinAt.mono interior_subset) ?_
        intro s hs
        have hsd := (hdiff s (interior_subset hs)).choose_spec
        rw [(hsd.1.hasDerivAt (mem_interior_iff_mem_nhds.mp hs)).deriv]
        exact hsd.2
      have hh := hmono (left_mem_Icc.mpr hT) ht ht.1
      have hzero : F 0 = u 0 x := by
        simp [F, partialSum_succ, hstart, pathCount]
      change F 0 - u 0 x ≤ F t - u t x at hh
      rw [hzero, sub_self] at hh
      exact sub_nonneg.mp hh
  intro x
  have hs₀ := Real.summable_pow_div_factorial (8 * T)
  have hs : Summable (fun k => T ^ k / (k.factorial : ℝ) * pathCount L k x) := by
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (pathCount_bounds k x).1) _ hs₀
    intro k
    rw [mul_pow, mul_div_assoc, mul_comm (8 ^ k)]
    exact mul_le_mul_of_nonneg_left (pathCount_bounds k x).2 (by positivity)
  have hh : Tendsto (fun n => partialSum n T x + M * ((8 * T) ^ n / (n.factorial : ℝ)))
      atTop (𝓝 (∑' k, T ^ k / (k.factorial : ℝ) * pathCount L k x)) := by
    simpa only [partialSum, add_zero, mul_zero] using
      (hs.hasSum.tendsto_sum_nat.add (tendsto_const_nhds.mul hs₀.tendsto_atTop_zero))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hh fun n => hbound n T ⟨hT, le_rfl⟩ x

omit [NeZero L] in
private theorem cdist_intCast_le (z : ℤ) :
    cdist (z : ZMod L) 0 ≤ z.natAbs := by
  simp only [cdist, sub_zero, zero_sub]
  rcases z.natAbs_eq with h | h
  · have hc : (z : ZMod L) = (z.natAbs : ZMod L) := by
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun a : ℤ => (a : ZMod L)) h
    rw [hc]
    exact (min_le_left _ _).trans (ZMod.val_natCast L _ ▸ Nat.mod_le _ _)
  · have hc : -(z : ZMod L) = (z.natAbs : ZMod L) := by
      simpa only [Int.cast_natCast, Int.cast_neg, neg_neg] using
        congrArg (fun a : ℤ => -(a : ZMod L)) h
    rw [hc]
    exact (min_le_right _ _).trans (ZMod.val_natCast L _ ▸ Nat.mod_le _ _)

private theorem exists_cdist_lift (a : ZMod L) :
    ∃ z : ℤ, (z : ZMod L) = a ∧ z.natAbs = cdist a 0 := by
  simp only [cdist, sub_zero, zero_sub]
  by_cases h : a.val ≤ (-a).val
  · exact ⟨a.val, by simp, by rw [Int.natAbs_natCast, min_eq_left h]⟩
  · exact ⟨-((-a).val : ℤ), by simp, by rw [Int.natAbs_neg, Int.natAbs_natCast, min_eq_right (le_of_not_ge h)]⟩

private theorem torusDist_le_of_coordinate_step {x y : TorusSite L}
    (h : ∀ k, ∃ a : ℤ, x k = y k + (a : ZMod L) ∧ a.natAbs ≤ 1) :
    torusDistInf x 0 ≤ torusDistInf y 0 + 1 := by
  apply Finset.sup_le
  intro k _
  obtain ⟨a, ha, hab⟩ := h k
  obtain ⟨z, hz, hzb⟩ := exists_cdist_lift (y k)
  have he : x k = ((z + a : ℤ) : ZMod L) := by rw [Int.cast_add, hz, ha]
  rw [he]
  refine (cdist_intCast_le _).trans ((Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_ hab))
  rw [hzb]
  exact Finset.le_sup (f := fun i => cdist (y i) (0 : ZMod L)) (Finset.mem_univ k)

private theorem torusDist_step (x : TorusSite L) (i : Fin 4) :
    torusDistInf x 0 ≤ torusDistInf (x + unitSite i) 0 + 1 ∧
      torusDistInf x 0 ≤ torusDistInf (x - unitSite i) 0 + 1 := by
  constructor <;> apply torusDist_le_of_coordinate_step <;> intro k <;> by_cases hk : k = i
  · subst k
    exact ⟨-1, by simp [unitSite], by decide⟩
  · exact ⟨0, by simp [unitSite, Pi.single_eq_of_ne hk], by decide⟩
  · subst k
    exact ⟨1, by simp [unitSite], by decide⟩
  · exact ⟨0, by simp [unitSite, Pi.single_eq_of_ne hk], by decide⟩

private theorem pathCount_eq_zero (n : ℕ) (x : TorusSite L) (hx : n < torusDistInf x 0) :
    pathCount L n x = 0 := by
  induction n generalizing x with
  | zero =>
    have hn : x ≠ 0 := by
      intro h
      subst x
      simp [torusDistInf, cdist] at hx
    simp [pathCount, hn]
  | succ n ih =>
    rw [pathCount, neighbours]
    apply Finset.sum_eq_zero
    intro k _
    obtain ⟨hp, hm⟩ := torusDist_step x k
    rw [ih _ (by omega), ih _ (by omega), add_zero]

private theorem tilt_deriv_le {V u : ℝ → TorusField L} {m : ℝ}
    (hu : IsTorusWalkSolution L V u) (x : TorusSite L) {t : ℝ} (ht : 0 ≤ t)
    (hV : m ≤ V t x) (hpos : 0 ≤ u t x) :
    ∃ d, HasDerivWithinAt (fun s => Real.exp ((8 + m) * s) * u s x) d (Ici 0) t ∧
      d ≤ neighbours (fun y => Real.exp ((8 + m) * t) * u t y) x := by
  have he := ((hasDerivAt_id t).const_mul (8 + m)).exp
  refine ⟨_, he.hasDerivWithinAt.mul (hu.2 x t ht), ?_⟩
  have h := mul_nonneg (Real.exp_pos ((8 + m) * t)).le
    (mul_nonneg (sub_nonneg.mpr hV) hpos)
  simp only [id_eq, mul_one]
  rw [laplacian_mulVec_apply]
  simp only [neighbours, ← mul_add, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  linarith only [h]

theorem torusWalk_le_poissonTail {V u : ℝ → TorusField L} {m : ℝ}
    (hu : IsTorusWalkSolution L V u)
    (hV : ∀ t, 0 ≤ t → ∀ x, m ≤ V t x)
    (hpos : ∀ t, 0 ≤ t → ∀ x, 0 ≤ u t x)
    {t : ℝ} (ht : 0 ≤ t) (x : TorusSite L) :
    u t x ≤ Real.exp (|m| * t) * poissonTail (8 * t) (torusDistInf x 0) := by
  let w (s : ℝ) (y : TorusSite L) := Real.exp ((8 + m) * s) * u s y
  have hd (y : TorusSite L) (s : ℝ) (hs : s ∈ Icc 0 t) :
      ∃ d, HasDerivWithinAt (fun r => w r y) d (Icc 0 t) s ∧ d ≤ neighbours (w s) y := by
    obtain ⟨d, h, hle⟩ := tilt_deriv_le hu y hs.1 (hV s hs.1 y) (hpos s hs.1 y)
    exact ⟨d, h.mono Icc_subset_Ici_self, hle⟩
  have hm (y : TorusSite L) :
      BddAbove ((fun s => w s y) '' Icc 0 t) :=
    isCompact_Icc.bddAbove_image (fun s hs => (hd y s hs).choose_spec.1.continuousWithinAt)
  let M := ∑ y, max 0 ((hm y).choose)
  have hM (s : ℝ) (hs : s ∈ Icc 0 t) (y : TorusSite L) : w s y ≤ M := by
    refine ((hm y).choose_spec ⟨s, hs, rfl⟩).trans ((le_max_right 0 _).trans ?_)
    exact Finset.single_le_sum (f := fun z => max 0 ((hm z).choose))
      (fun z _ => le_max_left _ _) (Finset.mem_univ y)
  have hstart : w 0 = Pi.single 0 1 := by
    funext y
    simp [w, hu.1]
  have hle := upper_series ht hstart hd hM x
  let n := torusDistInf x 0
  let a (k : ℕ) := (8 * t) ^ k / (k.factorial : ℝ)
  let b (k : ℕ) := t ^ k / (k.factorial : ℝ) * pathCount L k x
  have ha : Summable a := Real.summable_pow_div_factorial _
  have hab (k : ℕ) : b k ≤ a k := by
    dsimp [a, b]
    rw [mul_pow, mul_div_assoc, mul_comm (8 ^ k)]
    exact mul_le_mul_of_nonneg_left (pathCount_bounds k x).2 (by positivity)
  have hb : Summable b := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (by positivity) (pathCount_bounds k x).1) hab ha
  have ha0 (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have hc : Summable (fun k => if n ≤ k then a k else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs; exacts [ha0 k, le_rfl])
      (fun k => by split_ifs; exacts [le_rfl, ha0 k]) ha
  have hh : w t x ≤ ∑' k, if n ≤ k then a k else 0 := hle.trans
    (hb.tsum_le_tsum (fun k => by
      split_ifs with hk
      · exact hab k
      · simp [pathCount_eq_zero k x (lt_of_not_ge hk)]) hc)
  have he : poissonTail (8 * t) n = Real.exp (-(8 * t)) * ∑' k, if n ≤ k then a k else 0 := by
    rw [poissonTail, ← tsum_mul_left]
    congr 1
    funext k
    split_ifs <;> simp [a, mul_div_assoc]
  have hfactor : Real.exp (-(8 + m) * t) ≤ Real.exp (|m| * t) * Real.exp (-(8 * t)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right (neg_le_abs m) ht
    linarith
  have hnon : 0 ≤ ∑' k, if n ≤ k then a k else 0 :=
    tsum_nonneg fun k => by split_ifs; exacts [ha0 k, le_rfl]
  calc
    u t x = Real.exp (-(8 + m) * t) * w t x := by
      dsimp only [w]
      rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(8 + m) * t) * ∑' k, if n ≤ k then a k else 0 :=
      mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
    _ ≤ Real.exp (|m| * t) * poissonTail (8 * t) n := by
      rw [he, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hfactor hnon

end Phi44.Proofs.KTorus
