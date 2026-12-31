module

public import SigmaModel.Statements.Bg.Complex.Laguerre
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Basic

/-!
# Positive simple roots of the Laguerre factors

Proves `Laguerre.Stmt` for the factor at L6395–L6398 used at L6420–L6424.
The Rodrigues recurrence increases the degree by one. Rolle's theorem applied to
the previous factor times `x ^ a * exp (-x)` gives the new roots.
-/

public section

open Polynomial Filter Set
open scoped BigOperators Topology

namespace SigmaModel.Bg

private noncomputable def rising (a : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (a + (j : ℝ))

private theorem risingPos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < rising a k := by
  exact Finset.prod_pos fun j _ => add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg j)

private noncomputable def laguerreCoeff (a : ℝ) (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (n.choose k : ℝ) / rising a k

private noncomputable def unscaledLaguerre (a : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (laguerreCoeff a n k) * X ^ k


private theorem coeffUnscaled (a : ℝ) (n k : ℕ) :
    (unscaledLaguerre a n).coeff k = laguerreCoeff a n k := by
  rw [unscaledLaguerre, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split
  · rfl
  · rename_i hk
    have hz : n.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [laguerreCoeff, hz]


private theorem risingShift (a : ℝ) (k : ℕ) :
    rising a (k + 1) = a * rising (a + 1) k := by
  rw [rising, Finset.prod_range_succ', rising, Nat.cast_zero, add_zero, mul_comm a]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [Nat.cast_succ]
  ring

private theorem laguerreCoeffSucc (a : ℝ) (ha : 0 < a) (n k : ℕ) :
    a * laguerreCoeff a (n + 1) (k + 1) =
      (a + (↑(k + 1) : ℝ)) * laguerreCoeff (a + 1) n (k + 1) -
        laguerreCoeff (a + 1) n k := by
  have hpos := risingPos (show 0 < a + 1 by positivity) k
  have hlast : 0 < a + (↑(k + 1) : ℝ) := by positivity
  have hshift : rising (a + 1) (k + 1) = rising (a + 1) k * (a + (↑(k + 1) : ℝ)) := by
    rw [rising, Finset.prod_range_succ, rising, Nat.cast_succ]
    ring
  simp only [laguerreCoeff, risingShift a k, hshift, Nat.choose_succ_succ,
    Nat.cast_add, pow_succ]
  field_simp
  ring

private theorem unscaledRecurrence (a : ℝ) (ha : 0 < a) (n : ℕ) :
    let p := unscaledLaguerre (a + 1) n
    C a * unscaledLaguerre a (n + 1) = (C a - X) * p + X * p.derivative := by
  dsimp only
  ext k
  cases k with
  | zero =>
    simp [sub_mul, coeffUnscaled, laguerreCoeff, rising]
  | succ k =>
    simp only [sub_mul, coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul,
      coeff_derivative, coeffUnscaled]
    rw [laguerreCoeffSucc a ha n k]
    push_cast
    ring


private theorem unscaledDegree (a : ℝ) (ha : 0 < a) (n : ℕ) :
    unscaledLaguerre a n ≠ 0 ∧ (unscaledLaguerre a n).natDegree = n := by
  have htop : (unscaledLaguerre a n).coeff n ≠ 0 := by
    rw [coeffUnscaled, laguerreCoeff, Nat.choose_self, Nat.cast_one, mul_one]
    exact div_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)) (risingPos ha n).ne'
  refine ⟨fun h => htop (by simp [h]), natDegree_eq_of_le_of_coeff_ne_zero ?_ htop⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp [coeffUnscaled, laguerreCoeff, Nat.choose_eq_zero_of_lt hk]


private theorem rootsFromWitnesses {p : ℝ[X]} (hp : p ≠ 0) {n : ℕ} (hd : p.natDegree = n)
    {s : Finset ℝ} (hcard : n ≤ s.card) (hs : ∀ x ∈ s, 0 < x ∧ p.eval x = 0) :
    p.roots.card = n ∧ p.roots.Nodup ∧ ∀ x ∈ p.roots, 0 < x := by
  have hsub : s ⊆ p.roots.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hs x hx).2)
  have hle := Finset.card_le_card hsub
  have hle' := Multiset.toFinset_card_le p.roots
  have hdeg := card_roots' p
  have hnodup : p.roots.toFinset.card = p.roots.card := by omega
  refine ⟨by omega, Multiset.toFinset_card_eq_card_iff_nodup.mp hnodup, fun x hx => ?_⟩
  have heq : s = p.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact (hs x (by rw [heq]; exact Multiset.mem_toFinset.mpr hx)).1

private theorem laguerreScale (a : ℝ) (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    laguerreFactor a n = (unscaledLaguerre a n).comp (C (4 * (n : ℝ))⁻¹ * X) := by
  apply Polynomial.funext
  intro x
  simp only [laguerreFactor, eval_comp, eval_mul, eval_C, eval_X, unscaledLaguerre,
    eval_finsetSum, eval_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  rw [mul_pow ((4 * (n : ℝ))⁻¹) x, inv_pow]
  change ((-1 : ℝ) ^ k * ((k.factorial : ℝ) * (n.choose k : ℝ)) /
      ((k.factorial : ℝ) * (4 * (n : ℝ)) ^ k * rising a k)) * x ^ k =
    laguerreCoeff a n k * (((4 * (n : ℝ)) ^ k)⁻¹ * x ^ k)
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hscale : (4 * (n : ℝ)) ≠ 0 := by positivity
  have hr := (risingPos ha k).ne'
  unfold laguerreCoeff
  field_simp


private noncomputable def weightedLaguerre (a : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  Real.exp (-x) * x ^ a * p.eval x

private theorem weightedContinuous {a : ℝ} (ha : 0 < a) (p : ℝ[X]) :
    Continuous (weightedLaguerre a p) :=
  (Real.continuous_exp.comp continuous_neg |>.mul (Real.continuous_rpow_const ha.le)).mul
    (continuous_iff_continuousAt.mpr fun x => (p.hasDerivAt x).continuousAt)

private theorem weightedHasDerivAt (a : ℝ) (p : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (weightedLaguerre a p)
      (Real.exp (-x) * x ^ (a - 1) * (((a - x) * p.eval x) + x * p.derivative.eval x)) x := by
  have hexp := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  have hd := (hexp.mul (Real.hasDerivAt_rpow_const (p := a) (Or.inl hx.ne'))).mul (p.hasDerivAt x)
  have hpow : x ^ (a - 1) * x = x ^ a := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  convert hd using 1
  · rfl
  · simp only [Function.comp_apply, Pi.mul_apply]
    rw [← hpow]
    ring

private theorem weightedTendsto (a : ℝ) (p : ℝ[X]) :
    Tendsto (weightedLaguerre a p) atTop (𝓝 0) := by
  have hterm (k : ℕ) : Tendsto
      (fun x : ℝ => p.coeff k * (x ^ (a + (k : ℝ)) * Real.exp (-x))) atTop (𝓝 0) := by
    simpa only [neg_mul, one_mul, mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a + (k : ℝ)) 1
        zero_lt_one).const_mul (p.coeff k)
  have hsum : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range (p.natDegree + 1),
      p.coeff k * (x ^ (a + (k : ℝ)) * Real.exp (-x))) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum (Finset.range (p.natDegree + 1)) fun k _ => hterm k)
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [weightedLaguerre, eval_eq_sum_range, Finset.mul_sum, Real.rpow_add hx,
    Real.rpow_natCast]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem existsDerivZeroAfter {f : ℝ → ℝ} (hc : Continuous f)
    (htop : Tendsto f atTop (𝓝 0)) {b t : ℝ} (hbt : b < t)
    (hb : f b = 0) (ht : f t ≠ 0) : ∃ x > b, deriv f x = 0 := by
  have htop' : Tendsto (fun x => f x ^ 2) atTop (𝓝 0) := by simpa using htop.pow 2
  obtain ⟨R, hR⟩ := eventually_atTop.mp (htop'.eventually (gt_mem_nhds (sq_pos_of_ne_zero ht)))
  let y := max R (t + 1)
  have hty : t < y := lt_of_lt_of_le (lt_add_one t) (le_max_right _ _)
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨t, hbt.le, hty.le⟩ (hc.pow 2).continuousOn
  have htx : f t ^ 2 ≤ f x ^ 2 := hmax (show t ∈ Icc b y from ⟨hbt.le, hty.le⟩)
  have hxpos : 0 < f x ^ 2 := (sq_pos_of_ne_zero ht).trans_le htx
  have hbx : b < x := hx.1.lt_of_ne fun h => by simp [← h, hb] at hxpos
  have hxy : x < y := hx.2.lt_of_ne fun h => by
    rw [h] at htx
    exact (not_lt_of_ge htx) (hR y (le_max_left _ _))
  have hd : deriv (fun x => f x ^ 2) x = 0 :=
    (hmax.isLocalMax (Icc_mem_nhds hbx hxy)).deriv_eq_zero
  refine ⟨x, hbx, ?_⟩
  by_cases hdiff : DifferentiableAt ℝ f x
  · change deriv (f ^ 2) x = 0 at hd
    rw [(hdiff.hasDerivAt.pow 2).deriv] at hd
    have hfx : f x ≠ 0 := fun h => by simp [h] at hxpos
    simpa [hfx] using hd
  · exact deriv_zero_of_not_differentiableAt hdiff

private theorem weightedRolleCount {a : ℝ} (ha : 0 < a) {p q : ℝ[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) (hpPos : ∀ x ∈ p.roots, 0 < x)
    (hrec : C a * q = (C a - X) * p + X * p.derivative) :
    p.roots.toFinset.card + 1 ≤ (q.roots.toFinset.filter fun x => 0 < x).card := by
  classical
  let s := insert 0 p.roots.toFinset
  let t := q.roots.toFinset.filter fun x => 0 < x
  have hnonempty : s.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let b := s.max' hnonempty
  have hb : b ∈ s := Finset.max'_mem _ _
  have hupper (x : ℝ) (hx : x ∈ s) : x ≤ b := Finset.le_max' _ _ hx
  have hnonneg (x : ℝ) (hx : x ∈ s) : 0 ≤ x := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · exact (hpPos x (Multiset.mem_toFinset.mp hx)).le
  have hweightedZero (x : ℝ) (hx : x ∈ s) : weightedLaguerre a p x = 0 := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp [weightedLaguerre, Real.zero_rpow ha.ne']
    · have he : p.eval x = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
      rw [weightedLaguerre, he, mul_zero]
  have hnonzero : weightedLaguerre a p (b + 1) ≠ 0 := by
    have hbp : 0 < b + 1 := (hnonneg b hb).trans_lt (lt_add_one b)
    have he : p.eval (b + 1) ≠ 0 := by
      intro h
      have hr := (mem_roots hp).mpr h
      exact (lt_add_one b).not_ge (hupper _ (Finset.mem_insert_of_mem
        (Multiset.mem_toFinset.mpr hr)))
    exact mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hbp _).ne') he
  have hroot (x : ℝ) (hx : 0 < x) (hd : deriv (weightedLaguerre a p) x = 0) : x ∈ t := by
    have he := congrArg (eval x) hrec
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X] at he
    have h := (weightedHasDerivAt a p hx).deriv
    rw [hd, ← he] at h
    have hw : 0 < Real.exp (-x) * x ^ (a - 1) :=
      mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx _)
    have hz := (mul_eq_zero.mp h.symm).resolve_left hw.ne'
    exact Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots hq).mpr
        ((mul_eq_zero.mp hz).resolve_left ha.ne')), hx⟩
  have hcont := weightedContinuous ha p
  obtain ⟨c, hbc, hc⟩ := existsDerivZeroAfter hcont (weightedTendsto a p)
    (lt_add_one b) (hweightedZero b hb) hnonzero
  have hct := hroot c ((hnonneg b hb).trans_lt hbc) hc
  have hcount : s.card ≤ (t.erase c).card + 1 := by
    refine Finset.card_le_of_interleaved fun x hx y hy hxy _ => ?_
    obtain ⟨z, hz, hd⟩ := exists_deriv_eq_zero hxy hcont.continuousOn
      ((hweightedZero x hx).trans (hweightedZero y hy).symm)
    have hzc := (hz.2.trans_le (hupper y hy)).trans hbc
    refine ⟨z, Finset.mem_erase.mpr ⟨hzc.ne, hroot z ((hnonneg x hx).trans_lt hz.1) hd⟩, hz⟩
  have hscard : s.card = p.roots.toFinset.card + 1 := by
    apply Finset.card_insert_of_notMem
    exact fun h => (lt_irrefl 0) (hpPos 0 (Multiset.mem_toFinset.mp h))
  have htpos := Finset.card_pos.mpr ⟨c, hct⟩
  rw [hscard, Finset.card_erase_of_mem hct] at hcount
  change p.roots.toFinset.card + 1 ≤ t.card
  omega

private theorem unscaledRoots (n : ℕ) (a : ℝ) (ha : 0 < a) :
    let p := unscaledLaguerre a n
    p.roots.card = n ∧ p.roots.Nodup ∧ ∀ x ∈ p.roots, 0 < x := by
  classical
  induction n generalizing a with
  | zero => simp [unscaledLaguerre, laguerreCoeff, rising]
  | succ n ih =>
    have ha' : 0 < a + 1 := by positivity
    obtain ⟨hcard, hnodup, hpos⟩ := ih (a + 1) ha'
    obtain ⟨hq, hd⟩ := unscaledDegree a ha (n + 1)
    have hcount := weightedRolleCount ha (unscaledDegree (a + 1) ha' n).1
      hq hpos (unscaledRecurrence a ha n)
    rw [Multiset.toFinset_card_eq_card_iff_nodup.mpr hnodup, hcard] at hcount
    exact rootsFromWitnesses hq hd hcount fun x hx =>
      ⟨(Finset.mem_filter.mp hx).2,
        isRoot_of_mem_roots (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hx).1)⟩

theorem Laguerre.proof : Laguerre.Stmt := by
  intro a N ha
  dsimp only
  rcases N with _ | n
  · simp [laguerreFactor]
  have hn : 0 < n + 1 := Nat.succ_pos n
  let c : ℝ := (4 * ((n + 1 : ℕ) : ℝ))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let p := unscaledLaguerre a (n + 1)
  have hscale : laguerreFactor a (n + 1) = p.comp (C c * X) := laguerreScale a ha _ hn
  have hd : (laguerreFactor a (n + 1)).natDegree = n + 1 := by
    rw [hscale, natDegree_comp, natDegree_C_mul_X _ hc.ne', mul_one]
    exact (unscaledDegree a ha _).2
  have hp : laguerreFactor a (n + 1) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    omega
  obtain ⟨hcard, hnodup, hpos⟩ := unscaledRoots (n + 1) a ha
  have hmap : (laguerreFactor a (n + 1)).roots.map (fun x => c * x) = p.roots := by
    rw [hscale]
    simpa using p.map_roots_comp_C_mul_X_add_C c 0 (isUnit_iff_ne_zero.mpr hc.ne')
  have hmapCard := congrArg Multiset.card hmap
  rw [Multiset.card_map, hcard] at hmapCard
  refine ⟨hp, hd, hmapCard, ?_, fun x hx => ?_⟩
  · have hi : Function.Injective (fun x : ℝ => c * x) := fun _ _ h => mul_left_cancel₀ hc.ne' h
    exact (Multiset.nodup_map_iff_of_injective hi).mp (hmap.symm ▸ hnodup)
  · have hmem : c * x ∈ p.roots := hmap ▸ Multiset.mem_map_of_mem (fun x => c * x) hx
    exact (mul_pos_iff_of_pos_left hc).mp (hpos _ hmem)

end SigmaModel.Bg
