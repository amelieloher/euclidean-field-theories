module

public import Phi44.Defs.S8a.Growth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! Entrywise Taylor expansion along a field segment, as in lines 1842–1844. -/

open Finset Set MeasureTheory
open scoped ContDiff Interval

namespace Phi44.Proofs.Expand

variable {N : ℕ} [NeZero N]

/-- Prepend the direction indices to the indices of an energy derivative. -/
@[expose] public def segmentIndices {k : ℕ} (xs : Fin k → TorusSite N) :
    {j : ℕ} → (Fin j → TorusSite N) → (Fin (k + j) → TorusSite N)
  | 0, _ => xs
  | _j + 1, ys => Fin.cons (ys 0) (segmentIndices xs (Fin.tail ys))

omit [NeZero N] in
public theorem sum_segmentIndices {k j : ℕ} (xs : Fin k → TorusSite N)
    (ys : Fin j → TorusSite N) (f : TorusSite N → ℝ) :
    ∑ i, f (segmentIndices xs ys i) = (∑ i, f (xs i)) + ∑ i, f (ys i) := by
  induction j with
  | zero => simp [segmentIndices]
  | succ j ih =>
    rw [segmentIndices]
    let g : Fin (k + j + 1) → ℝ := fun i =>
      f (Fin.cons (α := fun _ => TorusSite N) (ys 0) (segmentIndices xs (Fin.tail ys)) i)
    change ∑ i, g i = _
    rw [Fin.sum_univ_succ g, Fin.sum_univ_succ (f := fun i => f (ys i))]
    simp only [g, Fin.cons_zero, Fin.cons_succ, Fin.tail_def, ih]
    ring

public theorem continuous_entry {H : TorusField N → ℝ} {a k : ℕ}
    (hH : ContDiff ℝ a H) (hk : k ≤ a) (xs : Fin k → TorusSite N) :
    Continuous (fun φ => derivEntry k H φ xs) := by
  exact (ContinuousMultilinearMap.apply ℝ _ ℝ (fun i => Pi.single (xs i) 1)).continuous.comp
    (hH.continuous_iteratedFDeriv (by exact_mod_cast hk))

private theorem entry_segment_hasDerivAt {H : TorusField N → ℝ} {a k : ℕ}
    (hH : ContDiff ℝ a H) (hk : k < a) (xs : Fin k → TorusSite N)
    (φ : TorusField N) (t : ℝ) :
    HasDerivAt (fun s : ℝ => derivEntry k H (s • φ) xs)
      (∑ y, φ y * derivEntry (k + 1) H (t • φ) (Fin.cons y xs)) t := by
  have hd := hH.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast hk) (t • φ)
  have ht : HasDerivAt (fun s : ℝ => s • φ) φ t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const φ
  have he := (hd.continuousMultilinear_apply_const fun i => Pi.single (xs i) (1 : ℝ)).hasFDerivAt
  have hcomp := he.comp_hasDerivAt t ht
  let L := fderiv ℝ (fun x => derivEntry k H x xs) (t • φ)
  change HasDerivAt (fun s : ℝ => derivEntry k H (s • φ) xs) (L φ) t at hcomp
  have hcoord (y : TorusSite N) :
      L (Pi.single y 1) = derivEntry (k + 1) H (t • φ) (Fin.cons y xs) := by
    unfold L derivEntry
    rw [hd.iteratedFDeriv_succ_apply_left' (m := fun i => Pi.single (Fin.cons y xs i) 1)]
    simp only [Fin.cons_zero, Fin.tail_def, Fin.cons_succ]
  refine hcomp.congr_deriv ?_
  conv_lhs => rw [pi_eq_sum_univ' φ]
  simp only [map_sum, map_smul, smul_eq_mul, hcoord]

/-- Expand the segment derivatives in the coordinate basis. -/
@[expose] public noncomputable def segmentJet (H : TorusField N → ℝ) {k : ℕ}
    (xs : Fin k → TorusSite N) (φ : TorusField N) (j : ℕ) (s : ℝ) : ℝ :=
  ∑ ys : Fin j → TorusSite N, (∏ i, φ (ys i)) * derivEntry (k + j) H (s • φ) (segmentIndices xs ys)

public theorem segmentJet_continuous {H : TorusField N → ℝ} {a k j : ℕ}
    (hH : ContDiff ℝ a H) (hk : k + j ≤ a) (xs : Fin k → TorusSite N)
    (φ : TorusField N) : Continuous (segmentJet H xs φ j) :=
  continuous_finsetSum _ fun ys _ => continuous_const.mul
    ((continuous_entry hH hk (segmentIndices xs ys)).comp (continuous_id.smul continuous_const))

private theorem iteratedDeriv_segment {H : TorusField N → ℝ} {a k : ℕ}
    (hH : ContDiff ℝ a H) (xs : Fin k → TorusSite N) (φ : TorusField N) {j : ℕ}
    (hj : k + j ≤ a) :
    iteratedDeriv j (fun s : ℝ => derivEntry k H (s • φ) xs) = segmentJet H xs φ j := by
  classical
  induction j with
  | zero =>
    funext s
    simp [segmentJet, segmentIndices]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    funext s
    have hd := HasDerivAt.fun_sum (u := (univ : Finset (Fin j → TorusSite N))) (fun ys _ =>
      (entry_segment_hasDerivAt hH (show k + j < a by omega) (segmentIndices xs ys) φ s).const_mul
        (∏ i, φ (ys i)))
    change deriv (fun s => segmentJet H xs φ j s) s = _
    rw [show deriv (fun s => segmentJet H xs φ j s) s = _ from hd.deriv]
    simp_rw [mul_sum]
    rw [sum_comm]
    unfold segmentJet
    rw [← (Fin.consEquiv (fun _ : Fin (j + 1) => TorusSite N)).sum_comp]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => sum_congr rfl fun ys _ => ?_
    change _ = (∏ i, φ (Fin.cons (α := fun _ => TorusSite N) y ys i)) *
      derivEntry _ H (s • φ) (segmentIndices xs (Fin.cons y ys))
    simp only [segmentIndices, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.tail_cons]
    exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

private theorem taylor_segment_aux {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    f 1 - (∑ j ∈ range (n + 1), (j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0) =
      ∫ s in (0 : ℝ)..1, (1 - s) ^ n / n.factorial * iteratedDeriv (n + 1) f s := by
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  have hu : uIcc (0 : ℝ) 1 = Set.Icc 0 1 := uIcc_of_le h01.le
  have hd (j : ℕ) (hj : j ≤ n + 1) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      iteratedDerivWithin j f (Set.Icc 0 1) s = iteratedDeriv j f s :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc h01)
      (hf.of_le (by exact_mod_cast hj)).contDiffAt hs
  have he := taylor_integral_remainder (x₀ := 0) (x := 1) hf.contDiffOn
  rw [hu, taylor_within_apply] at he
  rw [show (∑ j ∈ range (n + 1), (↑j.factorial)⁻¹ * iteratedDeriv j f 0) =
      ∑ j ∈ range (n + 1), ((↑j.factorial)⁻¹ * ((1 : ℝ) - 0) ^ j) •
        iteratedDerivWithin j f (Set.Icc 0 1) 0 from ?_, he]
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [hu] at hs
    dsimp only
    rw [hd _ le_rfl _ hs, smul_eq_mul]
  · refine sum_congr rfl fun j hj => ?_
    rw [hd _ (Nat.le_of_lt (mem_range.mp hj)) _ ⟨le_rfl, h01.le⟩]
    simp only [sub_zero, one_pow, mul_one, smul_eq_mul]

/-- The entry at the endpoint in terms of its Taylor coefficients and the top derivative. -/
public theorem segment_taylor {H : TorusField N → ℝ} {a k n : ℕ}
    (hH : ContDiff ℝ a H) (hn : k + (n + 1) ≤ a)
    (xs : Fin k → TorusSite N) (φ : TorusField N) :
    derivEntry k H φ xs - (∑ j ∈ range (n + 1), (j.factorial : ℝ)⁻¹ * segmentJet H xs φ j 0) =
      ∫ s in (0 : ℝ)..1, (1 - s) ^ n / n.factorial * segmentJet H xs φ (n + 1) s := by
  have hjet : ContDiff ℝ (n + 1 : ℕ) (iteratedFDeriv ℝ k H) :=
    hH.iteratedFDeriv_right (by exact_mod_cast (show n + 1 + k ≤ a by omega))
  have hf : ContDiff ℝ (n + 1 : ℕ) (fun s : ℝ => derivEntry k H (s • φ) xs) :=
    ((ContinuousMultilinearMap.apply ℝ _ ℝ (fun i => Pi.single (xs i) 1)).contDiff.comp hjet).comp
      (contDiff_id.smul contDiff_const)
  have h := taylor_segment_aux hf
  simp only [one_smul] at h
  rw [iteratedDeriv_segment hH xs φ hn] at h
  rw [← h]
  refine congrArg (derivEntry k H φ xs - ·) (sum_congr rfl fun j hj => ?_)
  rw [iteratedDeriv_segment hH xs φ (show k + j ≤ a by have := mem_range.mp hj; omega)]

/-- The scalar integral in line 1844, bounded by the exponential at the endpoint. -/
public theorem exp_taylor_remainder_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ s in (0 : ℝ)..1, (1 - s) ^ n / n.factorial * (u ^ (n + 1) * Real.exp (u * s))) ≤
      Real.exp u := by
  have hf : ContDiff ℝ (n + 1 : ℕ) (fun s : ℝ => Real.exp (u * s)) := by fun_prop
  have h := taylor_segment_aux hf
  simp only [iteratedDeriv_exp_const_mul, mul_one] at h
  rw [← h]
  exact sub_le_self _ (sum_nonneg fun j _ => by positivity)

end Phi44.Proofs.Expand
