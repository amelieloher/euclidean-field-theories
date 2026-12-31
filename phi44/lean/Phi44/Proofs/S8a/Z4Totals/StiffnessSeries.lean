module

public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Statements.S8a.ReferenceZ4
import Phi44.Proofs.S8a.Z4Totals.Series
import Phi44.Proofs.S7.RefZ4Limit.Geometry
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The cosine series of the stiffness derivative

Differentiate the series for the precision symbol on the allowed interval
and identify its derivative by the alias formula of paper line 1754.
-/

open Filter
open scoped Topology

namespace Phi44.Proofs.Z4Totals

private theorem omega_nonneg (p : Fin 4 → ℝ) : 0 ≤ omegaSymbol p :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (p j)))

private theorem omega_le (p : Fin 4 → ℝ) : omegaSymbol p ≤ 16 := by
  calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by
      linarith only [Real.neg_one_le_cos (p j)]
    _ = _ := by norm_num

private theorem omega_pos_on_box {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (h0 : q ≠ 0) :
    0 < omegaSymbol q := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h0
  have hc : Real.cos (q j) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun he => hj ?_
    have h := hq j (Set.mem_univ _)
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [h.1, Real.pi_pos])
      (by linarith [h.2, Real.pi_pos])).mp he
  exact (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hc)).trans_le
    (Finset.single_le_sum (f := fun i => 2 * (1 - Real.cos (q i)))
      (fun i _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (q i))))
      (Finset.mem_univ j))

private theorem omega_pos_alias {s : ℕ} [NeZero s] {q : Fin 4 → ℝ}
    (hω : 0 < omegaSymbol q) (k : Fin 4 → Fin s) :
    0 < omegaSymbol (aliasMomentum s q k) := by
  by_contra! h
  have he : omegaSymbol (aliasMomentum s q k) = 0 := le_antisymm h (omega_nonneg _)
  have hc (j : Fin 4) : Real.cos (aliasMomentum s q k j) = 1 := by
    have hh := Finset.single_le_sum
      (f := fun i => 2 * (1 - Real.cos (aliasMomentum s q k i)))
      (fun i _ => mul_nonneg (by norm_num)
        (sub_nonneg.mpr (Real.cos_le_one (aliasMomentum s q k i))))
      (Finset.mem_univ j)
    change _ ≤ omegaSymbol (aliasMomentum s q k) at hh
    linarith only [he, hh, Real.cos_le_one (aliasMomentum s q k j)]
  have hcq (j : Fin 4) : Real.cos (q j) = 1 := by
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp (hc j)
    have ha : (s : ℝ) * aliasMomentum s q k j = q j + (k j : ℕ) * (2 * Real.pi) := by
      unfold aliasMomentum
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne s)]
    rw [← hn] at ha
    rw [← Real.cos_add_nat_mul_two_pi (q j) (k j : ℕ), ← ha]
    rw [show (s : ℝ) * (n * (2 * Real.pi)) = ((s : ℤ) * n : ℤ) * (2 * Real.pi) by
      push_cast; ring]
    exact Real.cos_int_mul_two_pi _
  simp [omegaSymbol, hcq] at hω

private theorem aliasA_pos {s : ℕ} [NeZero s] {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q)
    (k : Fin 4 → Fin s) : 0 < aliasA s ν t q k := by
  have hB : 0 < 1 - omegaSymbol (aliasMomentum s q k) / 64 := by linarith [omega_le (aliasMomentum s q k)]
  unfold aliasA
  exact add_pos_of_pos_of_nonneg
    (div_pos (mul_pos (mul_pos hν (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos s))))
      (omega_pos_alias hω k)) hB) ht

@[expose] public noncomputable def energy {s : ℕ} (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) : ℝ :=
  (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k) / (1 - omegaSymbol (aliasMomentum s q k) / 64)

public theorem energy_nonneg {s : ℕ} (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) : 0 ≤ energy q k := by
  have hB : 0 ≤ 1 - omegaSymbol (aliasMomentum s q k) / 64 := by
    linarith only [omega_le (aliasMomentum s q k)]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (omega_nonneg _)) hB

public theorem aliasA_energy {s : ℕ} (ν t : ℝ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) :
    aliasA s ν t q k = ν * energy q k + t := by unfold aliasA energy; ring

@[expose] public noncomputable def covSlope (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  ∑ k : Fin 4 → Fin (b ^ m), aliasF (b ^ m) q k ^ 2 * energy q k / aliasA (b ^ m) ν t q k ^ 2

private theorem cov_hasDeriv {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q) :
    HasDerivAt (fun v => refSymbol b m v t q) (-covSlope b m ν t q) ν := by
  unfold refSymbol covSlope
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro k _
  have ha : HasDerivAt (fun v => aliasA (b ^ m) v t q k) (energy q k) ν := by
    simp only [aliasA_energy]
    simpa only [id_eq, one_mul] using ((hasDerivAt_id ν).mul_const (energy q k)).add_const t
  convert (hasDerivAt_const ν (aliasF (b ^ m) q k ^ 2)).div ha
    (aliasA_pos hν ht hω k).ne' using 1
  ring

@[expose] public noncomputable def invSlope (b : ℕ) [NeZero b] (m : ℕ) (ν t : ℝ) (q : Fin 4 → ℝ) : ℝ :=
  covSlope b m ν t q / refSymbol b m ν t q ^ 2

private theorem inv_hasDeriv {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 ≤ t) {q : Fin 4 → ℝ} (hω : 0 < omegaSymbol q)
    (hne : refSymbol b m ν t q ≠ 0) :
    HasDerivAt (fun v => (refSymbol b m v t q)⁻¹) (invSlope b m ν t q) ν := by
  change HasDerivAt ((fun v => refSymbol b m v t q)⁻¹) (invSlope b m ν t q) ν
  simpa only [invSlope, neg_neg] using (cov_hasDeriv m hν ht hω).inv hne

public theorem stiffness_series (h : ReferenceKernels.fourierSeries.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ν t C c : ℝ}
    (hν : ν ∈ Set.Icc (1 / 2 : ℝ) 2) (ht : t ∈ Set.Icc (0 : ℝ) 1) (hc : 0 < c)
    (hd : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x : Site,
      DifferentiableAt ℝ (fun v => refInvZ4 b m v t x) u)
    (hdec : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ x : Site,
      |refInvDerivNuZ4 b m u t x| ≤ C * Real.exp (-c * siteNorm x))
    {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (hq0 : q ≠ 0)
    (hP : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 2, refSymbol b m u t q ≠ 0) :
    HasSum (fun x : Site => refInvDerivNuZ4 b m ν t x * Real.cos (∑ j, q j * (x j : ℝ)))
      (invSlope b m ν t q) := by
  let w (x : Site) := Real.cos (∑ j, q j * (x j : ℝ))
  let B (x : Site) := C * Real.exp (-c * siteNorm x)
  have hB : Summable B := ((refZ4_exp_summable hc 0).mul_left C).congr
    fun x => by simp only [B, sub_zero]
  have hbound (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) (x : Site) :
      ‖refInvDerivNuZ4 b m u t x * w x‖ ≤ B x := by
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hdec u hu x)
  have hω := omega_pos_on_box hq hq0
  have hsum (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) 2) :
      HasSum (fun x => refInvZ4 b m u t x * w x) (refSymbol b m u t q)⁻¹ := by
    have H := ((h b hb ho m u hu t ht).2.2 q hq).1
    have ha := aliasA_pos (lt_of_lt_of_le (by norm_num) hu.1) ht.1 hω (0 : Fin 4 → Fin (b ^ m))
    rw [refSymbolD_eq b m u t q ha.ne', div_mul_cancel_left₀ ha.ne'] at H
    exact H
  have hh := hasDerivWithinAt_tsum_on_convex
    (f := fun x u => refInvZ4 b m u t x * w x)
    (f' := fun x u => refInvDerivNuZ4 b m u t x * w x)
    (convex_Icc _ _) hν hB (fun u hu => (hsum u hu).summable)
    (fun x u hu => ((hd u hu x).hasDerivAt.mul_const (w x)).hasDerivWithinAt) (fun x u hu => hbound u hu x)
  have zs := inv_hasDeriv m (lt_of_lt_of_le (by norm_num) hν.1) ht.1 hω (hP ν hν)
  have hz := (zs.hasDerivWithinAt (s := Set.Icc (1 / 2 : ℝ) 2)).congr (fun u hu => (hsum u hu).tsum_eq) (hsum ν hν).tsum_eq
  have hu : UniqueDiffWithinAt ℝ (Set.Icc (1 / 2 : ℝ) 2) ν :=
    uniqueDiffOn_Icc (by norm_num) ν hν
  have he := (hh.derivWithin hu).symm.trans (hz.derivWithin hu)
  simpa only [he] using (hB.of_norm_bounded (hbound ν hν)).hasSum

end Phi44.Proofs.Z4Totals
