module

public import Phi44.Statements.Foundations.Fnd.Fourier
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.ValMinAbs

/-! The transpose of the centred block average on plane waves (paper lines 641–644). -/

namespace Phi44.Proofs

open Complex Finset
open scoped ComplexConjugate

private noncomputable def phase1 (p : ℝ) (t : ℤ) : ℂ := exp ((p : ℂ) * (t : ℂ) * I)

private theorem phase1_add (p p' : ℝ) (t : ℤ) :
    phase1 (p + p') t = phase1 p t * phase1 p' t := by
  simp only [phase1, ofReal_add, add_mul, exp_add]

private theorem phase1_sub_index (p : ℝ) (t u : ℤ) :
    phase1 p (t - u) = phase1 p t * phase1 p (-u) := by
  unfold phase1
  rw [← exp_add]
  push_cast
  congr 1
  ring

private theorem conj_phase1 (p : ℝ) (t : ℤ) : conj (phase1 p t) = phase1 p (-t) := by
  simp only [phase1, ← Complex.exp_conj, map_mul, conj_ofReal, map_intCast, conj_I, mul_neg,
    Int.cast_neg, neg_mul]

private theorem exp_sub_eq_sin (z : ℂ) :
    exp (z * I) - exp (-z * I) = (2 * I) * sin z := by
  calc
    _ = ((exp (-z * I) - exp (z * I)) * I) * I := by
      rw [mul_assoc, I_mul_I, mul_neg_one, neg_sub]
    _ = _ := by rw [← Complex.two_sin]; ring

/-- Centred geometric sum, with the removable value at zero. -/
private theorem aliasFactor_as_sum (s r : ℕ) (hrs : s = 2 * r + 1)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p < 2 * Real.pi) :
    (aliasFactor s p : ℂ) =
      (s : ℂ)⁻¹ * ∑ u : Fin s, phase1 p (-((u : ℕ) - (r : ℤ))) := by
  subst s
  let s := 2 * r + 1
  have hs : (s : ℂ) = 2 * (r : ℂ) + 1 := by simp [s]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  change (aliasFactor s p : ℂ) = _
  suffices H : (aliasFactor s p : ℂ) =
      (s : ℂ)⁻¹ * ∑ u : Fin s, phase1 p ((u : ℕ) - (r : ℤ)) by
    have H' := congrArg (starRingEnd ℂ) H
    simpa only [conj_ofReal, map_mul, map_inv₀, map_natCast, map_sum, conj_phase1] using H'
  rw [Fin.sum_univ_eq_sum_range (fun u : ℕ => phase1 p (u - (r : ℤ)))]
  by_cases hp0 : p = 0
  · subst p
    simp [aliasFactor, phase1, hs']
  have hsin : Real.sin (p / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (half_pos (lt_of_le_of_ne hp (Ne.symm hp0))) (by linarith)).ne'
  let z : ℂ := p
  have hsin' : Complex.sin (z / 2) ≠ 0 := by dsimp [z]; exact_mod_cast hsin
  have hexp (u : ℕ) : phase1 p (u - (r : ℤ)) =
      exp (-(r : ℂ) * z * I) * exp (z * I) ^ u := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    simp only [phase1, z, Int.cast_sub, Int.cast_natCast]
    congr 1
    ring
  have hdiff : exp (z / 2 * I) - exp (-(z / 2) * I) =
      exp (-(z / 2) * I) * (exp (z * I) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    ring
  have H :
      (exp (z / 2 * I) - exp (-(z / 2) * I)) *
          (∑ u ∈ range s, phase1 p (u - (r : ℤ))) =
        exp ((s : ℂ) * z / 2 * I) - exp (-((s : ℂ) * z / 2) * I) := by
    simp_rw [hexp]
    rw [← mul_sum, hdiff]
    calc
      _ = (exp (-(z / 2) * I) * exp (-(r : ℂ) * z * I)) *
          ((exp (z * I) - 1) * ∑ u ∈ range s, exp (z * I) ^ u) := by ring
      _ = _ := by
        rw [mul_geom_sum, ← Complex.exp_nat_mul, ← Complex.exp_add, mul_sub,
          ← Complex.exp_add, mul_one]
        congr 2 <;> linear_combination (z * I / 2) * hs
  rw [exp_sub_eq_sin, exp_sub_eq_sin] at H
  have H' : sin (z / 2) * (∑ u ∈ range s, phase1 p (u - (r : ℤ))) =
      sin ((s : ℂ) * z / 2) := by
    apply mul_left_cancel₀ (show (2 : ℂ) * I ≠ 0 by simp [I_ne_zero])
    linear_combination H
  rw [aliasFactor, ite_eq_right hsin]
  push_cast
  change sin ((s : ℂ) * z / 2) / ((s : ℂ) * sin (z / 2)) = _
  rw [← H']
  field_simp

private theorem cdist_as_natAbs {M : ℕ} [NeZero M] (a b : ZMod M) :
    cdist a b = (a - b).valMinAbs.natAbs := by
  rw [ZMod.valMinAbs_natAbs_eq_min, cdist, ← neg_sub a b]
  by_cases h : a - b = 0
  · simp [h]
  · have : NeZero (a - b) := ⟨h⟩
    rw [ZMod.val_neg_of_ne_zero (a - b)]

private theorem blockResidue {s N r : ℕ} [NeZero N] (hs : s = 2 * r + 1)
    (x : ZMod (s * N)) (q d : ℤ) (hx : (x.val : ℤ) = s * q + d)
    (hd : - (r : ℤ) ≤ d ∧ d ≤ r) (y : ZMod N) :
    cdist x (((y.val * s : ℕ)) : ZMod (s * N)) ≤ r ↔ y = (q : ZMod N) := by
  have hspos : 0 < s := by omega
  have : NeZero (s * N) := ⟨Nat.mul_ne_zero hspos.ne' (NeZero.ne N)⟩
  let b : ZMod (s * N) := ((y.val * s : ℕ) : ZMod (s * N))
  have hsN : (s : ℤ) ≤ (s * N : ℕ) := by
    exact_mod_cast (Nat.le_mul_of_pos_right s (NeZero.pos N))
  have hsr : (s : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hs
  have hcast (e : ℤ) : ((e : ℤ) : ZMod (s * N)) = x - b ↔
      (s : ℤ) * (N : ℤ) ∣ (s : ℤ) * ((y.val : ℤ) - q) + (e - d) := by
    have heq : (((s : ℤ) * y.val + e : ℤ) : ZMod (s * N)) = b + (e : ZMod (s * N)) := by
      simp only [b, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      rw [mul_comm (s : ZMod (s * N))]
    have hxcast : (((x.val : ℤ) : ZMod (s * N))) = x := by simp
    rw [eq_sub_iff_add_eq, add_comm, ← heq, ← hxcast,
      ZMod.intCast_eq_intCast_iff_dvd_sub, hx, Nat.cast_mul]
    have he : (s : ℤ) * ((y.val : ℤ) - q) + (e - d) =
        (s * q + d - (s * y.val + e) : ℤ) * (-1) := by ring
    rw [he, mul_neg_one, dvd_neg]
  have hy : y = (q : ZMod N) ↔ (N : ℤ) ∣ (y.val : ℤ) - q := by
    rw [eq_comm]
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
      ZMod.intCast_eq_intCast_iff_dvd_sub q (y.val : ℤ) N
  rw [hy, cdist_as_natAbs]
  constructor
  · intro hn
    let e := (x - b).valMinAbs
    have hcast' := (hcast e).mp (ZMod.coe_valMinAbs (x - b))
    have hdiv : (s : ℤ) ∣ e - d := by
      have hh := (dvd_mul_right (s : ℤ) (N : ℤ)).trans hcast'
      simpa only [add_sub_cancel_left] using dvd_sub hh (dvd_mul_right (s : ℤ) ((y.val : ℤ) - q))
    have habs : |e| ≤ (r : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hn
    have hzero : e - d = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd hdiv
      rw [abs_lt]
      obtain ⟨hl, hu⟩ := abs_le.mp habs
      omega
    rw [hzero, add_zero, mul_dvd_mul_iff_left (by exact_mod_cast hspos.ne')] at hcast'
    exact hcast'
  · intro hy'
    have hcd : (d : ZMod (s * N)) = x - b := (hcast d).mpr (by
      rw [sub_self, add_zero, mul_dvd_mul_iff_left (by exact_mod_cast hspos.ne')]
      exact hy')
    have heq : (x - b).valMinAbs = d := by
      apply (ZMod.valMinAbs_spec _ _).mpr
      refine ⟨hcd.symm, ?_⟩
      change -(↑(s * N) : ℤ) < d * 2 ∧ d * 2 ≤ ↑(s * N)
      omega
    change (x - b).valMinAbs.natAbs ≤ r
    rw [heq]
    have ha : |d| ≤ (r : ℤ) := abs_le.mpr hd
    exact_mod_cast (show (d.natAbs : ℤ) ≤ r by rwa [← Int.abs_eq_natAbs])

private noncomputable def coarseAngle {N : ℕ} (j : ZMod N) : ℝ :=
  2 * Real.pi * (j.val : ℝ) / N

private noncomputable def fineAngle (s : ℕ) {N : ℕ} (j : ZMod N) (k : Fin s) : ℝ :=
  (coarseAngle j + 2 * Real.pi * (k : ℕ)) / s

private theorem phase_character {N : ℕ} [NeZero N] (j : ZMod N) (t : ℤ) :
    phase1 (coarseAngle j) t = ZMod.stdAddChar (j * (t : ZMod N)) := by
  have hj : ((j.val : ℤ) : ZMod N) = j := by simp
  rw [← hj, ← Int.cast_mul, ZMod.stdAddChar_coe]
  simp only [phase1, coarseAngle, Int.cast_natCast, ZMod.natCast_zmod_val]
  push_cast
  congr 1
  ring

private theorem aliasPhaseSum {s N : ℕ} [NeZero s] [NeZero N] (j : ZMod N) (t : ℤ) :
    ∑ k : Fin s, phase1 (fineAngle s j k) t =
      if (s : ℤ) ∣ t then (s : ℂ) * phase1 (coarseAngle j) (t / s) else 0 := by
  have he (k : Fin s) : fineAngle s j k = coarseAngle j / s + coarseAngle ((k : ℕ) : ZMod s) := by
    rw [fineAngle, add_div]
    simp only [coarseAngle, ZMod.val_natCast_of_lt k.isLt]
  simp_rw [he, phase1_add, phase_character (N := s), ← mul_sum]
  have hsum : ∑ k : Fin s, ZMod.stdAddChar ((↑(k : ℕ) : ZMod s) * (t : ZMod s)) =
      if (s : ℤ) ∣ t then (s : ℂ) else 0 := by
    calc
      _ = ∑ k : ZMod s, ZMod.stdAddChar ((t : ZMod s) * k) := by
        apply Fintype.sum_equiv (ZMod.finEquiv s).toEquiv
        intro k
        have hk : ZMod.finEquiv s k = ((k : ℕ) : ZMod s) := by
          apply ZMod.val_injective s
          rw [ZMod.val_natCast_of_lt k.isLt]
          cases s with
          | zero => exact Fin.elim0 k
          | succ s => rfl
        change _ = ZMod.stdAddChar ((t : ZMod s) * ZMod.finEquiv s k)
        rw [hk, mul_comm]
      _ = _ := by
        split_ifs with ht
        · rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht]
          simp [ZMod.card]
        · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar s
            (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ht))
  rw [hsum]
  split_ifs with ht
  · have hs : (s : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne s
    obtain ⟨w, rfl⟩ := ht
    rw [Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne s), mul_comm]
    unfold phase1
    push_cast
    congr 2
    field_simp
  · rw [mul_zero]

private theorem fineAngle_eq {s N : ℕ} [NeZero s] [NeZero N] (j : ZMod N) (k : Fin s) :
    fineAngle s j k = 2 * Real.pi * ((j.val + N * k.val : ℕ) : ℝ) / (s * N) := by
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold fineAngle coarseAngle
  push_cast
  field_simp

private theorem fineAngle_bounds {s N : ℕ} [NeZero s] [NeZero N] (j : ZMod N) (k : Fin s) :
    0 ≤ fineAngle s j k ∧ fineAngle s j k < 2 * Real.pi := by
  rw [fineAngle_eq]
  constructor
  · positivity
  · have hlt : j.val + N * k.val < s * N := calc
      _ < N + N * k.val := Nat.add_lt_add_right j.val_lt _
      _ = (k.val + 1) * N := by ring
      _ ≤ s * N := Nat.mul_le_mul_right _ k.isLt
    have hlt' : ((j.val + N * k.val : ℕ) : ℝ) < (s : ℝ) * N := by exact_mod_cast hlt
    exact (div_lt_iff₀ (mul_pos (Nat.cast_pos.mpr (NeZero.pos s))
      (Nat.cast_pos.mpr (NeZero.pos N)))).mpr
      (mul_lt_mul_of_pos_left hlt' (by positivity))

private theorem quotientRemainder (s r : ℕ) [NeZero s] (hs : s = 2 * r + 1) (t : ℤ) :
    let q := (t + r) / s
    let u := (t + r) % s
    t = s * q + (u - r) ∧ 0 ≤ u ∧ u < s ∧ -(r : ℤ) ≤ u - r ∧ u - r ≤ r := by
  dsimp only
  have hpos : (0 : ℤ) < s := by exact_mod_cast NeZero.pos s
  have hr : (s : ℤ) = 2 * (r : ℤ) + 1 := by exact_mod_cast hs
  have h := Int.emod_add_mul_ediv (t + r) (s : ℤ)
  have hlo := Int.emod_nonneg (t + r) (ne_of_gt hpos)
  have hhi := Int.emod_lt_of_pos (t + r) hpos
  exact ⟨by linarith, hlo, hhi, by omega, by omega⟩

private theorem aliasLine {s N r : ℕ} [NeZero s] [NeZero N] (hs : s = 2 * r + 1)
    (j : ZMod N) (t : ℤ) :
    ∑ k : Fin s, (aliasFactor s (fineAngle s j k) : ℂ) * phase1 (fineAngle s j k) t =
      phase1 (coarseAngle j) ((t + r) / s) := by
  classical
  let q := (t + r) / (s : ℤ)
  let u := (t + r) % (s : ℤ)
  obtain ⟨ht, hu, hu', _, _⟩ := quotientRemainder s r hs t
  change t = s * q + (u - r) at ht
  change 0 ≤ u at hu
  change u < s at hu'
  let u₀ : Fin s := ⟨u.toNat, by omega⟩
  have hu₀ : ((u₀.val : ℕ) : ℤ) = u := Int.toNat_of_nonneg hu
  have he (v : Fin s) : t - ((v.val : ℤ) - r) = (s : ℤ) * q + (u - v.val) := by linarith only [ht]
  have hdiv (v : Fin s) : (s : ℤ) ∣ t - ((v.val : ℤ) - r) ↔ v = u₀ := by
    rw [he, dvd_add_right (dvd_mul_right (s : ℤ) q)]
    constructor
    · intro hd
      have hv : (v.val : ℤ) < s := by exact_mod_cast v.isLt
      have hd' := Int.eq_zero_of_abs_lt_dvd hd (show |u - (v.val : ℤ)| < s by
        rw [abs_lt]
        omega)
      exact Fin.ext (by omega)
    · rintro rfl
      rw [hu₀, sub_self]
      exact dvd_zero _
  have hp (k : Fin s) := fineAngle_bounds j k
  simp_rw [aliasFactor_as_sum s r hs (hp _).1 (hp _).2, mul_assoc, sum_mul,
    mul_comm (phase1 _ (- _)) (phase1 _ t), ← phase1_sub_index]
  rw [← mul_sum, sum_comm]
  simp_rw [aliasPhaseSum j, hdiv]
  rw [sum_ite_eq', ite_eq_left (mem_univ u₀)]
  have hss : (s : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne s
  rw [he, hu₀, sub_self, add_zero, Int.mul_ediv_cancel_left _ (by exact_mod_cast NeZero.ne s),
    ← mul_assoc, inv_mul_cancel₀ hss, one_mul]

private theorem blockCoordinate {s N r : ℕ} [NeZero s] [NeZero N] (hs : s = 2 * r + 1)
    (x : TorusSite (s * N)) (y : TorusSite N) :
    inBlock s y x ↔ ∀ i, y i = (((((x i).val : ℤ) + r) / s : ℤ) : ZMod N) := by
  have hb (m : ℕ) : ((m : ℝ) < (s : ℝ) / 2) ↔ m ≤ r := by
    have hsr : (s : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hs
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have hm : (m : ℝ) * 2 < (s : ℝ) ↔ m * 2 < s := by exact_mod_cast Iff.rfl
    rw [hm]
    omega
  rw [inBlock, hb, torusDistInf, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies, scaleSite]
  apply forall_congr'
  intro i
  obtain ⟨ht, _, _, hl, hu⟩ := quotientRemainder s r hs ((x i).val : ℤ)
  exact blockResidue hs (x i) _ _ ht ⟨hl, hu⟩ (y i)

private theorem coarsePhase_prod {N : ℕ} (j y : TorusSite N) :
    exp (wavePhase j y * I) = ∏ i, phase1 (coarseAngle (j i)) (y i).val := by
  unfold wavePhase coarseAngle phase1
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem aliasPhase_prod {s N : ℕ} [NeZero s] [NeZero N]
    (j : TorusSite N) (k : Fin 4 → Fin s) (x : TorusSite (s * N)) :
    exp ((2 * Real.pi * (∑ c, (((j c).val + N * (k c : ℕ)) * (x c).val : ℕ) : ℝ) /
      (s * N) : ℝ) * I) = ∏ i, phase1 (fineAngle s (j i) (k i)) (x i).val := by
  simp_rw [phase1, fineAngle_eq]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The block adjoint on one coarse plane wave, with the normalization of paper line 643. -/
public theorem blockAverageAdjointPlaneWave : BlockAverage.adjointPlaneWave.Stmt := by
  intro s N hs hN hodd j x
  classical
  obtain ⟨r, hr⟩ := hodd
  let y : TorusSite N := fun i => (((((x i).val : ℤ) + r) / s : ℤ) : ZMod N)
  have hy (z : TorusSite N) : inBlock s z x ↔ z = y := by
    rw [blockCoordinate hr, funext_iff]
  have hleft : ∑ z, (blockAvg s N z x : ℂ) * exp (wavePhase j z * I) =
      (((s : ℝ) ^ 3)⁻¹ : ℂ) * exp (wavePhase j y * I) := by
    calc
      _ = (blockAvg s N y x : ℂ) * exp (wavePhase j y * I) :=
        sum_eq_single y (fun z _ hz => by simp [blockAvg, (hy z).not.mpr hz])
          (fun h => (h (mem_univ y)).elim)
      _ = _ := by simp [blockAvg, (hy y).mpr rfl]
  rw [hleft, coarsePhase_prod]
  congr 1
  simp_rw [aliasPhase_prod, aliasF, Complex.ofReal_prod, ← prod_mul_distrib]
  change (∏ i : Fin 4, phase1 (coarseAngle (j i)) ((y i).val : ℤ)) =
    ∑ k : Fin 4 → Fin s, ∏ i, (aliasFactor s (fineAngle s (j i) (k i)) : ℂ) *
      phase1 (fineAngle s (j i) (k i)) ((x i).val : ℤ)
  rw [← Fintype.piFinset_univ,
    sum_prod_piFinset univ (fun (i : Fin 4) (k : Fin s) =>
      (aliasFactor s (fineAngle s (j i) k) : ℂ) * phase1 (fineAngle s (j i) k) ((x i).val : ℤ))]
  apply prod_congr rfl
  intro i _
  rw [aliasLine hr, phase_character, phase_character]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val, y]

end Phi44.Proofs
