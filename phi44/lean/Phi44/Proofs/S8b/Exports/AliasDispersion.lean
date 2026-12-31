module

public import Phi44.Proofs.S8b.Exports.Dispersion
import Mathlib.Data.ZMod.ValMinAbs

/-! Dispersion bounds on the folded aliases used in paper lines 2622–2625. -/

namespace Phi44.Proofs

variable {s N : ℕ} [NeZero s] [NeZero N]

omit [NeZero s] [NeZero N] in
private theorem centered_cast {p : ZMod (s * N)} :
    ((p.valMinAbs : ℤ) : ZMod N) = p.cast := by
  rw [← ZMod.cast_intCast (dvd_mul_left N s), ZMod.coe_valMinAbs]

private theorem centered_abs_le (x : ZMod N) :
    2 * |x.valMinAbs| ≤ (N : ℤ) := by
  rw [mul_comm, ← abs_of_nonneg (by decide : (0 : ℤ) ≤ 2), ← abs_mul]
  have h := x.valMinAbs_mem_Ioc
  exact abs_le.mpr ⟨h.1.le, h.2⟩

omit [NeZero s] in
private theorem centered_cast_abs_le (p : ZMod (s * N)) :
    |(p.cast : ZMod N).valMinAbs| ≤ |p.valMinAbs| := by
  let j : ZMod N := p.cast
  by_contra! h
  change |p.valMinAbs| < |j.valMinAbs| at h
  have hN := centered_abs_le j
  have hdvd : (N : ℤ) ∣ p.valMinAbs - j.valMinAbs :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
      ((ZMod.coe_valMinAbs j).trans (centered_cast (p := p)).symm)
  have he := Int.eq_zero_of_abs_lt_dvd hdvd (lt_of_le_of_lt (abs_sub _ _) (by omega))
  have hpj : p.valMinAbs = j.valMinAbs := sub_eq_zero.mp he
  exact h.ne (congrArg abs hpj)

omit [NeZero s] in
private theorem centered_different {p : ZMod (s * N)}
    (h : p.valMinAbs ≠ (p.cast : ZMod N).valMinAbs) :
    (N : ℤ) ≤ 2 * |p.valMinAbs| := by
  by_contra! hp
  have hl := neg_abs_le p.valMinAbs
  have hu := le_abs_self p.valMinAbs
  have hneg : -(N : ℤ) < p.valMinAbs * 2 := by omega
  have hpos : p.valMinAbs * 2 ≤ (N : ℤ) := by omega
  exact h ((ZMod.valMinAbs_spec _ _).mpr ⟨centered_cast.symm, hneg, hpos⟩).symm

omit [NeZero N] in
private theorem scaled_momNorm_sq (p : TorusSite (s * N)) :
    ((s : ℝ) * momNorm p) ^ 2 =
      ∑ i, (2 * Real.pi * ((p i).valMinAbs : ℝ) / N) ^ 2 := by
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  unfold momNorm
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  field_simp

/-- Folding a fine momentum after rescaling can only decrease its length. -/
public theorem exports_fold_momNorm_le (p : TorusSite (s * N)) :
    momNorm (foldMomentum p : TorusSite N) ≤ (s : ℝ) * momNorm p := by
  apply le_of_sq_le_sq _ (by unfold momNorm; positivity)
  rw [scaled_momNorm_sq]
  unfold momNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : |((foldMomentum p : TorusSite N) i).valMinAbs| ≤ |(p i).valMinAbs| :=
    centered_cast_abs_le (p i)
  have hi' : |(((foldMomentum p : TorusSite N) i).valMinAbs : ℝ)| ≤ |((p i).valMinAbs : ℝ)| := by
    exact_mod_cast hi
  rw [← sq_abs, ← sq_abs (2 * Real.pi * ((p i).valMinAbs : ℝ) / N)]
  simp only [abs_div, abs_mul, abs_of_nonneg Real.pi_pos.le,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  gcongr

/-- If a centered fine index differs from the centered coarse representative,
at least one rescaled momentum component has size at least π. -/
public theorem exports_offcenter_momNorm_le (p : TorusSite (s * N))
    (h : ∃ i, (p i).valMinAbs ≠ ((foldMomentum p : TorusSite N) i).valMinAbs) :
    Real.pi ≤ (s : ℝ) * momNorm p := by
  obtain ⟨i, hi⟩ := h
  apply le_of_sq_le_sq _ (by unfold momNorm; positivity)
  rw [scaled_momNorm_sq]
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hcoord : (N : ℝ) ≤ 2 * |((p i).valMinAbs : ℝ)| := by
    exact_mod_cast centered_different hi
  have hangle : Real.pi ≤ |2 * Real.pi * ((p i).valMinAbs : ℝ) / N| := by
    rw [abs_div, abs_of_pos hn, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact (le_div_iff₀ hn).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hcoord Real.pi_pos.le])
  calc
    _ ≤ (2 * Real.pi * ((p i).valMinAbs : ℝ) / N) ^ 2 := by
      rw [← sq_abs (2 * Real.pi * ((p i).valMinAbs : ℝ) / N)]
      exact pow_le_pow_left₀ Real.pi_pos.le hangle 2
    _ ≤ _ := Finset.single_le_sum (f := fun j : Fin 4 => (2 * Real.pi * ((p j).valMinAbs : ℝ) / N) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The off-center aliases have dispersion at least (4/s^2). -/
public theorem exports_offcenter_omega (p : TorusSite (s * N))
    (h : ∃ i, (p i).valMinAbs ≠ ((foldMomentum p : TorusSite N) i).valMinAbs) :
    4 ≤ (s : ℝ) ^ 2 * omegaSymbol (torusMomentum p) := by
  have hp := pow_le_pow_left₀ Real.pi_pos.le (exports_offcenter_momNorm_le p h) 2
  rw [mul_pow] at hp
  calc
    4 = (4 / Real.pi ^ 2) * Real.pi ^ 2 := by field_simp [Real.pi_ne_zero]
    _ ≤ (4 / Real.pi ^ 2) * ((s : ℝ) ^ 2 * momNorm p ^ 2) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (s : ℝ) ^ 2 * ((4 / Real.pi ^ 2) * momNorm p ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exports_omega_bounds p).1 (sq_nonneg _)

/-- Every fine alias has dispersion bounded below by the squared folded
momentum at its coarse scale. -/
public theorem exports_fold_omega (p : TorusSite (s * N)) :
    (4 / Real.pi ^ 2) * momNorm (foldMomentum p : TorusSite N) ^ 2 ≤
      (s : ℝ) ^ 2 * omegaSymbol (torusMomentum p) := by
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) (exports_fold_momNorm_le p) 2
  rw [mul_pow] at hp
  calc
    _ ≤ (4 / Real.pi ^ 2) * ((s : ℝ) ^ 2 * momNorm p ^ 2) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (s : ℝ) ^ 2 * ((4 / Real.pi ^ 2) * momNorm p ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exports_omega_bounds p).1 (sq_nonneg _)

end Phi44.Proofs
