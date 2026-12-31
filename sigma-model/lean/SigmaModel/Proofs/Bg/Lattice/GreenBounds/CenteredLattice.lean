module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.RadiusSummability

/-!
# Centered square representatives and the nonzero Poisson translates

At L2578 a nonzero translate of a centered representative has radius
at least a fixed multiple of the period times the radius of the translation.
-/

public section

namespace SigmaModel.Bg.GreenBounds

theorem reduce_centeredSite (s : ℕ) [NeZero s] (x : Site s s) :
    reduceSite s s (centeredSite x) = x := by
  rcases x with ⟨x, y⟩
  simp [reduceSite, centeredSite]

theorem abs_centeredSite_coord (s : ℕ) [NeZero s] (x : Site s s) (i : Fin 2) :
    |(centeredSite x i : ℝ)| ≤ (s : ℝ) / 2 := by
  have hv (a : ZMod s) : |(a.valMinAbs : ℝ)| ≤ (s : ℝ) / 2 := by
    have h : 2 * a.valMinAbs.natAbs ≤ s := by
      have := ZMod.natAbs_valMinAbs_le a
      omega
    have hr : 2 * (a.valMinAbs.natAbs : ℝ) ≤ (s : ℝ) := by exact_mod_cast h
    calc
      _ = ((|a.valMinAbs| : ℤ) : ℝ) := Int.cast_abs.symm
      _ = (a.valMinAbs.natAbs : ℝ) := by rw [Int.abs_eq_natAbs, Int.cast_natCast]
      _ ≤ _ := by linarith
  fin_cases i
  · exact hv x.1
  · exact hv x.2

theorem latticeRadius_sq (x : Lattice) :
    latticeRadius x ^ 2 = ∑ i, (x i : ℝ) ^ 2 := by
  simp [latticeRadius, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

theorem latticeRadius_ge_one {x : Lattice} (hx : x ≠ 0) : 1 ≤ latticeRadius x := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  have hi' : (1 : ℝ) ≤ |(x i : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |x i| from Int.one_le_abs hi)
  exact hi'.trans (abs_coord_le_latticeRadius x i)

theorem latticeRadius_centeredSite_le (s : ℕ) [NeZero s] (x : Site s s) :
    latticeRadius (centeredSite x) ≤ (s : ℝ) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg s) ?_
  rw [latticeRadius_sq, Fin.sum_univ_two]
  have h (i : Fin 2) : (centeredSite x i : ℝ) ^ 2 ≤ ((s : ℝ) / 2) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_centeredSite_coord s x i) 2
  nlinarith only [h 0, h 1, sq_nonneg (s : ℝ)]

private theorem abs_centered_translate {s : ℝ} {p : ℝ} (hs : 0 ≤ s)
    (hp : |p| ≤ s / 2) (m : ℤ) : s / 2 * |(m : ℝ)| ≤ |p + s * (m : ℝ)| := by
  by_cases hm : m = 0
  · simp [hm, abs_nonneg]
  have hm' : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |m| from Int.one_le_abs hm)
  have h := abs_sub_abs_le_abs_sub (s * (m : ℝ)) (-p)
  rw [abs_neg, abs_mul, abs_of_nonneg hs, sub_neg_eq_add, add_comm] at h
  nlinarith only [h, hp, mul_le_mul_of_nonneg_left hm' hs]

/-- An alias at a nonzero period translate is separated from the origin. -/
theorem latticeRadius_period_translate (s : ℕ) [NeZero s] (x : Site s s)
    (m : Lattice) (hm : m ≠ 0) :
    (s : ℝ) / 4 * (1 + latticeRadius m) ≤
      latticeRadius (centeredSite x + (s : ℤ) • m) := by
  suffices (s : ℝ) / 2 * latticeRadius m ≤
      latticeRadius (centeredSite x + (s : ℤ) • m) by
    nlinarith only [this, mul_le_mul_of_nonneg_left (latticeRadius_ge_one hm) (Nat.cast_nonneg s)]
  refine le_of_pow_le_pow_left₀ two_ne_zero (latticeRadius_nonneg _) ?_
  rw [mul_pow, latticeRadius_sq, latticeRadius_sq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := abs_centered_translate (Nat.cast_nonneg s) (abs_centeredSite_coord s x i) (m i)
  have hh := pow_le_pow_left₀ (by positivity) hi 2
  change _ ≤ ((centeredSite x i + (s : ℤ) * m i : ℤ) : ℝ) ^ 2
  simpa only [mul_pow, sq_abs, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hh

/-- The Poisson residue class is indexed by integer multiples of the period. -/
noncomputable def centeredResidueEquiv (s : ℕ) [NeZero s] (x : Site s s) :
    Lattice ≃ {z : Lattice // reduceSite s s z = x} := by
  let F (m : Lattice) : {z : Lattice // reduceSite s s z = x} :=
    ⟨centeredSite x + (s : ℤ) • m, by
      rw [map_add, reduce_centeredSite]
      have h : reduceSite s s ((s : ℤ) • m) = 0 := by
        change ((((s : ℤ) * m 0 : ℤ) : ZMod s),
          (((s : ℤ) * m 1 : ℤ) : ZMod s)) = (0, 0)
        simp
      rw [h, add_zero]⟩
  have hs : (s : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne s
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro m n hmn
    have h := add_left_cancel (congrArg Subtype.val hmn)
    ext i
    apply mul_left_cancel₀ hs
    exact congrFun h i
  · rintro ⟨z, hz⟩
    have hr : reduceSite s s (z - centeredSite x) = 0 := by
      rw [map_sub, hz, reduce_centeredSite, sub_self]
    have hi (i : Fin 2) : ∃ a : ℤ, z i - centeredSite x i = s * a := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ s).mp
      fin_cases i
      · exact congrArg Prod.fst hr
      · exact congrArg Prod.snd hr
    choose m hm using hi
    refine ⟨m, Subtype.ext (funext fun i => ?_)⟩
    change centeredSite x i + (s : ℤ) * m i = z i
    exact eq_of_sub_eq_zero (by linarith only [hm i])

@[simp]
theorem centeredResidueEquiv_apply_val (s : ℕ) [NeZero s] (x : Site s s) (m : Lattice) :
    ((centeredResidueEquiv s x m).1 : Lattice) = centeredSite x + (s : ℤ) • m := by
  unfold centeredResidueEquiv
  rfl

end SigmaModel.Bg.GreenBounds
