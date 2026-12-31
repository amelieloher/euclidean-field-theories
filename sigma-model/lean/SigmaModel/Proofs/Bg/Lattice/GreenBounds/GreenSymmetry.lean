module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.PlaneSlice
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.CenteredLattice
public import SigmaModel.Proofs.Bg.Kernels.Fourier.TorusFourier

/-!
# Square symmetries and the Green increments at the origin

The exact one-step values and reflection symmetry give the centered second
differences used in L2595–L2598.
-/

public section

open MeasureTheory Set

namespace SigmaModel.Bg.GreenBounds

@[expose] def swapCoords {A : Type*} (x : Fin 2 → A) : Fin 2 → A := ![x 1, x 0]


theorem planeGreen_swapCoords (x : Lattice) : planeGreen (swapCoords x) = planeGreen x := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap (0 : Fin 2) 1)
  have he (u : Fin 2 → ℝ) : e u = swapCoords u := by
    ext i
    fin_cases i <;> simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, swapCoords]
  have hpres : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft _ (Equiv.swap (0 : Fin 2) 1)
  have hpre : e ⁻¹' unitMomentumCube = unitMomentumCube := by
    ext u
    simp only [mem_preimage, he, unitMomentumCube, mem_Icc, Pi.le_def, Fin.forall_fin_two,
      swapCoords, Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  have hi (u : Fin 2 → ℝ) : planeGreenIntegrand x (e u) =
      planeGreenIntegrand (swapCoords x) u := by
    rw [he]
    simp only [planeGreenIntegrand, latticeOmega, Fin.sum_univ_two, swapCoords,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    · congr 1
      congr 1
      ring
    · ring
  have hM : MeasurableSet unitMomentumCube := measurableSet_Icc
  have hI :=
    (hpres.restrict_preimage hM).integral_comp e.measurableEmbedding (planeGreenIntegrand x)
  rw [hpre] at hI
  simpa only [hi, planeGreen] using hI

theorem planeGreen_reflect_first (x : Lattice) : planeGreen ![-x 0, x 1] = planeGreen x := by
  rw [planeGreen_eq_slice, planeGreen_eq_slice]
  simp

theorem planeGreen_reflect_second (x : Lattice) : planeGreen ![x 0, -x 1] = planeGreen x := by
  rw [← planeGreen_swapCoords ![x 0, -x 1], ← planeGreen_swapCoords x]
  exact planeGreen_reflect_first (swapCoords x)

private theorem planeGreen_zero : planeGreen 0 = 0 := by
  simp [planeGreen, planeGreenIntegrand]

private theorem latticeOmega_pos_of_mem_cube (u : Fin 2 → ℝ) (hu : u ∈ unitMomentumCube)
    (hu₀ : u ≠ 0) : 0 < latticeOmega (fun i => 2 * Real.pi * u i) := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu₀ (funext h)
  let p (j : Fin 2) := 2 * Real.pi * u j
  have hp : |p i| ≤ Real.pi := by
    dsimp [p]
    rw [abs_mul, abs_of_pos (by positivity)]
    have hv : |u i| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hu.1 i], hu.2 i⟩
    have h := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2 * Real.pi by positivity)
    linarith only [h]
  have hsin : Real.sin (p i / 2) ≠ 0 := by
    intro h
    have ht := abs_le_pi_mul_sin_half hp
    rw [h, abs_zero, mul_zero] at ht
    have hp₀ := abs_eq_zero.mp (le_antisymm ht (abs_nonneg _))
    exact (mul_ne_zero (by positivity) hi) hp₀
  have ht : 4 * Real.sin (p i / 2) ^ 2 ≤ latticeOmega p :=
    Finset.single_le_sum (f := fun j => 4 * Real.sin (p j / 2) ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)
  exact lt_of_lt_of_le (by positivity) ht

private theorem planeGreenIntegrand_step (i : Fin 2) (u : Fin 2 → ℝ) :
    planeGreenIntegrand (latticeStep i) u =
      (-2 * Real.sin (2 * Real.pi * u i / 2) ^ 2) /
        latticeOmega (fun j => 2 * Real.pi * u j) := by
  unfold planeGreenIntegrand latticeStep
  dsimp only
  have h : (∑ j, 2 * Real.pi * u j * (Pi.single (M := fun _ => ℤ) i 1 j : ℝ)) =
      2 * Real.pi * u i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [h]
  have he := Real.cos_two_mul_eq_one_sub (2 * Real.pi * u i / 2)
  rw [show 2 * (2 * Real.pi * u i / 2) = 2 * Real.pi * u i by ring] at he
  rw [he]
  ring

private theorem planeGreen_steps_sum : planeGreen (latticeStep 0) +
    planeGreen (latticeStep 1) = -(1 / 2 : ℝ) := by
  unfold planeGreen
  rw [← integral_add (planeGreenIntegrand_integrable _) (planeGreenIntegrand_integrable _)]
  have hI : (∫ _ : Fin 2 → ℝ in unitMomentumCube, -(1 / 2 : ℝ)) = -(1 / 2 : ℝ) := by
    rw [setIntegral_const, measureReal_def, unitMomentumCube, Real.volume_Icc_pi]
    norm_num
  rw [← hI]
  apply integral_congr_ae
  have hne : ∀ᵐ u ∂(volume.restrict unitMomentumCube : Measure (Fin 2 → ℝ)), u ≠ 0 :=
    ae_restrict_of_ae (Measure.ae_ne volume 0)
  filter_upwards [hne, ae_restrict_mem (measurableSet_Icc : MeasurableSet unitMomentumCube)]
    with u hu hU
  simp only [planeGreenIntegrand_step, ← add_div]
  have hp := latticeOmega_pos_of_mem_cube u hU hu
  rw [div_eq_iff hp.ne', latticeOmega, Fin.sum_univ_two]
  ring

/-- The plane Green increment at zero is the same on each of the four incident edges. -/
theorem planeGreen_at_signedStep (u : Fin 2 × Bool) :
    planeGreen (signedStep u) - planeGreen 0 = -(1 / 4 : ℝ) := by
  have hswap : swapCoords (latticeStep 0) = latticeStep 1 := by
    ext i
    fin_cases i <;> simp [swapCoords, latticeStep]
  have h := planeGreen_swapCoords (latticeStep 0)
  rw [hswap] at h
  have hp₀ : planeGreen (latticeStep 0) = -(1 / 4 : ℝ) :=
    by linarith only [h, planeGreen_steps_sum]
  have hp₁ : planeGreen (latticeStep 1) = -(1 / 4 : ℝ) :=
    by linarith only [h, planeGreen_steps_sum]
  have hn₀ : planeGreen (-latticeStep 0) = planeGreen (latticeStep 0) := by
    have he : -latticeStep 0 = ![-latticeStep 0 0, latticeStep 0 1] := by
      ext i
      fin_cases i <;> simp [latticeStep]
    rw [he, planeGreen_reflect_first]
  have hn₁ : planeGreen (-latticeStep 1) = planeGreen (latticeStep 1) := by
    have he : -latticeStep 1 = ![latticeStep 1 0, -latticeStep 1 1] := by
      ext i
      fin_cases i <;> simp [latticeStep]
    rw [he, planeGreen_reflect_second]
  rcases u with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [signedStep, planeGreen_zero, hn₀, hn₁, hp₀, hp₁]

private theorem torusGreen_full (s : ℕ) [NeZero s] (x : Site s s) :
    torusGreen x = ((s : ℝ) * s)⁻¹ *
      ∑ k : Site s s, (rectWave k x).re / latticeOmega (torusMomentum k) := by
  classical
  have h0 : torusMomentum (0 : Site s s) = 0 := by ext i; fin_cases i <;> simp [torusMomentum]
  unfold torusGreen
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Site s s))]
  simp [h0, latticeOmega]

theorem torusGreen_swap (s : ℕ) [NeZero s] (x : Site s s) :
    torusGreen (x.2, x.1) = torusGreen x := by
  rw [torusGreen_full, torusGreen_full]
  congr 1
  refine Fintype.sum_equiv (Equiv.prodComm (ZMod s) (ZMod s)) _ _ fun k => ?_
  change (rectWave k (x.2, x.1)).re / latticeOmega (torusMomentum k) =
    (rectWave (k.2, k.1) x).re / latticeOmega (torusMomentum (k.2, k.1))
  simp only [rectWave, torusMomentum, latticeOmega, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [mul_comm (ZMod.stdAddChar (k.1 * x.2)), add_comm]

private theorem sine_sq_abs (t : ℝ) : Real.sin |t| ^ 2 = Real.sin t ^ 2 := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, Real.sin_neg, neg_sq]

private theorem latticeOmega_reflect_first (s : ℕ) [NeZero s] (k : Site s s) :
    latticeOmega (torusMomentum (-k.1, k.2)) = latticeOmega (torusMomentum k) := by
  simp only [latticeOmega, torusMomentum, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  congr 1
  let d (a : ZMod s) := 2 * Real.pi * (a.valMinAbs : ℝ) / (s : ℝ) / 2
  change 4 * Real.sin (d (-k.1)) ^ 2 = 4 * Real.sin (d k.1) ^ 2
  have he : |d (-k.1)| = |d k.1| := by
    simp only [d, abs_div, abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs,
      ZMod.natAbs_valMinAbs_neg, Int.cast_natCast]
  rw [← sine_sq_abs (d (-k.1)), ← sine_sq_abs (d k.1), he]

theorem torusGreen_reflect_first (s : ℕ) [NeZero s] (x : Site s s) :
    torusGreen (-x.1, x.2) = torusGreen x := by
  rw [torusGreen_full, torusGreen_full]
  congr 1
  refine Fintype.sum_equiv ((Equiv.neg (ZMod s)).prodCongr (Equiv.refl (ZMod s))) _ _ fun k => ?_
  change (rectWave k (-x.1, x.2)).re / latticeOmega (torusMomentum k) =
    (rectWave (-k.1, k.2) x).re / latticeOmega (torusMomentum (-k.1, k.2))
  rw [latticeOmega_reflect_first]
  simp only [rectWave, mul_neg, neg_mul]

theorem torusGreen_reflect_second (s : ℕ) [NeZero s] (x : Site s s) :
    torusGreen (x.1, -x.2) = torusGreen x := by
  rw [← torusGreen_swap s (x.1, -x.2), ← torusGreen_swap s x]
  exact torusGreen_reflect_first s (x.2, x.1)

private theorem torusOmega_pos (s : ℕ) [NeZero s] (k : Site s s) (hk : k ≠ 0) :
    0 < latticeOmega (torusMomentum k) := by
  let u (i : Fin 2) : ℝ := (centeredSite k i : ℝ) / s
  have hu : u ∈ unitMomentumCube := by
    have h (i : Fin 2) : |u i| ≤ 1 / 2 := by
      dsimp [u]
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s),
        div_le_iff₀ (by exact_mod_cast NeZero.pos s)]
      linarith only [abs_centeredSite_coord s k i]
    exact ⟨fun i => by linarith [(abs_le.mp (h i)).1], fun i => (abs_le.mp (h i)).2⟩
  have hu₀ : u ≠ 0 := by
    intro he
    apply hk
    have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
    have hh (i : Fin 2) : centeredSite k i = 0 := by
      have hi := congrFun he i
      change (centeredSite k i : ℝ) / s = 0 at hi
      exact_mod_cast (div_eq_zero_iff.mp hi).resolve_right hs
    rw [← reduce_centeredSite s k, show centeredSite k = 0 from funext hh, map_zero]
  have he : (fun i => 2 * Real.pi * u i) = torusMomentum k := by
    funext i
    fin_cases i <;> simp [u, centeredSite, torusMomentum, mul_div_assoc]
  rw [← he]
  exact latticeOmega_pos_of_mem_cube u hu hu₀

private theorem rectWave_re_step (s : ℕ) [NeZero s] (k : Site s s) (i : Fin 2) :
    (rectWave k (step s s i)).re = Real.cos (torusMomentum k i) := by
  have hstep : reduceSite s s (latticeStep i) = step s s i := by
    fin_cases i <;> simp [latticeStep, reduceSite, step]
  rw [← hstep]
  have hw := (TorusFourier.proof s s).1 k (latticeStep i)
  change rectWave k (reduceSite s s (latticeStep i)) = _ at hw
  rw [hw]
  have he : (∑ j, (torusMomentum k j : ℂ) * (latticeStep i j : ℂ)) =
      (torusMomentum k i : ℂ) := by
    unfold latticeStep
    classical
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [latticeWave, he, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

private theorem torus_steps_sum (s : ℕ) [NeZero s] :
    (torusGreen (step s s 0) - torusGreen (0 : Site s s)) +
      (torusGreen (step s s 1) - torusGreen (0 : Site s s)) =
      -(1 - ((s : ℝ) ^ 2)⁻¹) / 2 := by
  classical
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have hzero (k : Site s s) : (rectWave k (0 : Site s s)).re = 1 := by simp [rectWave]
  unfold torusGreen
  simp only [rectWave_re_step, hzero, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  have hterm (k : Site s s) (hk : k ∈ Finset.univ.erase (0 : Site s s)) :
      (Real.cos (torusMomentum k 0) / latticeOmega (torusMomentum k) -
        1 / latticeOmega (torusMomentum k)) +
      (Real.cos (torusMomentum k 1) / latticeOmega (torusMomentum k) -
        1 / latticeOmega (torusMomentum k)) = -(1 / 2 : ℝ) := by
    have hω := torusOmega_pos s k (Finset.ne_of_mem_erase hk)
    rw [← sub_div, ← sub_div, ← add_div, div_eq_iff hω.ne', latticeOmega, Fin.sum_univ_two]
    have h (t : ℝ) : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      convert Real.cos_two_mul_eq_one_sub (t / 2) using 2; ring
    rw [h, h]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, ZMod.card]
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (NeZero.ne s) (NeZero.ne s)))]
  push_cast
  field_simp

/-- The torus increment at zero has the exact mean-zero correction. -/
theorem torusGreen_at_signedStep (s : ℕ) [NeZero s] (u : Fin 2 × Bool) :
    torusGreen (reduceSite s s (signedStep u)) - torusGreen (0 : Site s s) =
      -(1 - ((s : ℝ) ^ 2)⁻¹) / 4 := by
  have he := torusGreen_swap s (step s s 0)
  change torusGreen (step s s 1) = torusGreen (step s s 0) at he
  have h₀ : torusGreen (step s s 0) - torusGreen (0 : Site s s) =
      -(1 - ((s : ℝ) ^ 2)⁻¹) / 4 := by linarith only [he, torus_steps_sum s]
  have h₁ : torusGreen (step s s 1) - torusGreen (0 : Site s s) =
      -(1 - ((s : ℝ) ^ 2)⁻¹) / 4 := by rwa [he]
  have hn₀ : torusGreen (-step s s 0) = torusGreen (step s s 0) :=
    by simpa [step] using torusGreen_reflect_first s (step s s 0)
  have hn₁ : torusGreen (-step s s 1) = torusGreen (step s s 1) :=
    by simpa [step] using torusGreen_reflect_second s (step s s 1)
  have hstep (i : Fin 2) : reduceSite s s (latticeStep i) = step s s i := by
    fin_cases i <;> simp [latticeStep, reduceSite, step]
  rcases u with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [signedStep, hstep, hn₀, hn₁, h₀, h₁]

end SigmaModel.Bg.GreenBounds
