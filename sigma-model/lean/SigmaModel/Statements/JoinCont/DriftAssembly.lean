module

public import SigmaModel.Statements.JoinCont.MeanAssembly

/-! # C2 drift, P2:L4162–4171
Combine the integrated and one-spin means into the time-shift estimate.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace SigmaModel

open JoinContMean

private theorem annulus_open (a b : ℝ) : IsOpen (joinContAnnulus a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem joinContPotentialTaylor_of_parts (hs : JoinContStepRegular.Stmt)
    (hE : JoinContEnergyMean.Stmt) (hT : JoinContTraceMean.Stmt) (hW : JoinContWeightMean.Stmt) :
    JoinContPotentialTaylor.Stmt := by
  intro R α ν A ρ s B t hα hν hA hs0 hB ht hρR v c χ hv hχ' hχ01 _ hχ1
  obtain ⟨_, _, hs⟩ := hs
  obtain ⟨C₁, hC₁, hE⟩ := hE
  have hχ : ContDiff ℝ 2 χ := contDiff_infty.1 hχ' 2
  set k := 4 * Real.sqrt 2 / α with hk
  have hk0 : 0 ≤ k := by positivity
  set X := ∫ x in joinContDisk R, ‖fderiv ℝ χ x‖ ^ 2 with hX
  have hX0 : 0 ≤ X := integral_nonneg fun x => by positivity
  have hR2 : Real.exp ρ < R + 2 := by
    have : Real.exp ρ < Real.exp (ρ + 4 * s) := Real.exp_lt_exp.2 (by linarith)
    linarith
  -- on the band the gradient of the cutoff vanishes
  have hband : ∀ x ∈ joinContBand ρ s, χ x = 1 ∧ fderiv ℝ χ x = 0 := by
    intro x hx
    refine ⟨hχ1 x (subset_closure hx), ?_⟩
    have : χ =ᶠ[nhds x] fun _ => 1 := by
      filter_upwards [(annulus_open _ _).mem_nhds hx] with y hy using hχ1 y (subset_closure hy)
    rw [this.fderiv_eq]; simp
  have hbR : joinContBand ρ s ⊆ joinContDisk R := by
    intro x hx; simp only [joinContDisk, Metric.mem_closedBall, dist_zero_right]; linarith [hx.2]
  have hcirc : ∀ θ, χ (joinPolar ρ θ) = 1 ∧ fderiv ℝ χ (joinPolar ρ θ) = 0 := by
    intro θ
    have hn : ‖joinPolar ρ θ‖ = Real.exp ρ := by
      simp [joinPolar, norm_smul, EuclideanSpace.norm_eq]
    exact hband _ ⟨by rw [hn]; exact Real.exp_lt_exp.2 (by linarith),
      by rw [hn]; exact Real.exp_lt_exp.2 (by linarith)⟩
  refine ⟨2 * k * X + 16 * Real.pi * A, by positivity, ?_⟩
  intro η hη hη1
  obtain ⟨C₃, hC₃, hT⟩ := hT η hη hη1
  obtain ⟨C₂, hC₂, hW⟩ := hW t η ht hη hη1
  set Ev := joinContEnergy v (joinContDisk R) with hEv
  have hEv0 : 0 ≤ Ev := joinCont_energy_nonneg _ _
  -- uniform bounds on the sublevel
  set L := 256 * B * (1 + Ev / α) with hL
  set L' := 1024 * s * B * (1 + Ev / α) with hL'
  set Ctot := C₁ / α * (α + Ev + X) + k * X * C₂ + 2 * A * C₃ * (1 + L) +
    (C₃ * L / (16 * B) + C₁ * L' / (64 * s * B)) / 16 with hCtot
  have hEα : 0 ≤ Ev / α := by positivity
  have hL0 : 0 ≤ L := by positivity
  have hL0' : 0 ≤ L' := by positivity
  have hCtot0 : 0 ≤ Ctot := by positivity
  refine ⟨C₃ + Ctot, by linarith, ?_⟩
  intro q hq T hTt hpot ε hε hεT
  have hreg1 : ∀ a τ, JoinContRegular R (joinContStep q c χ a τ) :=
    fun a τ => (hs R q hq c χ hχ hχ01 a).2.1 τ
  have hC4 : 1 ≤ C₃ + Ctot := by linarith
  have hε1 : ε ≤ 1 := hε.2.trans (by rw [div_le_one (by linarith)]; exact hC4)
  have hε3 : ε ≤ 1 / C₃ := hε.2.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hε' : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1, hε1⟩
  set h := ε ^ 2 / 6 with hh
  have hh0 : 0 ≤ h := by positivity
  have hh1 : h ≤ 1 / 6 := by rw [hh]; have := pow_le_one₀ (n := 2) hε.1 hε1; linarith
  have hTh : 0 ≤ T - h := by linarith
  have e3 : 0 ≤ ε ^ 3 := by have := hε.1; positivity
  -- names
  set Eq := joinContEnergy q (joinContDisk R) with hEq
  set bd := joinContEnergy q (joinContBand ρ s) with hbd
  set tr := joinTraceEnergy q ρ with htr
  set df := joinTraceDefect q c ρ η with hdf
  have hEq0 : 0 ≤ Eq := joinCont_energy_nonneg _ _
  have hbd0 : 0 ≤ bd := joinCont_energy_nonneg _ _
  have htr0 : 0 ≤ tr := intervalIntegral.integral_nonneg (by positivity) fun θ _ => by positivity
  have hdf0 : 0 ≤ df := intervalIntegral.integral_nonneg (by positivity) fun θ _ => by positivity
  set D := ∫ x in joinContDisk R, k * ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) T *
      Real.sqrt (joinDefect c (q x) + η) with hD
  have hD0 : 0 ≤ D := integral_nonneg fun x => by
    have := (weight_bd (χ x) hTt.1).1; positivity
  have hpot' : (Eq - Ev + ν) / α + D + A * Real.exp (-T) * df +
      (tr / (16 * B) + bd / (64 * s * B)) / 16 ≤ 1 := hpot
  have n1 : 0 ≤ A * Real.exp (-T) * df := by positivity
  have n2 : 0 ≤ tr / (16 * B) := by positivity
  have n3 : 0 ≤ bd / (64 * s * B) := by positivity
  have n4 : (Eq - Ev + ν) / α = Eq / α - Ev / α + ν / α := by ring
  have n5 : 0 ≤ Eq / α := by positivity
  have n6 : 0 ≤ ν / α := by positivity
  have bE : Eq ≤ α + Ev := by
    have : (Eq - Ev + ν) / α ≤ 1 := by linarith
    rw [div_le_one hα] at this; linarith
  have bt : tr ≤ L := by
    have : tr / (16 * B) ≤ 16 * (1 + Ev / α) := by linarith
    rw [div_le_iff₀ (by positivity)] at this; rw [hL]; linarith
  have bb : bd ≤ L' := by
    have : bd / (64 * s * B) ≤ 16 * (1 + Ev / α) := by linarith
    rw [div_le_iff₀ (by positivity)] at this; rw [hL']; linarith
  -- the four means
  have mb : MeasurableSet (joinContBand ρ s) := (annulus_open _ _).measurableSet
  have m1 := (hE R q hq c χ hχ hχ01 (joinContDisk R) Metric.isClosed_closedBall.measurableSet
    Subset.rfl).1 ε hε'
  have m2 := (hE R q hq c χ hχ hχ01 (joinContBand ρ s) mb hbR).1 ε hε'
  have z1 : (∫ x in joinContBand ρ s, ‖fderiv ℝ χ x‖ ^ 2) = 0 := by
    rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) mb
      fun x hx => by simp [(hband x hx).2]]; simp
  have z2 : (∫ x in joinContBand ρ s, 4 * Real.sqrt 2 * ‖fderiv ℝ χ x‖ ^ 2 *
      Real.sqrt (joinDefect c (q x))) = 0 := by
    rw [setIntegral_congr_fun (g := fun _ => (0 : ℝ)) mb
      fun x hx => by simp [(hband x hx).2]]; simp
  simp only [z1, z2, mul_zero, add_zero] at m2
  obtain ⟨m3, m4⟩ := hT R ρ hR2 q hq c χ hχ hχ01 hcirc ε ⟨hε.1, hε3⟩
  -- the density term
  set F := ∫ x in joinContDisk R, k * ‖fderiv ℝ χ x‖ ^ 2 * Real.sqrt (joinDefect c (q x) + η)
    with hF
  have hsub : joinContDisk R ⊆ joinContRegion R := Metric.closedBall_subset_ball (by linarith)
  have hd : Continuous fun x => ‖fderiv ℝ χ x‖ ^ 2 :=
    (hχ.continuous_fderiv (by norm_num)).norm.pow 2
  have iF : IntegrableOn (fun x => k * ‖fderiv ℝ χ x‖ ^ 2 * Real.sqrt (joinDefect c (q x) + η))
      (joinContDisk R) := ((continuousOn_const.mul hd.continuousOn).mul
        ((defect_contOn hq c η).mono hsub)).integrableOn_compact (isCompact_closedBall _ _)
  have iX : IntegrableOn (fun x => ‖fderiv ℝ χ x‖ ^ 2) (joinContDisk R) :=
    hd.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have iD := dens_int (η := η) (k := k) hTt.1 hq c hχ
  have m5 : joinMean (fun a τ => ∫ x in joinContDisk R, k * ‖fderiv ℝ χ x‖ ^ 2 *
      joinTimeWeight (χ x) (T - h) * Real.sqrt (joinDefect c (joinContStep q c χ a τ x) + η)) ε ≤
      D - h * F + (ε ^ 2 / 3 * Real.sqrt η + C₂ * ε ^ 3) * (k * X) := by
    have iS : ∀ a τ, IntegrableOn (fun x => k * ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) (T - h) *
        Real.sqrt (joinDefect c (joinContStep q c χ a τ x) + η)) (joinContDisk R) :=
      fun a τ => dens_int hTh (hreg1 a τ) c hχ
    rw [mean_integral _ ε iS]
    have iM : IntegrableOn (fun x => joinMean (fun a τ => k * ‖fderiv ℝ χ x‖ ^ 2 *
          joinTimeWeight (χ x) (T - h) * Real.sqrt (joinDefect c (joinContStep q c χ a τ x) + η)) ε)
        (joinContDisk R) := by
      unfold joinMean
      exact (integrable_finsetSum _ fun a _ => (iS a ε).add (iS a (-ε))).div_const _
    have iG : IntegrableOn (fun x => (k * ‖fderiv ℝ χ x‖ ^ 2 * joinTimeWeight (χ x) T *
        Real.sqrt (joinDefect c (q x) + η) -
        h * (k * ‖fderiv ℝ χ x‖ ^ 2 * Real.sqrt (joinDefect c (q x) + η))) +
        ((ε ^ 2 / 3 * Real.sqrt η + C₂ * ε ^ 3) * k) * ‖fderiv ℝ χ x‖ ^ 2) (joinContDisk R) :=
      (iD.sub (iF.const_mul h)).add (iX.const_mul _)
    refine (setIntegral_mono_on iM iG Metric.isClosed_closedBall.measurableSet fun x hx => ?_).trans
      (le_of_eq ?_)
    · have hx1 : ‖q x‖ = 1 := hq.2 x (hsub hx)
      have hxs : ∀ a τ, joinContStep q c χ a τ x =
          joinCurve c ⟨q x, by simpa [Metric.mem_sphere, dist_zero_right] using hx1⟩ a (χ x) τ :=
        fun a τ => by unfold joinContStep; rw [dite_eq_left hx1]
      have w := hW c ⟨q x, by simpa [Metric.mem_sphere, dist_zero_right] using hx1⟩ (χ x) (hχ01 x)
        T hTt ε hε' hεT
      simp only [hxs, mean_mul]
      simp only at w
      have p0 : 0 ≤ k * ‖fderiv ℝ χ x‖ ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left w p0
      rw [mul_assoc]
      refine this.trans (le_of_eq ?_)
      rw [hh]; ring
    · refine (integral_add (iD.sub (iF.const_mul h)) (iX.const_mul _)).trans ?_
      refine (congrArg₂ (· + ·) (integral_sub iD (iF.const_mul h)) rfl).trans ?_
      show _ - _ + _ = _
      rw [integral_const_mul, integral_const_mul, ← hD, ← hF, ← hX]; ring
  rw [← hh] at m1 m4
  -- the energy drift is paid by F
  have m6 : (∫ x in joinContDisk R, 4 * Real.sqrt 2 * ‖fderiv ℝ χ x‖ ^ 2 *
      Real.sqrt (joinDefect c (q x))) ≤ α * F := by
    rw [hF, ← integral_const_mul]
    refine setIntegral_mono_on ?_ (iF.const_mul α) Metric.isClosed_closedBall.measurableSet
      fun x _ => ?_
    · have := (((continuousOn_const (c := 4 * Real.sqrt 2)).mul hd.continuousOn).mul
        ((defect_contOn hq c 0).mono hsub)).integrableOn_compact (μ := volume)
        (isCompact_closedBall (0 : E2) R)
      simp only [add_zero] at this; exact this
    · rw [hk]
      calc _ ≤ 4 * Real.sqrt 2 * ‖fderiv ℝ χ x‖ ^ 2 * Real.sqrt (joinDefect c (q x) + η) := by
            gcongr; linarith
        _ = _ := by field_simp
  -- the circle terms
  have m7 : A * Real.exp (-(T - h)) * joinMean (fun a τ => joinTraceDefect (joinContStep q c χ a τ)
      c ρ η) ε ≤ A * Real.exp (-T) * df + 2 * A * (h * (8 * Real.pi * Real.sqrt η) +
        C₃ * ε ^ 3 * (1 + L)) := by
    have x1 : Real.exp (-(T - h)) = Real.exp (-T) * Real.exp h := by rw [← Real.exp_add]; ring_nf
    have x2 : Real.exp h * (1 - h) ≤ 1 := by
      have := Real.add_one_le_exp (-h)
      calc Real.exp h * (1 - h) ≤ Real.exp h * Real.exp (-h) := by gcongr; linarith
        _ = 1 := by rw [← Real.exp_add]; simp
    have x3 : Real.exp (-(T - h)) ≤ 2 := by
      have : Real.exp (-(T - h)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have r0 : 0 ≤ h * (8 * Real.pi * Real.sqrt η) + C₃ * ε ^ 3 * (1 + L) := by positivity
    have x4 : joinMean (fun a τ => joinTraceDefect (joinContStep q c χ a τ) c ρ η) ε ≤
        (1 - h) * df + (h * (8 * Real.pi * Real.sqrt η) + C₃ * ε ^ 3 * (1 + L)) := by
      have : C₃ * ε ^ 3 * (1 + tr) ≤ C₃ * ε ^ 3 * (1 + L) := by gcongr
      linarith
    calc _ ≤ A * Real.exp (-(T - h)) * ((1 - h) * df + (h * (8 * Real.pi * Real.sqrt η) +
          C₃ * ε ^ 3 * (1 + L))) := by gcongr
      _ = A * Real.exp (-T) * df * (Real.exp h * (1 - h)) + A * Real.exp (-(T - h)) *
          (h * (8 * Real.pi * Real.sqrt η) + C₃ * ε ^ 3 * (1 + L)) := by rw [x1]; ring
      _ ≤ A * Real.exp (-T) * df * 1 + A * 2 *
          (h * (8 * Real.pi * Real.sqrt η) + C₃ * ε ^ 3 * (1 + L)) := by gcongr
      _ = _ := by ring
  -- assembly
  have split : joinMean (fun a τ => joinContPotential R α ν A ρ s B η c χ v
      (joinContStep q c χ a τ) (T - h)) ε =
      (joinMean (fun a τ => joinContEnergy (joinContStep q c χ a τ) (joinContDisk R)) ε - Ev + ν) /
        α +
      joinMean (fun a τ => ∫ x in joinContDisk R, k * ‖fderiv ℝ χ x‖ ^ 2 *
        joinTimeWeight (χ x) (T - h) * Real.sqrt (joinDefect c (joinContStep q c χ a τ x) + η)) ε +
      A * Real.exp (-(T - h)) *
        joinMean (fun a τ => joinTraceDefect (joinContStep q c χ a τ) c ρ η) ε +
      (joinMean (fun a τ => joinTraceEnergy (joinContStep q c χ a τ) ρ) ε / (16 * B) +
        joinMean (fun a τ => joinContEnergy (joinContStep q c χ a τ) (joinContBand ρ s)) ε /
          (64 * s * B)) / 16 := by
    simp only [joinMean, joinContPotential, Fin.sum_univ_three]
    ring
  show joinMean (fun a τ => joinContPotential R α ν A ρ s B η c χ v
      (joinContStep q c χ a τ) (T - h)) ε ≤ joinContPotential R α ν A ρ s B η c χ v q T +
        h * (2 * k * X + 16 * Real.pi * A) * Real.sqrt η + (C₃ + Ctot) * ε ^ 3
  rw [split]
  change _ ≤ (Eq - Ev + ν) / α + D + A * Real.exp (-T) * df +
      (tr / (16 * B) + bd / (64 * s * B)) / 16 + _ + _
  have f1 : (joinMean (fun a τ => joinContEnergy (joinContStep q c χ a τ) (joinContDisk R)) ε -
      Ev + ν) / α ≤ (Eq - Ev + ν) / α + h * F + C₁ / α * (α + Ev + X) * ε ^ 3 := by
    rw [div_le_iff₀ hα]
    have : C₁ * ε ^ 3 * (Eq + X) ≤ C₁ * ε ^ 3 * (α + Ev + X) := by gcongr
    have h' := mul_le_mul_of_nonneg_left m6 hh0
    have e : ((Eq - Ev + ν) / α + h * F + C₁ / α * (α + Ev + X) * ε ^ 3) * α =
        (Eq - Ev + ν) + h * (α * F) + C₁ * ε ^ 3 * (α + Ev + X) := by field_simp
    rw [e]; linarith
  have f2 : joinMean (fun a τ => joinTraceEnergy (joinContStep q c χ a τ) ρ) ε / (16 * B) ≤
      tr / (16 * B) + C₃ * L / (16 * B) * ε ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : C₃ * ε ^ 3 * tr ≤ C₃ * ε ^ 3 * L := by gcongr
    have e : (tr / (16 * B) + C₃ * L / (16 * B) * ε ^ 3) * (16 * B) = tr + C₃ * ε ^ 3 * L := by
      field_simp
    rw [e]; linarith
  have f3 : joinMean (fun a τ => joinContEnergy (joinContStep q c χ a τ) (joinContBand ρ s)) ε /
      (64 * s * B) ≤ bd / (64 * s * B) + C₁ * L' / (64 * s * B) * ε ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : C₁ * ε ^ 3 * bd ≤ C₁ * ε ^ 3 * L' := by gcongr
    have e : (bd / (64 * s * B) + C₁ * L' / (64 * s * B) * ε ^ 3) * (64 * s * B) =
        bd + C₁ * ε ^ 3 * L' := by field_simp
    rw [e]; linarith
  have g : ε ^ 2 / 3 = 2 * h := by rw [hh]; ring
  rw [g] at m5
  have g3 : 0 ≤ C₃ * ε ^ 3 := by positivity
  rw [hCtot]
  linarith

end SigmaModel
