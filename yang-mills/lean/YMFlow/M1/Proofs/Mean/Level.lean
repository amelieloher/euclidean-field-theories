module

public import YMFlow.M1.Proofs.Mean.Path
public import YMFlow.M1.Statements.Large
public import YMFlow.Defs.Measure
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.SUChart.SUChart06

/-!
# Mean: the law `μ_m` and the first derivative of `S`, `Υ`, `H`

For `m ≥ 1` the law of `U_m` is `exp(-H_m)` times the Haar measure, a probability measure; `∫ e^{-H} = 1` and
`𝒵 = e^{H(1)}`. By the first derivative bound of Statement 5.7, `S`, `Υ` and `H` satisfy the path lemma.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M1.Mean

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

section Law

variable (F : Flow K) {m : ℕ} (hm : F.Def m)

theorem integral_law (h1 : 1 ≤ m) (g : Field (Torus (F.side m)) (SU N) → ℝ) :
    ∫ U, g U ∂(F.law m hm) =
      ∫ U, Real.exp (-F.energyAt m hm U) * g U ∂haarField (F.side m) := by
  obtain ⟨hc, hμ⟩ := Lib.Misc.isEnergy_law F hm h1
  rw [hμ]
  have hmeas : Measurable fun U : Field (Torus (F.side m)) (SU N) =>
      ENNReal.ofReal (Real.exp (-F.energyAt m hm U)) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hc.neg).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

theorem integral_exp_neg (h1 : 1 ≤ m) :
    ∫ U, Real.exp (-F.energyAt m hm U) ∂haarField (F.side m) = 1 := by
  haveI := (@Lib.Misc.isProbabilityMeasure_law _ _ _ F _ hm)
  have := integral_law F hm h1 (fun _ => 1)
  simpa using this.symm

theorem continuous_energy (h1 : 1 ≤ m) : Continuous (F.energyAt m hm) :=
  (Lib.Misc.isEnergy_law F hm h1).1

/-- `𝒵 = e^{H(1)}`. -/
theorem Zfull_eq (h1 : 1 ≤ m) : F.Zfull m hm = Real.exp (F.energyAt m hm 1) := by
  unfold Flow.Zfull
  have : ∀ U : Field (Torus (F.side m)) (SU N),
      Real.exp (-F.energyAt m hm U + F.energyAt m hm 1) =
        Real.exp (F.energyAt m hm 1) * Real.exp (-F.energyAt m hm U) := fun U => by
    rw [← Real.exp_add]; ring_nf
  simp_rw [this]
  rw [integral_const_mul, integral_exp_neg F hm h1, mul_one]

end Law

section Elementary

variable {N : ℕ}

end Elementary

section Bounds

variable {F : Flow K} {m : ℕ} {hm : F.Def m} {Cp : ℝ} (hb : Pointwise.Body F m hm Cp)

include hb in
theorem body_unit (e : Link (Torus (F.side m))) (B : Field (Torus (F.side m)) (Lie N))
    (U : Field (Torus (F.side m)) (SU N)) (hB : IsUnitFieldAt e B) :
    |mixedDeriv (F.energyAt m hm) (fun _ : Fin 1 => B) U| +
      |mixedDeriv (F.Upsilon m hm) (fun _ : Fin 1 => B) U| ≤ Cp * F.βs m := by
  have := hb.2.2.2.2.2 1 le_rfl (by norm_num) (fun _ => e) (fun _ => B) (fun _ => hB) U
  simpa using this

include hb in
theorem isCk_ups : IsCk 1 (F.Upsilon m hm) Finset.univ := fun U =>
  (hb.2.1 U).of_le (by exact_mod_cast (by norm_num : (1 : ℕ) ≤ 6))

include hb in
theorem isCk_energy : IsCk 1 (F.energyAt m hm) Finset.univ := fun U =>
  (hb.2.2.1 U).of_le (by exact_mod_cast (show (1 : ℕ∞) ≤ ⊤ from le_top))

include hb in
theorem lineBound_H : LineBound (F.energyAt m hm) (Cp * F.βs m) :=
  lineBound_of (isCk_energy hb) fun e B U hB =>
    (le_add_of_nonneg_right (abs_nonneg _)).trans (body_unit hb e B U hB)

include hb in
theorem lineBound_ups : LineBound (F.Upsilon m hm) (Cp * F.βs m) :=
  lineBound_of (isCk_ups hb) fun e B U hB =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (body_unit hb e B U hB)

include hb in
theorem lineBound_S : LineBound (F.S m hm) (Cp * F.βs m) := by
  intro e B U hB
  have hΥ := (lineBound_ups hb e B U hB).1
  have hH := (lineBound_H hb e B U hB).1
  have hfun : (fun s : ℝ => F.S m hm (expMul (s • B) U)) = fun s : ℝ =>
      (F.Upsilon m hm (expMul (s • B) U) + F.energyAt m hm (expMul (s • B) U)) +
        (F.S m hm 1 - F.energyAt m hm 1) := by
    funext s; simp only [Flow.Upsilon]; ring
  have hd : HasDerivAt (fun s : ℝ => F.S m hm (expMul (s • B) U))
      (mixedDeriv (F.Upsilon m hm) (fun _ : Fin 1 => B) U +
        mixedDeriv (F.energyAt m hm) (fun _ : Fin 1 => B) U) 0 := by
    rw [hfun]
    exact (hΥ.add hH).add_const _
  rw [mixedDeriv_one _ B U hd]
  refine ⟨hd, ?_⟩
  have := body_unit hb e B U hB
  calc _ ≤ |mixedDeriv (F.Upsilon m hm) (fun _ : Fin 1 => B) U| +
        |mixedDeriv (F.energyAt m hm) (fun _ : Fin 1 => B) U| := abs_add_le _ _
    _ ≤ _ := by linarith

variable {Clog : ℝ} (hlog : ∀ W : SU N, ∃ A : Lie N, expSU A = W ∧ ‖A‖ ≤ Clog * absSU W)

include hb hlog in
theorem lip_S (U V : Field (Torus (F.side m)) (SU N)) :
    |F.S m hm V - F.S m hm U| ≤ Cp * F.βs m * (Clog * ∑ e, absSU (V e * (U e)⁻¹)) :=
  lip_bound (lineBound_S hb) hlog U V

include hb hlog in
theorem lip_ups (U V : Field (Torus (F.side m)) (SU N)) :
    |F.Upsilon m hm V - F.Upsilon m hm U| ≤
      Cp * F.βs m * (Clog * ∑ e, absSU (V e * (U e)⁻¹)) :=
  lip_bound (lineBound_ups hb) hlog U V

theorem continuous_of_lip {G : Field (Torus (F.side m)) (SU N) → ℝ} {Kc : ℝ} (hN : 0 < N)
    (h : ∀ U V : Field (Torus (F.side m)) (SU N),
      |G V - G U| ≤ Kc * ∑ e, absSU (V e * (U e)⁻¹)) : Continuous G := by
  rw [continuous_iff_continuousAt]
  intro U
  set φ : Field (Torus (F.side m)) (SU N) → ℝ := fun V => ∑ e, absSU (V e * (U e)⁻¹) with hφ
  have hφc : Continuous φ :=
    continuous_finsetSum _ fun e _ => Lib.Misc.continuous_absSU.comp
      ((continuous_apply e).mul continuous_const)
  have hφ0 : φ U = 0 := by simp [hφ, Lib.SUChart.absSU_one' hN]
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun V => h U V) ?_
  have := (show Continuous fun V => Kc * φ V from continuous_const.mul hφc).tendsto U
  simpa [hφ0] using this

include hb hlog in
theorem continuous_S (hN : 0 < N) : Continuous (F.S m hm) :=
  continuous_of_lip (Kc := Cp * F.βs m * Clog) hN fun U V => by
    have := lip_S hb hlog U V
    rwa [← mul_assoc] at this

include hb hlog in
theorem continuous_ups (hN : 0 < N) : Continuous (F.Upsilon m hm) :=
  continuous_of_lip (Kc := Cp * F.βs m * Clog) hN fun U V => by
    have := lip_ups hb hlog U V
    rwa [← mul_assoc] at this

end Bounds

end YMFlow.M1.Mean
