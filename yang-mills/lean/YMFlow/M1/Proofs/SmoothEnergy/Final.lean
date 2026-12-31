module

public import YMFlow.M1.Proofs.SmoothEnergy.Mixed
public import YMFlow.M1.Statements.Laws
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10

/-!
# SmoothEnergy: the constant `Cm` for all levels (`Good` bounds of the mixed derivatives of `Υ`)
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.SmoothEnergy

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem good_ups_small (hIbp : Ibp.Stmt N)
    {F : Flow K} {m : ℕ} {hm : F.Def m} {Cp D α₁ : ℝ} (hCp : 1 ≤ Cp)
    (hB : Pointwise.Body F m hm Cp) (h1 : 1 ≤ m) (hα₁ : F.βs m ≤ α₁)
    {j : ℕ} (hj1 : 1 ≤ j) (hj5 : j ≤ 5) (es : Fin j → Link (Torus (F.side m)))
    (As : Fin j → Field (Torus (F.side m)) (Lie N)) (hA : ∀ i, IsUnitFieldAt (es i) (As i)) :
    Good (F.law m hm) D (Cp * α₁ ^ 5) (mixedDeriv (F.Upsilon m hm) As) := by
  have hα3 := (@Lib.Misc.three_le_beta _ _ _ F m hm)
  have hα1 : 1 ≤ F.βs m := by linarith
  haveI := (@Lib.Misc.isProbabilityMeasure_law _ _ _ F _ hm)
  have hpw : ∀ U, |mixedDeriv (F.Upsilon m hm) As U| ≤ Cp * α₁ ^ 5 := fun U =>
    (pw_ups hCp hB hj1 hj5 hA U).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) hα₁ 5) (by linarith))
  have hfirst : ∀ (e : Link (Torus (F.side m))) (A : Field (Torus (F.side m)) (Lie N)),
      IsUnitFieldAt e A →
      eLpNorm (mixedDeriv (F.Upsilon m hm) (fun _ : Fin 1 => A)) 2 (F.law m hm) ≤
        ENNReal.ofReal (Cp * F.βs m ^ 5) := by
    intro e A hA'
    have := eLpNorm_le_of_ae_bound (μ := F.law m hm) (p := 2)
      (f := mixedDeriv (F.Upsilon m hm) (fun _ : Fin 1 => A)) (C := Cp * F.βs m ^ 5)
      (Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs]
        exact pw_ups hCp hB le_rfl (by norm_num) (es := fun _ => e) (As := fun _ => A) (fun _ => hA') U)
    simpa using this
  have hib := ibp_level hIbp h1 hB hCp (by positivity) hfirst j hj1 hj5 es As hA
  refine ⟨hib.1, ?_⟩
  have := eLpNorm_le_of_ae_bound (μ := F.law m hm) (p := ENNReal.ofReal D)
    (f := mixedDeriv (F.Upsilon m hm) As) (C := Cp * α₁ ^ 5)
    (Filter.Eventually.of_forall fun U => by rw [Real.norm_eq_abs]; exact hpw U)
  simpa using this

variable (hIbp : Ibp.Stmt N)
    (hmul : ∀ V W : SU N, absSU (V * W) ≤ absSU V + absSU W)
    (hconj : ∀ V g : SU N, absSU (g * V * g⁻¹) = absSU V)
    (hinv : ∀ V : SU N, absSU V⁻¹ = absSU V)
    (hexp : ∀ A : Lie N, absSU (expSU A) ≤ ‖A‖)
    (hMean : Mean.Stmt N ε K) (hB : Hinv.PartB N ε K)

include hIbp hmul hconj hinv hexp hMean hB in
theorem mixed_good_ups {Cp : ℝ} (hCp : 1 ≤ Cp)
    (hP : ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), 1 ≤ m → Pointwise.Body F m hm Cp)
    {D : ℝ} (hD : 2 ≤ D) :
    ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m), 1 ≤ m →
      ∀ (j : ℕ), 1 ≤ j → j ≤ 5 → ∀ (es : Fin j → Link (Torus (F.side m)))
        (As : Fin j → Field (Torus (F.side m)) (Lie N)), (∀ i, IsUnitFieldAt (es i) (As i)) →
        Good (F.law m hm) D (YMFlow.SmoothEnergy.bound F m D Cm) (mixedDeriv (F.Upsilon m hm) As) := by
  obtain ⟨α₀, hα₀⟩ := hMean D (by linarith)
  have hc1 : 0 ≤ cOne Cp K.c := by
    unfold cOne
    refine div_nonneg (Real.log_nonneg ?_) (by norm_num)
    have : 0 < 1 / K.c := by have := K.c_pos; positivity
    nlinarith
  obtain ⟨u₀, hu₀, hu⟩ := asym_final hD hCp hc1
  set α₁ := max α₀ (Real.exp u₀) with hα₁
  set Cm := max 1 (Cp * α₁ ^ 5 * Real.exp (Real.log α₁ ^ D)) with hCm
  refine ⟨Cm, le_max_left _ _, fun F m hm h1 j hj1 hj5 es As hA => ?_⟩
  have hα3 := (@Lib.Misc.three_le_beta _ _ _ F m hm)
  have hα0 : 0 < F.βs m := by linarith
  unfold YMFlow.SmoothEnergy.bound
  by_cases hbig : α₁ ≤ F.βs m
  · obtain ⟨hΥi, hNi, hT⟩ := hα₀ F m hm h1 ((le_max_left _ _).trans hbig)
    have hu' := (hu (Real.log (F.βs m)) (by
      rw [← Real.log_exp u₀]
      exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hbig))).2
    have hg := good_ups_large hIbp hmul hconj hinv hexp hD hCp (hP F m hm h1) h1 hΥi hNi hT
      (hB F m hm).2.1 (hB F m hm).2.2.2 hu' hj1 hj5 es As hA
    refine hg.mono ?_
    have := Real.exp_pos (-(Real.log (F.βs m) ^ D))
    nlinarith [le_max_left (1 : ℝ) (Cp * α₁ ^ 5 * Real.exp (Real.log α₁ ^ D))]
  · push Not at hbig
    have hg := good_ups_small (D := D) hIbp hCp (hP F m hm h1) h1 hbig.le hj1 hj5 es As hA
    refine hg.mono ?_
    have hlog : Real.log (F.βs m) ^ D ≤ Real.log α₁ ^ D :=
      Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Real.log_le_log hα0 hbig.le) (by linarith)
    have h2 : Real.exp (-(Real.log α₁ ^ D)) ≤ Real.exp (-(Real.log (F.βs m) ^ D)) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : Cp * α₁ ^ 5 ≤ Cm * Real.exp (-(Real.log α₁ ^ D)) := by
      have : Cp * α₁ ^ 5 * Real.exp (Real.log α₁ ^ D) ≤ Cm := le_max_right _ _
      have e : Real.exp (Real.log α₁ ^ D) * Real.exp (-(Real.log α₁ ^ D)) = 1 := by
        rw [← Real.exp_add]; simp
      calc Cp * α₁ ^ 5 = Cp * α₁ ^ 5 * Real.exp (Real.log α₁ ^ D) * Real.exp (-(Real.log α₁ ^ D)) := by
            rw [mul_assoc, e, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    have hC0 : 0 ≤ Cm := by linarith [le_max_left (1 : ℝ) (Cp * α₁ ^ 5 * Real.exp (Real.log α₁ ^ D))]
    exact h3.trans (mul_le_mul_of_nonneg_left h2 hC0)

end YMFlow.M1.SmoothEnergy
