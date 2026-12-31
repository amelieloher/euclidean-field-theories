module

public import YMFlow.M1.Proofs.Mean.Bad
public import YMFlow.M1.Proofs.Mean.Jensen
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc08
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc13

/-!
# Mean: the lower bound of `E_μ[Υ]` (the entropy inequality with the cubes)

With `Q ≥ |S_{Y₀}|`, `e^{-Q} ≤ 𝒵₀`, the additive and glue bounds with error `err`, and `q` a bound of the probability that
`U^{Θ_k} ∉ 𝒢₀`:
`E_μ[Υ] ≥ -(|𝒴| (e^{-Q} + 3Q q) + 2 err)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Mean

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem integrable_cont {L : ℕ+} {f : Field (Torus L) (SU N) → ℝ} (hf : Continuous f)
    (μ : Measure (Field (Torus L) (SU N))) [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Core

variable {F : Flow K} {m : ℕ} {hm : F.Def m} {Cp ct Ct : ℝ}

/-- The count of the cubes with `U^{Θ_k} ∉ 𝒢₀`. -/
def bad (F : Flow K) (m : ℕ) (hm : F.Def m) (R : ℕ) (U : Field (Torus (F.side m)) (SU N)) : ℝ :=
  ∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, (F.G0 m hm R)ᶜ.indicator (fun _ => (1 : ℝ)) ((cubeSym R k).pull U)

theorem measurable_bad {F : Flow K} {m : ℕ} {hm : F.Def m} (R : ℕ) : Measurable (bad F m hm R) := by
  unfold bad
  exact Finset.measurable_sum _ fun k _ =>
    (measurable_const.indicator (Lib.Misc.isClosed_G0 F m hm R).measurableSet.compl).comp (Lib.Misc.measurable_pull _)

theorem bad_bounds {F : Flow K} {m : ℕ} {hm : F.Def m} (R : ℕ) (U : Field (Torus (F.side m)) (SU N)) :
    0 ≤ bad F m hm R U ∧ bad F m hm R U ≤ Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) := by
  unfold bad
  constructor
  · exact Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · calc _ ≤ ∑ _k : CubeIdx ((F.side m : ℕ+) : ℕ) R, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
      _ = _ := by simp

theorem integral_bad_le {R : ℕ} {q : ℝ}
    (hq : ∀ k : CubeIdx ((F.side m : ℕ+) : ℕ) R,
      (F.law m hm).real {U | (cubeSym R k).pull U ∉ F.G0 m hm R} ≤ q) :
    ∫ U, bad F m hm R U ∂(F.law m hm) ≤ Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) * q := by
  haveI := (@Lib.Misc.isProbabilityMeasure_law _ _ _ F _ hm)
  unfold bad
  have hint : ∀ k ∈ (Finset.univ : Finset (CubeIdx ((F.side m : ℕ+) : ℕ) R)), Integrable
      (fun U : Field (Torus (F.side m)) (SU N) =>
        (F.G0 m hm R)ᶜ.indicator (fun _ => (1 : ℝ)) ((cubeSym R k).pull U)) (F.law m hm) := fun k _ =>
    Lib.Misc.integrable_of_bdd ((measurable_const.indicator (Lib.Misc.isClosed_G0 F m hm R).measurableSet.compl).comp
      (Lib.Misc.measurable_pull _)) (B := 1) fun U => by
        by_cases h : (cubeSym R k).pull U ∈ F.G0 m hm R <;> simp [Set.indicator, h]
  rw [integral_finsetSum _ hint]
  have h1 : ∀ k : CubeIdx ((F.side m : ℕ+) : ℕ) R,
      ∫ U, (F.G0 m hm R)ᶜ.indicator (fun _ => (1 : ℝ)) ((cubeSym R k).pull U) ∂(F.law m hm) ≤ q := fun k => by
    have e : (fun U : Field (Torus (F.side m)) (SU N) =>
        (F.G0 m hm R)ᶜ.indicator (fun _ => (1 : ℝ)) ((cubeSym R k).pull U)) =
        {U | (cubeSym R k).pull U ∉ F.G0 m hm R}.indicator (fun _ => (1 : ℝ)) := by
      funext U; by_cases h : (cubeSym R k).pull U ∈ F.G0 m hm R <;> simp [Set.indicator, h]
    have hB : MeasurableSet {U : Field (Torus (F.side m)) (SU N) | (cubeSym R k).pull U ∉ F.G0 m hm R} :=
      (Lib.Misc.isClosed_G0 F m hm R).measurableSet.compl.preimage (Lib.Misc.measurable_pull _)
    rw [e, integral_indicator_const _ hB]
    simpa using hq k
  refine (Finset.sum_le_sum fun k _ => h1 k).trans ?_
  simp

theorem lower_core (hb : Pointwise.Body F m hm Cp) (S : SUF N) (hm1 : 1 ≤ m) {R : ℕ} (hR : 0 < R)
    {Q : ℝ} (hQ : 0 ≤ Q) (hSY : ∀ V, |F.SY0 m hm R V| ≤ Q) (hZ0 : Real.exp (-Q) ≤ F.Z0 m hm R)
    {err : ℝ}
    (hadd : ∀ U, |F.S m hm U - F.S m hm 1 -
      ∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, F.SY0 m hm R ((cubeSym R k).pull U)| ≤ err)
    (hglue : (Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) : ℝ) * Real.log (F.Z0 m hm R) - err ≤
      Real.log (F.Zfull m hm))
    {q : ℝ} (hq : ∀ k : CubeIdx ((F.side m : ℕ+) : ℕ) R,
      (F.law m hm).real {U | (cubeSym R k).pull U ∉ F.G0 m hm R} ≤ q) :
    -((Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) : ℝ) * (Real.exp (-Q) + 3 * Q * q) + 2 * err) ≤
      ∫ U, F.Upsilon m hm U ∂(F.law m hm) := by
  classical
  haveI := (@Lib.Misc.isProbabilityMeasure_law _ _ _ F _ hm)
  haveI := isProbabilityMeasure_haarField N (F.side m)
  set X : ℝ := (Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) : ℝ) with hX
  have hX0 : 0 ≤ X := Nat.cast_nonneg _
  set μ := F.law m hm with hμ
  have hS := continuous_S hb S.log S.pos
  have hHc := continuous_energy F hm hm1
  set P : ℝ := 3 * Q with hP
  have hP0 : 0 ≤ P := by positivity
  set H : Field (Torus (F.side m)) (SU N) → ℝ := F.energyAt m hm with hH
  set Gf : Field (Torus (F.side m)) (SU N) → ℝ := fun U =>
    ∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, F0 F m hm R P ((cubeSym R k).pull U) with hGf
  set sY : Field (Torus (F.side m)) (SU N) → ℝ := fun U =>
    ∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, F.SY0 m hm R ((cubeSym R k).pull U) with hsY
  have hGid : ∀ U, Gf U = sY U + P * bad F m hm R U := by
    intro U
    simp only [hGf, hsY, bad, F0]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    by_cases h : (cubeSym R k).pull U ∈ (F.G0 m hm R)ᶜ <;> simp [Set.indicator, h]
  -- measurability and bounds
  have hmsY : Measurable sY := Finset.measurable_sum _ fun k _ =>
    (Lib.Misc.continuous_SY0 hS R).measurable.comp (Lib.Misc.measurable_pull _)
  have hmGf : Measurable Gf := Finset.measurable_sum _ fun k _ =>
    (measurable_F0 hS R P).comp (Lib.Misc.measurable_pull _)
  have hbsY : ∀ U, |sY U| ≤ X * Q := fun U => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _k : CubeIdx ((F.side m : ℕ+) : ℕ) R, Q := Finset.sum_le_sum fun k _ => hSY _
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hX]
  have hbGf : ∀ U, |Gf U| ≤ X * (Q + P) := fun U => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _k : CubeIdx ((F.side m : ℕ+) : ℕ) R, (Q + P) := Finset.sum_le_sum fun k _ => by
          have := F0_le hP0 hSY ((cubeSym R k).pull U)
          exact abs_le.2 ⟨by linarith [this.1], this.2⟩
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hX]
  have hint_sY : Integrable sY μ := Lib.Misc.integrable_of_bdd hmsY hbsY
  have hint_Gf : Integrable Gf μ := Lib.Misc.integrable_of_bdd hmGf hbGf
  have hint_bad : Integrable (bad F m hm R) μ :=
    Lib.Misc.integrable_of_bdd (measurable_bad R) (B := X) fun U => by
      rw [abs_of_nonneg (bad_bounds R U).1]; exact (bad_bounds R U).2
  have hint_H : Integrable H μ := integrable_cont hHc μ
  have hint_S : Integrable (fun U => F.S m hm U - F.S m hm 1) μ :=
    integrable_cont (hS.sub continuous_const) μ
  -- Jensen
  obtain ⟨BH, hBH⟩ : ∃ B, ∀ U, |H U| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hHc.continuousOn
    exact ⟨B, fun U => by simpa using hB U trivial⟩
  set f : Field (Torus (F.side m)) (SU N) → ℝ := fun U => H U - Gf U with hf
  have hmf : Measurable f := hHc.measurable.sub hmGf
  have hbf : ∀ U, |f U| ≤ BH + X * (Q + P) := fun U => (abs_sub _ _).trans (add_le_add (hBH U) (hbGf U))
  have hjen := exp_integral_le (μ := μ) (Lib.Misc.integrable_of_bdd hmf hbf)
    (Lib.Misc.integrable_of_bdd (Real.measurable_exp.comp hmf) (B := Real.exp (BH + X * (Q + P))) fun U => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 ((le_abs_self _).trans (hbf U)))
  have hexpf : ∫ U, Real.exp (f U) ∂μ =
      (∫ V, Real.exp (-F0 F m hm R P V) ∂haarField (F.side m)) ^
        Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) := by
    rw [integral_law F hm hm1, ← integral_prod_F0 hS S.haar_inv hR P]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    simp only [hf, hGf, hH]
    rw [← Real.exp_add]
    ring_nf
  set Zint := ∫ V, Real.exp (-F0 F m hm R P V) ∂haarField (F.side m) with hZint
  have hZint0 : 0 ≤ Zint := integral_nonneg fun _ => (Real.exp_pos _).le
  have hZ0pos : 0 < F.Z0 m hm R := lt_of_lt_of_le (Real.exp_pos _) hZ0
  have hZint_le : Zint ≤ F.Z0 m hm R * (1 + Real.exp (-Q)) := by
    have h1 := integral_exp_F0_le hS hP0 hSY
    have h2 : Real.exp (Q - P) ≤ F.Z0 m hm R * Real.exp (-Q) := by
      have : Real.exp (Q - P) = Real.exp (-Q) * Real.exp (-Q) := by
        rw [← Real.exp_add]; congr 1; rw [hP]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hZ0 (Real.exp_pos _).le
    nlinarith
  have hlogJ : ∫ U, f U ∂μ ≤ X * Real.log (F.Z0 m hm R) + X * Real.exp (-Q) := by
    have h1 : ∫ U, f U ∂μ ≤ Real.log (Zint ^ Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R)) := by
      rw [← hexpf] at *
      exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hjen)).2 hjen
    refine h1.trans ?_
    have hpos : 0 < Zint ^ Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R) := by
      rw [← hexpf]; exact lt_of_lt_of_le (Real.exp_pos _) hjen
    calc Real.log (Zint ^ Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R))
        ≤ Real.log ((F.Z0 m hm R * (1 + Real.exp (-Q))) ^ Fintype.card (CubeIdx ((F.side m : ℕ+) : ℕ) R)) :=
          Real.log_le_log hpos (pow_le_pow_left₀ hZint0 hZint_le _)
      _ = X * (Real.log (F.Z0 m hm R) + Real.log (1 + Real.exp (-Q))) := by
          rw [Real.log_pow, Real.log_mul hZ0pos.ne' (by positivity)]
      _ ≤ X * (Real.log (F.Z0 m hm R) + Real.exp (-Q)) := by
          refine mul_le_mul_of_nonneg_left ?_ hX0
          have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-Q) by positivity)
          linarith
      _ = _ := by ring
  have hintf : ∫ U, f U ∂μ = ∫ U, H U ∂μ - ∫ U, Gf U ∂μ := integral_sub hint_H hint_Gf
  -- the integrals
  have hbadle := integral_bad_le (F := F) (m := m) (hm := hm) (R := R) hq
  have hGint : ∫ U, Gf U ∂μ = ∫ U, sY U ∂μ + P * ∫ U, bad F m hm R U ∂μ := by
    simp_rw [hGid]
    rw [integral_add hint_sY (hint_bad.const_mul P), integral_const_mul]
  have hadd' : ∫ U, sY U ∂μ - err ≤ ∫ U, (F.S m hm U - F.S m hm 1) ∂μ := by
    have hi1 : Integrable (fun U => sY U - err) μ := hint_sY.sub (integrable_const err)
    have h1 := integral_mono hi1 hint_S (fun U => by
      have h := (abs_le.1 (hadd U)).1
      have e : sY U = ∑ k : CubeIdx ((F.side m : ℕ+) : ℕ) R, F.SY0 m hm R ((cubeSym R k).pull U) := rfl
      show sY U - err ≤ F.S m hm U - F.S m hm 1
      linarith)
    have e1 : ∫ U, (sY U - err) ∂μ = ∫ U, sY U ∂μ - err := by
      have := integral_sub hint_sY (integrable_const err) (μ := μ)
      simpa using this
    linarith
  have hUps : ∫ U, F.Upsilon m hm U ∂μ =
      ∫ U, (F.S m hm U - F.S m hm 1) ∂μ - ∫ U, H U ∂μ + F.energyAt m hm 1 := by
    have : ∀ U, F.Upsilon m hm U = (F.S m hm U - F.S m hm 1) - H U + F.energyAt m hm 1 := fun U => by
      simp only [Flow.Upsilon, hH]
    simp_rw [this]
    have hi1 : Integrable (fun U => (F.S m hm U - F.S m hm 1) - H U) μ := hint_S.sub hint_H
    have e1 : ∫ U, ((F.S m hm U - F.S m hm 1) - H U + F.energyAt m hm 1) ∂μ =
        ∫ U, ((F.S m hm U - F.S m hm 1) - H U) ∂μ + F.energyAt m hm 1 := by
      have := integral_add hi1 (integrable_const (F.energyAt m hm 1)) (μ := μ)
      simpa using this
    have e2 : ∫ U, ((F.S m hm U - F.S m hm 1) - H U) ∂μ =
        ∫ U, (F.S m hm U - F.S m hm 1) ∂μ - ∫ U, H U ∂μ := integral_sub hint_S hint_H
    rw [e1, e2]
  have hH1 : F.energyAt m hm 1 = Real.log (F.Zfull m hm) := by
    rw [Zfull_eq F hm hm1, Real.log_exp]
  rw [hUps, hH1]
  have hPXq : P * ∫ U, bad F m hm R U ∂μ ≤ P * (X * q) :=
    mul_le_mul_of_nonneg_left hbadle hP0
  have : P * (X * q) = X * (3 * Q * q) := by rw [hP]; ring
  nlinarith

end Core

end YMFlow.M1.Mean
