module

public import YMFlow.M1.Proofs.Mean.Cube
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.SUChart.SUChart06

/-!
# Mean: the lower bound of `𝒵₀`

`𝒢₀` contains the fields with `|V_e| ≤ s ≤ τ/32` on the links internal to `Y₀` (`|V(p)| ≤ 4s ≤ τ/8`), which have Haar
measure `haar{|v| ≤ s}^{#internal}` and on which `e^{-S_{Y₀}} ≥ e^{-A}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Mean

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem integrable_exp_neg_SY0 {F : Flow K} {m : ℕ} {hm : F.Def m} (hS : Continuous (F.S m hm)) (R : ℕ) :
    Integrable (fun V => Real.exp (-F.SY0 m hm R V)) (haarField (N := N) (F.side m)) := by
  haveI := isProbabilityMeasure_haarField N (F.side m)
  exact (Real.continuous_exp.comp (Lib.Misc.continuous_SY0 hS R).neg).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem Z0_lower {F : Flow K} {m : ℕ} {hm : F.Def m} {Cp : ℝ} (hb : Pointwise.Body F m hm Cp)
    (S : SUF N) {R : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ F.tau m hm / 32) (hs2 : s ≤ 2) :
    Real.exp (-(Cp * F.βs m * (S.Clog * (2 * (4 * (R : ℝ) ^ 4))))) *
        (S.csu * s ^ (N ^ 2 - 1)) ^ (4 * R ^ 4) ≤ F.Z0 m hm R := by
  classical
  haveI := isProbabilityMeasure_haarSU N
  haveI := isProbabilityMeasure_haarField N (F.side m)
  have hS : Continuous (F.S m hm) := continuous_S hb S.log S.pos
  set A : ℝ := Cp * F.βs m * (S.Clog * (2 * (4 * (R : ℝ) ^ 4))) with hA
  set a : ℝ := S.csu * s ^ (N ^ 2 - 1) with ha
  set Bset : Set (Field (Torus (F.side m)) (SU N)) :=
    Set.univ.pi fun e => if InternalY0 R e then {v : SU N | absSU v ≤ s} else Set.univ with hB
  have hBm : MeasurableSet Bset := by
    refine MeasurableSet.univ_pi fun e => ?_
    by_cases he : InternalY0 R e
    · simp only [he, if_true]
      exact measurableSet_le Lib.Misc.continuous_absSU.measurable measurable_const
    · simp only [he, if_false]; exact MeasurableSet.univ
  have hBG : Bset ⊆ F.G0 m hm R := by
    intro V hV p hp
    have h := hol_perturb S V 1 p (ρ := s) fun l => by
      have := hV (p.links l) (Set.mem_univ _)
      simp only [hp l, if_true, Set.mem_setOf_eq] at this
      simpa using this
    rw [Lib.Misc.hol_one, Lib.SUChart.absSU_one' S.pos] at h
    linarith
  set n : ℕ := (Finset.univ.filter fun e : Link (Torus (F.side m)) => InternalY0 R e).card with hn
  have hBμ : haarField (N := N) (F.side m) Bset = haarSU N {v | absSU v ≤ s} ^ n := by
    rw [hB]
    unfold haarField
    rw [Measure.pi_pi]
    simp only [apply_ite (fun t : Set (SU N) => haarSU N t), measure_univ, Finset.prod_ite,
      Finset.prod_const_one, mul_one, Finset.prod_const, hn]
  have hn4 : n ≤ 4 * R ^ 4 := card_links_Y0_le R
  have hball := S.ball s hs0 hs2
  have ha1 : a ≤ 1 := by
    have := hball.trans prob_le_one
    exact (ENNReal.ofReal_le_one).1 this
  have ha0 : 0 ≤ a := by positivity [S.csu_pos]
  have h1 : a ^ (4 * R ^ 4) ≤ (haarField (N := N) (F.side m) Bset).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ENNReal.ofReal_pow ha0, hBμ]
    calc ENNReal.ofReal a ^ (4 * R ^ 4) ≤ ENNReal.ofReal a ^ n :=
          pow_le_pow_of_le_one zero_le (by simpa using ha1) hn4
      _ ≤ _ := by gcongr
  have hSY : ∀ V, |F.SY0 m hm R V| ≤ A := fun V => SY0_bound hb S R V
  have hint := integrable_exp_neg_SY0 hS R (hm := hm)
  have h2 : ∫ V in Bset, Real.exp (-F.SY0 m hm R V) ∂haarField (F.side m) ≤ F.Z0 m hm R := by
    unfold Flow.Z0
    exact setIntegral_mono_set hint.integrableOn (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall hBG)
  have h3 : Real.exp (-A) * (haarField (N := N) (F.side m) Bset).toReal ≤
      ∫ V in Bset, Real.exp (-F.SY0 m hm R V) ∂haarField (F.side m) := by
    have := setIntegral_mono_on (μ := haarField (N := N) (F.side m)) (s := Bset)
      (f := fun _ => Real.exp (-A)) (g := fun V => Real.exp (-F.SY0 m hm R V))
      (integrableOn_const (measure_ne_top _ _)) hint.integrableOn hBm
      (fun V _ => Real.exp_le_exp.2 (by linarith [(abs_le.1 (hSY V)).2]))
    rw [setIntegral_const] at this
    simpa [Measure.real, mul_comm] using this
  have hexp : 0 < Real.exp (-A) := Real.exp_pos _
  calc Real.exp (-A) * a ^ (4 * R ^ 4) ≤ Real.exp (-A) * (haarField (N := N) (F.side m) Bset).toReal :=
        mul_le_mul_of_nonneg_left h1 hexp.le
    _ ≤ _ := h3.trans h2

end YMFlow.M1.Mean
