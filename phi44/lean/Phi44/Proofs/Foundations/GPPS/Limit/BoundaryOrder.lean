module

public import Phi44.Statements.Foundations.Fnd.GPPS.Currents
public import Phi44.Statements.Foundations.S9.Correlation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Stochastic comparison of a finite box under ordered boundary spins -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

private noncomputable def signedLog {U : Finset Site}
    (g lam : ℝ) (J : Edge Site → NNReal) (h : U → ℝ) (z : U → ℝ) : ℝ :=
  (∑ x : U, (-(g / 4) * z x ^ 4 - ((8 + lam) / 2) * z x ^ 2)) +
    ((∑ p ∈ (Finset.univ : Finset (U × U)).filter (fun p => p.1 ≠ p.2),
      (J s(p.1.val, p.2.val) : ℝ) * z p.1 * z p.2) / 2 + ∑ x, h x * z x)

private theorem signedLog_continuous {U : Finset Site}
    (g lam : ℝ) (J : Edge Site → NNReal) (h : U → ℝ) : Continuous (signedLog g lam J h) := by
  unfold signedLog
  fun_prop

private theorem signedWeight_eq {U : Finset Site}
    (g lam : ℝ) (J : Edge Site → NNReal) (h : U → ℝ) (z : U → ℝ) :
    signedSpinWeight g lam U J h z = ENNReal.ofReal (Real.exp (signedLog g lam J h z)) := by
  unfold signedSpinWeight signedLog singleWeight
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _), ← Real.exp_sum,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 6
  ext p
  simp

private theorem signedSpinLaw_tilt {U : Finset Site}
    (g lam : ℝ) (J : Edge Site → NNReal) (h : U → ℝ)
    (hp : IsProbabilityMeasure (signedSpinLaw g lam U J h)) :
    signedSpinLaw g lam U J h = volume.tilted (signedLog g lam J h) ∧
      Integrable (fun z => Real.exp (signedLog g lam J h z)) := by
  let w := fun z => Real.exp (signedLog g lam J h z)
  let Z := ∫⁻ z, ENNReal.ofReal (w z)
  have he : signedSpinLaw g lam U J h = Z⁻¹ • volume.withDensity (fun z => ENNReal.ofReal (w z)) := by
    have hw' : signedSpinWeight g lam U J h = fun z => ENNReal.ofReal (w z) :=
      funext (signedWeight_eq g lam J h)
    unfold signedSpinLaw
    rw [hw']
  have hZ := hp.measure_univ
  rw [he, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hZ
  change Z⁻¹ * Z = 1 at hZ
  have hn : Z ≠ 0 := by intro h; simp [h] at hZ
  have ht : Z ≠ ⊤ := by intro h; simp [h] at hZ
  have hw : Measurable w := Real.measurable_exp.comp (signedLog_continuous _ _ _ _).measurable
  have hi : Integrable w := ⟨hw.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => Real.exp_nonneg (signedLog g lam J h z))]
    exact ht.lt_top⟩
  have hZ' : (0 : ℝ) < ∫ z, w z := by
    have hz := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => Real.exp_nonneg _)
    exact ENNReal.ofReal_pos.mp (hz ▸ bot_lt_iff_ne_bot.mpr hn)
  refine ⟨?_, hi⟩
  have hw' : Measurable (fun z => ENNReal.ofReal (w z)) := ENNReal.measurable_ofReal.comp hw
  rw [he, Measure.tilted, ← withDensity_smul _ hw']
  have hZeq : ENNReal.ofReal (∫ z, w z) = Z :=
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => Real.exp_nonneg _)
  congr 1
  funext z
  rw [Pi.smul_apply, smul_eq_mul, ← hZeq, ENNReal.ofReal_div_of_pos hZ', div_eq_mul_inv, mul_comm]

private theorem expectation_increases_under_tilt
    {U : Finset Site} {ν : Measure (U → ℝ)} [IsProbabilityMeasure ν]
    {F H : (U → ℝ) → ℝ}
    (hF : Continuous F) (hH : Continuous H) (hmono : Monotone H)
    {C : ℝ} (hC : ∀ z, |F z| ≤ C)
    (hFKG : ∀ G : (U → ℝ) → ℝ, Continuous G → Monotone G → (∃ M, ∀ z, |G z| ≤ M) →
      (∫ z, F z ∂ν) * (∫ z, G z ∂ν) ≤ ∫ z, F z * G z ∂ν)
    (hi : Integrable (fun z => Real.exp (H z)) ν) :
    (∫ z, F z ∂ν) ≤ ∫ z, F z ∂ν.tilted H := by
  let G (n : ℕ) (z : U → ℝ) := min (n : ℝ) (Real.exp (H z))
  have hG (n : ℕ) : Continuous (G n) := continuous_const.min (Real.continuous_exp.comp hH)
  have hn (n : ℕ) (z : U → ℝ) : 0 ≤ G n z := le_min (Nat.cast_nonneg _) (Real.exp_nonneg _)
  have he (z : U → ℝ) : ∀ᶠ n in atTop, G n z = Real.exp (H z) := by
    obtain ⟨k, hk⟩ := exists_nat_ge (Real.exp (H z))
    filter_upwards [eventually_ge_atTop k] with n hn
    exact min_eq_right (hk.trans (Nat.cast_le.mpr hn))
  have hlim (f : (U → ℝ) → ℝ) (hf : Measurable f) (D : ℝ)
      (hd : ∀ z, |f z| ≤ D) :
      Tendsto (fun n => ∫ z, f z * G n z ∂ν) atTop (𝓝 (∫ z, f z * Real.exp (H z) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => D * Real.exp (H z))
      (fun n => (hf.mul (hG n).measurable).aestronglyMeasurable)
      (hi.const_mul _) (fun n => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn n z)]
      exact mul_le_mul (hd z) (min_le_right _ _) (hn n z) ((abs_nonneg _).trans (hd z))
    · exact tendsto_const_nhds.congr' ((he z).mono fun n hn => congrArg (f z * ·) hn.symm)
  have hGlim := hlim (fun _ => 1) measurable_const 1 (fun _ => by simp)
  simp only [one_mul] at hGlim
  have hle : (∫ z, F z ∂ν) * (∫ z, Real.exp (H z) ∂ν) ≤
      ∫ z, F z * Real.exp (H z) ∂ν :=
    le_of_tendsto_of_tendsto (hGlim.const_mul _) (hlim F hF.measurable C hC)
      (Eventually.of_forall fun n => hFKG _ (hG n)
        (fun _ _ h => min_le_min_left _ (Real.exp_le_exp.mpr (hmono h)))
        ⟨n, fun z => by rw [abs_of_nonneg (hn n z)]; exact min_le_left _ _⟩)
  rw [integral_tilted]
  simp_rw [smul_eq_mul, div_eq_mul_inv, mul_right_comm (Real.exp _), mul_comm (Real.exp _) (F _),
    integral_mul_const]
  exact (le_div_iff₀ (integral_exp_pos hi)).mpr hle

private theorem ghostField_order {U : Finset Site} {η ξ : Field}
    (h : ∀ z, IsExteriorNeighbour U z → η z ≤ ξ z) (x : U) :
    latticeGhostField U η 0 x ≤ latticeGhostField U ξ 0 x := by
  unfold latticeGhostField
  gcongr with k _
  · split
    · exact le_rfl
    · rename_i hnot
      exact h _ ⟨hnot, k, Or.inr (by simpa only [add_sub_cancel_right] using x.property)⟩
  · split
    · exact le_rfl
    · rename_i hnot
      exact h _ ⟨hnot, k, Or.inl (by simpa only [sub_add_cancel] using x.property)⟩

/-- Finite-volume FKG gives exterior monotonicity via the positive
exponential tilt induced by the changed boundary values (phi44.tex, line 2775). -/
public theorem specification_boundary_order (he : GPPSCurrentExpansion.Stmt)
    (hfkg : FKGContinuous.Stmt) {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (U : Finset Site) (η ξ : Field)
    (hηξ : ∀ z, IsExteriorNeighbour U z → η z ≤ ξ z)
    (F : (U → ℝ) → ℝ) (hF : Continuous F) (hm : Monotone F) (hb : ∃ C, ∀ z, |F z| ≤ C) :
    (∫ φ, F (restrictTo U φ) ∂specification g lam 0 U η) ≤
      ∫ φ, F (restrictTo U φ) ∂specification g lam 0 U ξ := by
  let J := fun e : Edge Site => latticeInteriorCoupling U (e.map some)
  let a := fun x : U => latticeGhostField U η 0 x
  let b := fun x : U => latticeGhostField U ξ 0 x
  let ν := signedSpinLaw g lam U J a
  let ν' := signedSpinLaw g lam U J b
  let H (z : U → ℝ) := ∑ x : U, (b x - a x) * z x
  have ha := ((he g hg lam).2.2.2.2.2 U η 0).2
  have hb' := ((he g hg lam).2.2.2.2.2 U ξ 0).2
  have hmap : Measurable (restrictTo U) :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  have hp : IsProbabilityMeasure ν := ((he g hg lam).2.2.2.2.1 Site U J a 0).1
  have hp' : IsProbabilityMeasure ν' := ((he g hg lam).2.2.2.2.1 Site U J b 0).1
  have haT := signedSpinLaw_tilt g lam J a hp
  have hbT := signedSpinLaw_tilt g lam J b hp'
  have heq : signedLog g lam J a + H = signedLog g lam J b := by
    funext z
    unfold signedLog H
    simp only [Pi.add_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  have ht : ν.tilted H = ν' := by
    rw [show ν = _ from haT.1, tilted_tilted haT.2, heq]
    exact hbT.1.symm
  have hi : Integrable (fun z => Real.exp (H z)) ν := by
    by_contra hn
    have hz := tilted_of_not_integrable (μ := ν) hn
    have := hp'.measure_univ
    rw [← ht, hz] at this
    simp at this
  have hmH : Monotone H := fun _ _ h =>
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (sub_nonneg.mpr (ghostField_order hηξ x))
  have hc : Continuous H := by unfold H; fun_prop
  obtain ⟨C, hC⟩ := hb
  have hcFKG (G : (U → ℝ) → ℝ) (hG : Continuous G) (hmG : Monotone G)
      (hbG : ∃ M, ∀ z, |G z| ≤ M) :
      (∫ z, F z ∂ν) * (∫ z, G z ∂ν) ≤ ∫ z, F z * G z ∂ν := by
    rw [← show _ = ν from ha]
    rw [integral_map hmap.aemeasurable hF.measurable.aestronglyMeasurable,
      integral_map hmap.aemeasurable hG.measurable.aestronglyMeasurable,
      integral_map hmap.aemeasurable (show Measurable (fun z => F z * G z) from hF.measurable.mul hG.measurable).aestronglyMeasurable]
    exact hfkg g hg lam 0 U η U F G hF hG hm hmG ⟨C, hC⟩ hbG
  have hcomp := expectation_increases_under_tilt hF hc hmH hC hcFKG hi
  rw [ht, ← show _ = ν from ha, ← show _ = ν' from hb'] at hcomp
  rwa [integral_map hmap.aemeasurable hF.measurable.aestronglyMeasurable,
    integral_map hmap.aemeasurable hF.measurable.aestronglyMeasurable] at hcomp

end Phi44.Proofs.GPPSLimit
