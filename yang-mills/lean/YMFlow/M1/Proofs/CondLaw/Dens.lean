module

public import YMFlow.M1.Proofs.CondLaw.Basic
public import YMFlow.M1.Statements.Step
import YMFlow.Lib.Misc.Misc07

/-!
# CondLaw, helper: the density of the triple (Statement 6.7(a), first clause)

`isEnergy_energyAt`, the measurability of `condDensity`, and
`fullJoint = ((μ₀ ⊗ P) ⊗ λ).withDensity (c^{-n} condDensity)`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.CondLaw

open MeasureTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem prod_w (γ : ℝ) {ι : Type} [Fintype ι] (x : ι → SU N) :
    ∏ e, ENNReal.ofReal (Real.exp (-γ * rho (x e))) =
      ENNReal.ofReal (Real.exp (-(γ * ∑ e, rho (x e)))) := by
  rw [← ENNReal.ofReal_prod_of_nonneg fun e _ => (Real.exp_pos _).le, ← Real.exp_sum,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp only [neg_mul]

theorem cd_eq (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (V : F.Coarse m)
    (p : F.Fine m × Ω (F.side (m + 1))) :
    F.condDensity m hm1 V p = ENNReal.ofReal (Real.exp (-(F.energyAt m hm1.prev p.1))) *
      ∏ e, ENNReal.ofReal (Real.exp (-F.βs m * rho (V e * (K.Q (F.side_succ hm1) p.1 p.2 e)⁻¹))) := by
  rw [prod_w, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  unfold Flow.condDensity
  rw [sub_eq_add_neg]

theorem normFactor_eq (F : Flow K) (m : ℕ) :
    _root_.YMFlow.CondLaw.normFactor F m =
      nfac N (F.βs m) ^ Fintype.card (Link (Torus (F.side (m + 1)))) := by
  simp only [_root_.YMFlow.CondLaw.normFactor, nfac, neg_mul]

theorem normFactor_ne (F : Flow K) (m : ℕ) :
    _root_.YMFlow.CondLaw.normFactor F m ≠ 0 ∧ _root_.YMFlow.CondLaw.normFactor F m ≠ ⊤ := by
  rw [normFactor_eq]
  exact ⟨pow_ne_zero _ (nfac_ne _).1, ENNReal.pow_ne_top (nfac_ne _).2⟩

theorem noise_cd (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N)
    (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (U : F.Fine m) (ω : Ω (F.side (m + 1)))
    (G : F.Coarse m → ℝ≥0∞) (hG : Measurable G) :
    ENNReal.ofReal (Real.exp (-(F.energyAt m hm1.prev U))) *
      ∫⁻ ζ, G (fun e => ζ e * K.Q (F.side_succ hm1) U ω e)
        ∂(noiseField N (F.side (m + 1)) (F.βs m)) =
      ∫⁻ V, _root_.YMFlow.CondLaw.normFactor F m * F.condDensity m hm1 V (U, ω) * G V
        ∂(haarField (F.side (m + 1))) := by
  rw [lintegral_noise_mul hl hr _ _ G hG]
  have h : ∀ V : F.Coarse m, _root_.YMFlow.CondLaw.normFactor F m * F.condDensity m hm1 V (U, ω) *
      G V = (ENNReal.ofReal (Real.exp (-(F.energyAt m hm1.prev U))) *
        nfac N (F.βs m) ^ Fintype.card (Link (Torus (F.side (m + 1))))) *
        (G V * ∏ e, ENNReal.ofReal
          (Real.exp (-F.βs m * rho (V e * (K.Q (F.side_succ hm1) U ω e)⁻¹)))) := fun V => by
    rw [normFactor_eq, cd_eq]
    ring
  simp_rw [h]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top (nfac_ne _).2))]
  ring

theorem fullJoint_eq (hl : ∀ g : SU N, (haarSU N).map (g * ·) = haarSU N)
    (hr : ∀ g : SU N, (haarSU N).map (· * g) = haarSU N) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) :
    F.fullJoint m hm1 =
      (((haarField (F.side m)).prod (omegaLaw (F.side (m + 1)))).prod
        (haarField (N := N) (F.side (m + 1)))).withDensity
          (fun p => _root_.YMFlow.CondLaw.normFactor F m * F.condDensity m hm1 p.2 p.1) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hcd := Lib.Misc.measurable_cd F m hm1
  have hf : Measurable fun p : (F.Fine m × Ω (F.side (m + 1))) × F.Coarse m =>
      _root_.YMFlow.CondLaw.normFactor F m * F.condDensity m hm1 p.2 p.1 := hcd.const_mul _
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hg]
  unfold Flow.fullJoint
  rw [lintegral_map hg (Lib.Misc.measurable_phi F m hm1)]
  have hgφ : Measurable fun a : F.Fine m × (F.Coarse m × Ω (F.side (m + 1))) =>
      g ((a.1, a.2.2), (F.pairMap m hm1 a).2) := hg.comp (Lib.Misc.measurable_phi F m hm1)
  have hL : ∫⁻ a, g ((a.1, a.2.2), (F.pairMap m hm1 a).2)
      ∂(F.law m hm1.prev).prod ((noiseField N (F.side (m + 1)) (F.βs m)).prod
        (omegaLaw (F.side (m + 1)))) =
      ∫⁻ U, ∫⁻ ω, ∫⁻ V, _root_.YMFlow.CondLaw.normFactor F m * F.condDensity m hm1 V (U, ω) *
        g ((U, ω), V) ∂(haarField (F.side (m + 1))) ∂(omegaLaw (F.side (m + 1)))
          ∂(haarField (F.side m)) := by
    rw [lintegral_prod _ hgφ.aemeasurable]
    have hE := (Lib.Misc.isEnergy_energyAt F m hm1.prev).2
    rw [hE, lintegral_withDensity_eq_lintegral_mul]
    · refine lintegral_congr fun U => ?_
      simp only [Pi.mul_apply]
      have hU : Measurable fun y : F.Coarse m × Ω (F.side (m + 1)) =>
          g ((U, y.2), (F.pairMap m hm1 (U, y)).2) := hgφ.comp measurable_prodMk_left
      rw [lintegral_prod_symm _ hU.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω => ?_
      exact noise_cd hl hr F m hm1 U ω (fun V => g ((U, ω), V))
        (hg.comp (measurable_const.prodMk measurable_id))
    · exact (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (Lib.Misc.isEnergy_energyAt F m hm1.prev).1.measurable.neg))
    · exact hgφ.lintegral_prod_right'
  rw [hL, lintegral_prod _ (hf.mul hg).aemeasurable,
    lintegral_prod _ (hf.mul hg).lintegral_prod_right'.aemeasurable]
  rfl

end YMFlow.M1.CondLaw
