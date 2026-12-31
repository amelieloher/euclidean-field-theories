module

public import SigmaModel.Defs.Mob.Waves
public import SigmaModel.Defs.Mob.Residual
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Restoring the original profile in the conditional pairing, L5559. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SigmaModel.MobTrialPairing

private theorem holder_two (p : ℝ) (hp : 0 < p) :
    ENNReal.HolderTriple (ENNReal.ofReal (2*p)) (ENNReal.ofReal (2*p))
      (ENNReal.ofReal p) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2*p),
    ← ENNReal.ofReal_add (by positivity : 0 ≤ (2*p)⁻¹) (by positivity),
    ← ENNReal.ofReal_inv_of_pos hp]
  congr 1
  field_simp
  norm_num

/-- A change of the first argument in a conditional gradient pairing is
bounded by the product of the two higher-moment envelopes. -/
theorem restore_pair {R n : ℕ} [NeZero R] (hn : 0 < n) (β : ℝ) (Q : Finset (Site R R))
    (p : ℝ) (hp : 2 ≤ p) (θ C Cf Cd Cg ε : ℝ) (hθ : 0 < θ)
    (hC : 0 ≤ C) (hCf : 0 ≤ Cf) (hCd : 0 ≤ Cd) (hCg : 0 ≤ Cg)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (U V D : ∀ η : Config (Site R R) n, FormCalc.FormSp ℂ (condLaw β Q η) 1)
    (T : Config (Site R R) n → ℂ)
    (hf : MobExteriorBound β Q p (Cf*ε)
      (fun η E => ‖((Real.sqrt θ)⁻¹ : ℂ)*⟪V η,D η⟫_ℂ - T η‖ ≤ E))
    (hd : MobExteriorBound β Q (2*p) (Cd*ε) (fun η E => ‖U η-V η‖ ≤ E))
    (hg : MobExteriorBound β Q (2*p) (Cg*ε)
      (fun η E => θ⁻¹*‖D η‖^2 ≤ C^2+E)) :
    MobExteriorBound β Q p ((Cf+Cd*(C+1+Cg))*ε)
      (fun η E => ‖((Real.sqrt θ)⁻¹ : ℂ)*⟪U η,D η⟫_ℂ - T η‖ ≤ E) := by
  obtain ⟨Ef,hEf,hEfext,hEfm,hEfae⟩ := hf
  obtain ⟨Ed,hEd,hEdext,hEdm,hEdae⟩ := hd
  obtain ⟨Eg,hEg,hEgext,hEgm,hEgae⟩ := hg
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β R R
  let G : Config (Site R R) n → ℝ := fun η => C+1+Eg η
  let E : Config (Site R R) n → ℝ := Ef + Ed*G
  have hG : Measurable G := measurable_const.add hEg
  have hGm : eLpNorm G (ENNReal.ofReal (2*p)) μ ≤ ENNReal.ofReal (C+1+Cg) := by
    have hconst : eLpNorm (fun _ : Config (Site R R) n => C+1)
        (ENNReal.ofReal (2*p)) μ ≤ ENNReal.ofReal (C+1) := by
      refine (eLpNorm_le_of_ae_bound (C := C+1) aestronglyMeasurable_const
        (Filter.Eventually.of_forall fun _ => ?_)).trans_eq ?_
      · exact (Real.norm_of_nonneg (by positivity : 0 ≤ C+1)).le
      · simp
    refine (eLpNorm_add_le (f := fun _ => C+1) (g := Eg)
      (ENNReal.one_le_ofReal.mpr (by linarith))).trans ?_
    rw [ENNReal.ofReal_add (by positivity : 0 ≤ C+1) hCg]
    exact add_le_add hconst (hEgm.trans (ENNReal.ofReal_le_ofReal (by nlinarith)))
  have hprod : eLpNorm (Ed*G) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (Cd*ε)*ENNReal.ofReal (C+1+Cg) := by
    let := holder_two p (by linarith)
    have h := eLpNorm_smul_le_mul_eLpNorm (μ := μ) (f := G) (φ := Ed)
      (p := ENNReal.ofReal (2*p)) (q := ENNReal.ofReal (2*p)) (r := ENNReal.ofReal p)
      hEd.aestronglyMeasurable hG.aestronglyMeasurable
    exact h.trans (mul_le_mul' hEdm hGm)
  refine ⟨E,hEf.add (hEd.mul hG),?_ ,?_ ,?_⟩
  · intro η η' h
    simp only [E, G, Pi.add_apply, Pi.mul_apply, hEfext _ _ h, hEdext _ _ h, hEgext _ _ h]
  · refine (eLpNorm_add_le (f := Ef) (g := Ed*G)
      (ENNReal.one_le_ofReal.mpr (by linarith))).trans ?_
    refine (add_le_add hEfm hprod).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  · filter_upwards [hEfae,hEdae,hEgae] with η hfa hda hga
    have hGη : 0 ≤ G η := by dsimp [G]; linarith [hga.1]
    have hnorm : (Real.sqrt θ)⁻¹*‖D η‖ ≤ G η := by
      apply (sq_le_sq₀ (by positivity) hGη).mp
      rw [mul_pow, inv_pow, Real.sq_sqrt hθ.le]
      refine hga.2.trans ?_
      dsimp [G]
      nlinarith [sq_nonneg (Eg η), mul_nonneg hC hga.1]
    refine ⟨add_nonneg hfa.1 (mul_nonneg hda.1 hGη),?_⟩
    have heq : ((Real.sqrt θ)⁻¹ : ℂ) * ⟪U η,D η⟫_ℂ - T η =
        (((Real.sqrt θ)⁻¹ : ℂ)*⟪V η,D η⟫_ℂ-T η) +
          ((Real.sqrt θ)⁻¹ : ℂ)*⟪U η-V η,D η⟫_ℂ := by
      rw [inner_sub_left]
      ring
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add hfa.2 ?_)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ (Real.sqrt θ)⁻¹ * (‖U η-V η‖*‖D η‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
      _ = ‖U η-V η‖*((Real.sqrt θ)⁻¹*‖D η‖) := by ring
      _ ≤ Ed η*G η := mul_le_mul hda.2 hnorm (by positivity) hda.1

end SigmaModel.MobTrialPairing
