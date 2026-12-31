module

public import SigmaModel.Statements.Stiff.GridParts
public import SigmaModel.Proofs.Stiff.MatchedPatch.Mixture

/-!
# `DiskIncrement` (Paper 2, Step 4, P2:L2858–2871)

The mixed derivative of the free energy of a mixture in its two parameters, integrated over the
unit square. The weight is that of the endpoint `(false, false)`, which contains the common part
`J`; the other coefficients of the mixture are bounded and continuous on the disk, and
`MixtureLog.abs_secondDiff_le` applies.
-/

public section

open MeasureTheory SigmaModel.Stiff

namespace SigmaModel

namespace DiskIncrement

variable {ι : Type} [Fintype ι] {d : ℕ}

private theorem measurableSet_diskDomain (σ : ℝ) :
    MeasurableSet (diskDomain σ : Set (EuclidCoords ι d)) := by
  have h : (diskDomain σ : Set (EuclidCoords ι d)) =
      ⋂ x, {z | ‖euclidSite z x‖ < diskRadius σ} := by
    ext z
    simp [diskDomain]
  rw [h]
  refine MeasurableSet.iInter fun x => (isOpen_lt ?_ continuous_const).measurableSet
  exact ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun a => continuous_apply (x, a))).norm

/-- Integrals in the law on the disk as quotients. -/
private theorem integral_diskLaw (σ b : ℝ) (W : EuclidCoords ι d → ℝ)
    (hW : IntegrableOn (fun z => Real.exp (-b * W z)) (diskDomain σ))
    (φ : EuclidCoords ι d → ℝ) :
    ∫ z, φ z ∂(diskLaw σ b W) =
      (∫ z in diskDomain σ, φ z * Real.exp (-b * W z)) / diskPartition σ b W := by
  have hZ : 0 ≤ diskPartition σ b W := integral_nonneg fun _ => (Real.exp_pos _).le
  rw [diskLaw, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hZ),
    integral_withDensity_eq_integral_toReal_smul₀ hW.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

end DiskIncrement

open DiskIncrement in
/-- The mixed second difference of the free energies of the four potentials on the disk is at
most the bound of the mixed difference of the potentials plus that of the covariance
(P2:L2858–2871). -/
theorem DiskIncrement.proof : DiskIncrement.Stmt := by
  intro ι _ _ d σ b X₁ X₂ hb _ _ G J hG hJ hint hC hcov F
  set μ := (volume : Measure (EuclidCoords ι d)).restrict (diskDomain σ) with hμ
  have hmem : ∀ᵐ z ∂μ, z ∈ diskDomain σ := ae_restrict_mem (measurableSet_diskDomain σ)
  have hm : ∀ t a, AEStronglyMeasurable (G t a) μ := fun t a =>
    (hG t a).1.aestronglyMeasurable (measurableSet_diskDomain σ)
  choose K hK using fun t a => (hG t a).2
  have bK : ∀ t a, ∀ᵐ z ∂μ, |G t a z| ≤ K t a := fun t a => hmem.mono (hK t a)
  have bsub : ∀ t a t' a', ∀ᵐ z ∂μ, |G t a z - G t' a' z| ≤ K t a + K t' a' := by
    intro t a t' a'
    filter_upwards [bK t a, bK t' a'] with z h1 h2
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  set w := fun z => Real.exp (-b * (G false false z + J z)) with hw
  set A := fun z => G true false z - G false false z with hA
  set B := fun z => G false true z - G false false z with hB
  set C := fun z => G true true z - G true false z - G false true z + G false false z with hC'
  have hwint : Integrable w μ := (hint false false).1
  have hwpos : 0 < ∫ z, w z ∂μ := (hint false false).2
  -- the potential of the mixture, split at the endpoint `(false, false)`
  have hsplit : ∀ u v z, Real.exp (-b * (diskMix G u v z + J z)) =
      w z * Real.exp (-b * (u * A z + v * B z + u * v * C z)) := by
    intro u v z
    rw [hw, ← Real.exp_add]
    congr 1
    simp only [diskMix, A, B, C]
    ring
  have hmA : AEStronglyMeasurable A μ := (hm _ _).sub (hm _ _)
  have hmB : AEStronglyMeasurable B μ := (hm _ _).sub (hm _ _)
  have hmC : AEStronglyMeasurable C μ := (((hm _ _).sub (hm _ _)).sub (hm _ _)).add (hm _ _)
  have bC : ∀ᵐ z ∂μ, |C z| ≤ X₁ := hmem.mono hC
  have hmix : ∀ u v : ℝ,
      IntegrableOn (fun z => Real.exp (-b * (diskMix G u v z + J z))) (diskDomain σ) := by
    intro u v
    have hme : AEStronglyMeasurable
        (fun z => Real.exp (-b * (u * A z + v * B z + u * v * C z))) μ :=
      Real.continuous_exp.comp_aestronglyMeasurable
        ((((hmA.const_mul u).add (hmB.const_mul v)).add (hmC.const_mul (u * v))).const_mul (-b))
    refine (hwint.mul_bdd (c := Real.exp (b * (|u| * (K true false + K false false) +
      |v| * (K false true + K false false) + |u * v| * X₁))) hme ?_).congr
      (ae_of_all _ fun z => (hsplit u v z).symm)
    filter_upwards [bsub true false false false, bsub false true false false, bC]
      with z h1 h2 h3
    have hs : |u * A z + v * B z + u * v * C z| ≤
        |u| * (K true false + K false false) + |v| * (K false true + K false false) +
          |u * v| * X₁ := by
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul u, abs_mul v, abs_mul (u * v)]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hs) hb.le
    linarith
  have key := MixtureLog.abs_secondDiff_le (μ := μ) (w := w) (A := A) (B := B) (C := C)
    (b := b) (X₁ := X₁) (X₂ := X₂) hb hwint (ae_of_all _ fun _ => (Real.exp_pos _).le) hwpos
    hmA hmB hmC (bsub _ _ _ _) (bsub _ _ _ _) bC (by
      intro u v hu0 hu1 hv0 hv1 ρ
      have h := hcov u v hu0 hu1 hv0 hv1
      have hZ : diskPartition σ b (fun z => diskMix G u v z + J z) = ∫ z, ρ z ∂μ :=
        integral_congr_ae (ae_of_all _ fun z => hsplit u v z)
      have hI : ∀ φ : EuclidCoords ι d → ℝ,
          ∫ z, φ z ∂(diskLaw σ b (fun z => diskMix G u v z + J z)) =
            (∫ z, φ z * ρ z ∂μ) / ∫ z, ρ z ∂μ := by
        intro φ
        rw [integral_diskLaw σ b _ (hmix u v), hZ]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun z => by simp only [hsplit u v z, ρ])
      have hf : (fun z => (1 - v) * (G true false z - G false false z) +
          v * (G true true z - G false true z)) = fun z => A z + v * C z := by
        funext z
        simp only [A, C]
        ring
      have hg : (fun z => (1 - u) * (G false true z - G false false z) +
          u * (G true true z - G true false z)) = fun z => B z + u * C z := by
        funext z
        simp only [B, C]
        ring
      rw [hf, hg, euclidCov, hI, hI, hI] at h
      exact h)
  have hF : ∀ (t a : Bool) (u v : ℝ), (∀ z, diskMix G u v z = G t a z) →
      F t a = Real.log (∫ z, w z * Real.exp (-b * (u * A z + v * B z + u * v * C z)) ∂μ) / b := by
    intro t a u v h
    change Real.log (∫ z, Real.exp (-b * (G t a z + J z)) ∂μ) / b = _
    congr 2
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [← hsplit u v z, h z])
  rw [hF true true 1 1 (fun z => by simp [diskMix]),
    hF false true 0 1 (fun z => by simp [diskMix]),
    hF true false 1 0 (fun z => by simp [diskMix]),
    hF false false 0 0 (fun z => by simp [diskMix])]
  exact key

end SigmaModel
