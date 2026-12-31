module

public import SigmaModel.Proofs.FieldLimit.Coupling.BackwardTest
import all SigmaModel.Proofs.FieldLimit.Coupling.ProfileMap
public import SigmaModel.Statements.FieldLimit.Drift
import all SigmaModel.Proofs.Bg.Process.Torus.Existence
import all SigmaModel.Proofs.Bg.Forms.Laws.LawInstances

/-! # Scalar test inputs for the strong field approximation, L8155–L8191. -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace SigmaModel.FieldCouplingProof

open Bg Spectrum

noncomputable local instance : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance
noncomputable local instance : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance

/-- A finite weighted jet gives integrability of the profile and its Laplacian. -/
theorem fieldJet_four_integrable {f : E2 → ℝ} (hf : ContDiff ℝ 4 f)
    (hj : fieldJet 4 f < ⊤) : Integrable f ∧ Integrable (fieldLap f) := by
  have hb := fieldJet_pointwise (k := 0) (by norm_num : 0 ≤ 4) hj
  refine ⟨(fieldDecay_integral_bound hf.continuous
    (fun x => by simpa only [norm_iteratedFDeriv_zero] using hb x)).1, ?_⟩
  have hl := weighted_lap_bound (j := 2) (by exact_mod_cast hf)
    (fun i hi => fieldJet_pointwise hi hj)
  exact (fieldDecay_integral_bound
    (fieldLap_contDiff (j := 2) (by exact_mod_cast hf)).continuous
    (fun x => by simpa only [norm_iteratedFDeriv_zero] using hl 0 (by norm_num) x)).1

variable {ι : Type} {n : ℕ} {μ : Measure (Config ι n)}

/-- A vector dual drift estimate bounds each scalar residual in the same
complex form calculus. -/
theorem scalar_dual_bound [MeasurableSpace ι] (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ)
    (θ : ℝ) (Y : (E2 → ℝ) →ₗ[ℝ] FunL2 μ)
    (F : (E2 → ℝ) → Config ι n → Amb n) (i : Fin n)
    (hrep : ∀ f, Integrable f → (Y f : Config ι n → ℂ) =ᵐ[μ]
      fun q => (F f q i : ℂ))
    (c : ℝ)
    (hdual : ∀ f, ContDiff ℝ 4 f → fieldJet 4 f < ⊤ →
      ∃ y a d : Fin n → FunL2 μ,
        (∀ j, (y j : Config ι n → ℂ) =ᵐ[μ] fun q => (F f q j : ℂ)) ∧
        (∀ j, IsGenerator (gradGraph μ) (y j) (a j)) ∧
        (∀ j, (d j : Config ι n → ℂ) =ᵐ[μ] fun q => (F (fieldLap f) q j : ℂ)) ∧
        ENNReal.ofReal (Real.sqrt (∑ j, ‖P (fieldDualSymbol θ) (θ • a j - d j)‖ ^ 2)) ≤
          ENNReal.ofReal c * fieldJet 4 f) :
    ∀ f, ContDiff ℝ 4 f → fieldJet 4 f < ⊤ →
      ∃ a, IsGenerator (gradGraph μ) (Y f) a ∧
        ENNReal.ofReal ‖P (fieldDualSymbol θ) (θ • a - Y (fieldLap f))‖ ≤
          ENNReal.ofReal c * fieldJet 4 f := by
  intro f hf hj
  obtain ⟨hi, hil⟩ := fieldJet_four_integrable hf hj
  obtain ⟨y, a, d, hy, ha, hd, hbound⟩ := hdual f hf hj
  have hy' : Y f = y i := Lp.ext ((hrep f hi).trans (hy i).symm)
  have hd' : Y (fieldLap f) = d i := Lp.ext ((hrep _ hil).trans (hd i).symm)
  refine ⟨a i, hy' ▸ ha i, ?_⟩
  rw [hd']
  apply le_trans ?_ hbound
  apply ENNReal.ofReal_le_ofReal
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f := fun j => ‖P (fieldDualSymbol θ) (θ • a j - d j)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- An anchored vector norm bound gives a scalar L¹-to-L² bound on the full
integrable profile domain. -/
theorem scalar_profile_bound (Y : (E2 → ℝ) →ₗ[ℝ] FunL2 μ)
    (F : (E2 → ℝ) → Config ι n → Amb n) (i : Fin n)
    (hrep : ∀ f, Integrable f → (Y f : Config ι n → ℂ) =ᵐ[μ]
      fun q => (F f q i : ℂ))
    (h : E2 → ℝ) (hh : IsAnchorWeight h) (C : ℝ) (hC : 0 ≤ C)
    (hzero : ∀ f, Integrable f → (∫ x, f x) = 0 →
      eLpNorm (F f) 2 μ ≤ ENNReal.ofReal C * eLpNorm f 1 volume) :
    ∀ f, Integrable f → ‖Y f‖ ≤ (2 * C + ‖Y h‖) * ∫ x, |f x| := by
  apply integrable_linear_bound Y h (integral_anchorWeight hh) hh.nonneg hh.integral C hC
  intro f hfi hmass
  have heq : eLpNorm (fun q => (F f q i : ℂ)) 2 μ = ENNReal.ofReal ‖Y f‖ := by
    rw [← eLpNorm_congr_ae (hrep f hfi), ← Lp.enorm_def, ← ofReal_norm]
  have hle : eLpNorm (fun q => (F f q i : ℂ)) 2 μ ≤ eLpNorm (F f) 2 μ := by
    apply eLpNorm_mono_ae ((Lp.memLp (Y f)).aestronglyMeasurable.congr (hrep f hfi))
    exact ae_of_all _ fun q => by rw [Complex.norm_real]; exact PiLp.norm_apply_le (F f q) i
  have hI := hzero f hfi hmass
  rw [eLpNorm_one_eq_lintegral_enorm hfi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hfi, ← ENNReal.ofReal_mul hC] at hI
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  exact heq ▸ hle.trans (by simpa [Real.norm_eq_abs] using hI)

section Torus

open Bg.TorusProcessExists FormCalc

/-- Smooth potential with the correct generator and normalized torus law. -/
theorem torus_normalized_potential (n R : ℕ) [NeZero R] (hn : 0 < n) (β : ℝ) :
    ∃ U : (Site R R → Amb n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) U ∧
      torusLaw β R R n = expLaw U := by
  let V := torusAmbientEnergy β R n
  have hV : ContDiff ℝ (⊤ : ℕ∞) V := torusAmbientEnergy_smooth β R n
  obtain ⟨c, hc⟩ := Bg.normalize_expLaw hn V hV.continuous
  refine ⟨fun u => V u + c, hV.add contDiff_const, ?_⟩
  rw [torusLaw_eq_gibbs]
  exact hc

/-- The ambient torus energy, used by the stopped tests. -/
noncomputable def fieldTorusPotential (β : ℝ) (R n : ℕ) [NeZero R]
    (v : Site R R → Amb n) : ℝ :=
  ∑ i : Fin 2, ∑ x : Site R R, β / 2 * ‖v x - v (x + step R R i)‖ ^ 2

/-- Smooth scalar stopped tests on a torus with the continuum heat target.
The vector drift and anchored-value inputs here are the conclusions of
`FieldDrift` and `FieldValueAnchor` at the chosen range. -/
theorem smooth_field_backward {n R L : ℕ} [NeZero R] [NeZero L]
    (hn : 3 ≤ n) (hR : 3 ≤ R) {β : ℝ} (hβ : 0 < β)
    (ρ : ℝ → ℝ) (c : ℝ) (S : ℕ → ℝ) (k : ℕ) (m : ℝ)
    (ζ h : E2 → ℝ) (hζ : IsFieldCutoff ζ) (hh : IsAnchorWeight h) (hm : 1 ≤ m)
    (hy : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k))
    (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ]
    (hμ : μ = torusLaw β R R n)
    (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ)
    (hP : IsFormCalculus (gradGraph μ) P)
    (θ T η c₁ C : ℝ) (hθ : 0 < θ) (hT : 0 < T) (hη : 0 < η)
    (hc₁ : 0 ≤ c₁) (hC : 0 ≤ C)
    (hzero : ∀ f, Integrable f → (∫ x, f x) = 0 →
      eLpNorm (fieldSmooth (L := L) ρ c S k m ζ h f) 2 μ ≤
        ENNReal.ofReal C * eLpNorm f 1 volume)
    (hdual : ∀ f, ContDiff ℝ 4 f → fieldJet 4 f < ⊤ →
      ∃ y a d : Fin n → FunL2 μ,
        (∀ j, (y j : Config (Site R R) n → ℂ) =ᵐ[μ]
          fun q => (fieldSmooth (L := L) ρ c S k m ζ h f q j : ℂ)) ∧
        (∀ j, IsGenerator (gradGraph μ) (y j) (a j)) ∧
        (∀ j, (d j : Config (Site R R) n → ℂ) =ᵐ[μ]
          fun q => (fieldSmooth (L := L) ρ c S k m ζ h (fieldLap f) q j : ℂ)) ∧
        ENNReal.ofReal (Real.sqrt (∑ j, ‖P (fieldDualSymbol θ) (θ • a j - d j)‖ ^ 2)) ≤
          ENNReal.ofReal c₁ * fieldJet 4 f)
    {f : E2 → ℝ} (hf : ContDiff ℝ 10 f) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ j ≤ 10, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j f x‖ ≤ B)
    (hd : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 6 (backwardProfile T f t) ∧
      ∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 *
        ‖iteratedFDeriv ℝ j (backwardProfile T f t) x‖ ≤ D)
    (i : Fin n) :
    let V := fieldTorusPotential β R n
    let H := fun g w => fieldSmoothAmbient (L := L) ρ c S k m ζ h g w i
    ∃ G : ℝ × (Site R R → Amb n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) G ∧
      ∀ t ∈ Set.Icc 0 T,
        eLpNorm (fun q => G (t, ambient q) - H (backwardProfile T f t) (ambient q))
          2 μ ≤ ENNReal.ofReal (c₁ * (5 * D) + η) ∧
        eLpNorm (fun q => deriv (fun u => G (u, ambient q)) t +
          θ * spinDiffusionGen V (fun w => G (t, w)) (ambient q)) 2 μ ≤
            ENNReal.ofReal (c₁ * (5 * (1 + ‖laplacianTrace‖) * D) + (1 + θ) * η) ∧
        eLpNorm (Real.sqrt θ • (realGradientArray (fun w => G (t, w)) -
          realGradientArray (H (backwardProfile T f t)))) 2 μ ≤
            ENNReal.ofReal (c₁ * (5 * D) + Real.sqrt θ * η) := by
  let V := torusAmbientEnergy β R n
  let H := fun g (w : Site R R → Amb n) => fieldSmoothAmbient (L := L) ρ c S k m ζ h g w i
  let F := fieldSmooth (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
  have hV : ContDiff ℝ (⊤ : ℕ∞) V := torusAmbientEnergy_smooth β R n
  have hμV : μ = spinEnergyLaw V := hμ.trans (torusLaw_eq_gibbs β R n)
  have hG : IsClosedGraph (gradGraph μ) := by
    rw [hμ]
    exact (ModelClosable.proof.1 n hn β hβ).1 R R hR hR
  obtain ⟨U, hU, hnorm⟩ := torus_normalized_potential n R (by omega) β
  obtain ⟨Y, hY⟩ := fieldSmooth_L2_linear hζ hh hm hy μ i
  have hlin := scalar_profile_bound Y F i hY h hh C hC hzero
  have hscalar := scalar_dual_bound P θ Y F i hY c₁ hdual
  have hH (g : E2 → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (H g) :=
    ((EuclideanSpace.proj i).contDiff).comp (fieldSmoothAmbient_smooth hζ hh hm hy g)
  have hμU : μ = expLaw U := hμ.trans hnorm
  subst hμU
  exact smooth_backward_test (by omega : 2 ≤ n) U V hU hV hμV P hP hG θ T η c₁
    hθ hT hη hc₁ Y _ hlin H hH hY hscalar hf hB hD hb hd

end Torus

end SigmaModel.FieldCouplingProof
