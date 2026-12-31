module

public import SigmaModel.Proofs.Mass.Trial.Estimate
public import SigmaModel.Proofs.Mass.Trial.Constants

/-! MassAngleTrial on a fixed admitted torus, L6361–L6373. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MassTrial

open FormCalc

variable {n R ℓ M t h k : ℕ} [NeZero R]

/-- The common geometric and analytic bounds for the two local directions. -/
structure LocalData (β b : ℝ) (o : Site R R)
    (y : (MobOffset ℓ → Amb n) → Amb n) (C Cg η : ℝ) : Prop where
  cell_pos : 1 ≤ ℓ
  cell_le : ℓ ≤ M
  long_le : M ≤ t
  box_fit : 8 * (M+2) ≤ R
  long_fit : 2 * (t+ℓ) ≤ R
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) y
  equivariant : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, y (ambient (rotConfig g q)) = g (y (ambient q))
  norm_le : ∀ q : Config (MobOffset ℓ) n, ‖y (ambient q)‖ ≤ 1
  test_smooth : ContDiff ℝ (↑(⊤ : ℕ∞))
    (massAngleCentred (torusLaw β R R n) y (Real.sqrt (b/h)) o ((t : ZMod R), 0))
  gradient : ‖cls (𝕜 := ℝ) (torusLaw β R R n) (massDifferential
    (massAngleCentred (torusLaw β R R n) y (Real.sqrt (b/h)) o ((t : ZMod R), 0)))‖ ≤
      Cg*Real.sqrt β/(ℓ*Real.sqrt h)
  chord : eLpNorm (fun q : Config (Site R R) n =>
    y (ambient (mobCellSpins o q)) - y (ambient (mobCellSpins (o+massAngleAcross M) q)))
      2 (torusLaw β R R n) ≤ ENNReal.ofReal (C * Real.sqrt ((1+(k:ℝ))/b))
  nondegenerate : η ≤ ∫ q, ∑ a ∈ planes n, (massAngleWeight (Real.sqrt (b/h))
    (planeGen a.1 a.2) (y (ambient (mobCellSpins o q)))
    (y (ambient (mobCellSpins (o+((t : ZMod R),0)) q))))^2 ∂torusLaw β R R n

/-- The local hypotheses imply the real graph trial inequality with constants
chosen uniformly in the cell, stiffness, and torus side. -/
theorem local_trial {β b C Cg η D δ C₁ C₂ : ℝ}
    (hn : 0 < n) (hb : 0 < b) (hβ : 0 < β) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hC : 0 < C) (hCg : 0 < Cg) (hη : 0 < η) (hD : 1 ≤ D) (hδ : 0 < δ)
    (h₁ : 0 < C₁) (h₂ : 0 < C₂) (hkδ : δ*h/2 ≤ (k:ℝ))
    (hshift : 1+(k:ℝ) ≤ 2*δ*h)
    (hAD : ∀ a ∈ planes n, ‖rotation (planeGen a.1 a.2)‖ ≤ D)
    (herr : 2*D^2*C*Real.sqrt (2*δ) ≤ η/(1+(planes n).card)/2)
    (hsmall : C₁*Real.sqrt (2/δ)*Cg/Real.sqrt h ≤ η/(1+(planes n).card)/(4*D))
    (hscore : MassRotationEstimate n R β ℓ M
      (fun f d => C₁*Real.sqrt (b/k)*(f + (ℓ:ℝ)/Real.sqrt β*d)))
    (hres : MassRotationEstimate n R β ℓ M
      (fun _ d => C₂*M*Real.sqrt (b/β)*d))
    (o : Site R R) (y : (MobOffset ℓ → Amb n) → Amb n)
    (S : LocalData (M := M) (t := t) (h := h) (k := k) β b o y C Cg η) :
    MassRealTrial (torusLaw β R R n)
      (massAngleCentred (torusLaw β R R n) y (Real.sqrt (b/h)) o ((t : ZMod R),0)
        ∘ ambient)
      (η/(1+(planes n).card)/(2*D)/(2*(C₁*Real.sqrt (2/δ)+C₂)))
      (M*Real.sqrt (h/β)) := by
  let μ := torusLaw β R R n
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw hn β R R
  let α := Real.sqrt (b/h)
  let v := ((t : ZMod R), (0 : ZMod R))
  let Y (o : Site R R) (q : Config (Site R R) n) := y (ambient (mobCellSpins o q))
  let p (a : Fin n × Fin n) (q : Config (Site R R) n) :=
    massAngleWeight α (planeGen a.1 a.2) (Y o q) (Y (o+v) q)
  let e := η/(1+(planes n).card)
  let τ := e/(2*D)
  have hα : 0 < α := by
    have : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    positivity
  have hD' : 0 < D := by linarith
  have hY (u : Site R R) : Continuous (Y u) := continuous_cellDirection S.smooth.continuous u
  have hp (a : Fin n × Fin n) : Continuous (p a) :=
    continuous_weight α (planeGen a.1 a.2) (hY o) (hY (o+v))
  obtain ⟨a, ha, hap⟩ := select_plane (μ := μ) p hη (fun a _ =>
    ((hp a).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    S.nondegenerate
  let A := planeGen a.1 a.2
  have hA := plane_rotation_skew a.1 a.2
  let χ (q : Config (Site R R) n) :=
    massAngleWeight α A (Y (o+massAngleAcross M) q) (Y (o+v) q) / D
  have hχ : Measurable χ := ((continuous_weight α A (hY (o+massAngleAcross M))
    (hY (o+v))).div_const D).measurable
  have hout (d : MobOffset ℓ) : mobSite (o+v) d ∉ massRotationBox o ℓ M :=
    long_outside o t S.long_le S.cell_le (by have := S.box_fit; omega) S.long_fit d
  have hdep : DependsOn χ (↑(massRotationBox o ℓ M) : Set (Site R R))ᶜ :=
    exterior_depends α D A (o+massAngleAcross M) (o+v) _ (across_outside o S.cell_le S.box_fit)
      hout
  obtain ⟨hχb, hpair⟩ := weight_pair (μ := μ) (hY o) (hY (o+massAngleAcross M))
    (hY (o+v)) (fun q => S.norm_le _) hα.le hD' hA (hAD a ha)
    (show 0 ≤ C*Real.sqrt ((1+(k:ℝ))/b) by positivity) S.chord
  change (∫ q, (p a q)^2 ∂μ) ≤ D*(∫ q, χ q*p a q ∂μ) +
    2*D^2*α*(C*Real.sqrt ((1+(k:ℝ))/b)) at hpair
  have hshift' : 2*D^2*α*(C*Real.sqrt ((1+(k:ℝ))/b)) ≤ e/2 := by
    have hh' : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    have heq : α * Real.sqrt ((1+(k:ℝ))/b) = Real.sqrt ((1+(k:ℝ))/h) := by
      dsimp [α]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp
    calc
      _ = 2*D^2*C*Real.sqrt ((1+(k:ℝ))/h) := by rw [← heq]; ring
      _ ≤ 2*D^2*C*Real.sqrt (2*δ) := by
        gcongr
        apply (div_le_iff₀ hh').2
        linarith
      _ ≤ _ := herr
  have hsignal : τ ≤ ∫ q, χ q*p a q ∂μ := by
    have h := hap.trans hpair
    change e ≤ _ at h
    apply (div_le_iff₀ (show 0 < 2*D by positivity)).mpr
    nlinarith
  let F := massAngleCentred μ y α o v
  let W := scalarGraph (μ := μ) F S.test_smooth
  have hW : ‖W.val.snd‖ ≤ Cg*Real.sqrt β/(ℓ*Real.sqrt h) := by
    rw [scalarGraph_snd]
    exact S.gradient
  intro V
  have hbound := weighted_trial (C₁ := C₁*Real.sqrt (b/k))
    (C₂ := C₂*M*Real.sqrt (b/β)) (by positivity) ((ℓ:ℝ)/Real.sqrt β) (by positivity)
    hscore hres o a ha χ hχ hχb hdep W V
  have hidentity := action_scalar o ℓ M A hA (ν := μ) F S.test_smooth
  have hident : (fun q => χ q * massRotationAction o ℓ M A W.val.snd q) =ᵐ[μ]
      fun q => -α*(χ q*p a q) := by
    filter_upwards [hidentity] with q hq
    rw [hq]
    have he := angle_derivative (M := M) o v y α μ A hA S.equivariant S.test_smooth
      (fun d => (cell_profile o S.cell_le (by have := S.box_fit; omega) d).2) hout q
    change χ q * fderiv ℝ (massAngleCentred μ y α o v) (ambient q)
      (profileVelocity o ℓ M A q) = _
    rw [he]
    change χ q * (-α * p a q) = _
    ring
  change |∫ q, χ q*massRotationAction o ℓ M A W.val.snd q ∂μ| ≤ _ at hbound
  rw [integral_congr_ae hident, integral_const_mul, abs_mul, abs_neg, abs_of_pos hα] at hbound
  have hτ := (mul_le_mul_of_nonneg_left (hsignal.trans (le_abs_self _)) hα.le).trans hbound
  rw [scalarGraph_fst] at hτ
  apply trial_arithmetic hb hβ hh hk S.cell_pos S.cell_le hδ hkδ h₁ h₂ hCg
    (norm_nonneg _) (norm_nonneg _) hW
  · convert hsmall using 1
    ring
  · exact hτ

end SigmaModel.MassTrial
