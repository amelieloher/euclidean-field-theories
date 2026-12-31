module

public import SigmaModel.Proofs.Mass.Trial.Graph
public import SigmaModel.Proofs.Mass.Trial.Geometry
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Flow

/-! The rotation derivative of the angle test for MassAngleTrial, L6349–L6351 and L6368. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace SigmaModel.MassTrial

open FormCalc Bg

variable {n R ℓ M : ℕ} [NeZero R]

private theorem chord_derivative {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : SpinSkew (rotation A)) (α : ℝ) {u : ℝ → Amb n} (v : Amb n)
    (hu : HasDerivAt u (rotation A (u 0)) 0) :
    HasDerivAt (fun t => massChord α (u t) v)
      (-α * massAngleWeight α A (u 0) v) 0 := by
  have hn := (hu.sub_const v).norm_sq
  have hs := (hn.const_mul (α^2)).const_add 1
  have hpos : 0 < 1 + α^2 * ‖u 0 - v‖^2 := by positivity
  have hh := hs.sqrt hpos.ne'
  change HasDerivAt (fun t => massChord α (u t) v)
    (α ^ 2 * (2 * ⟪u 0 - v, rotation A (u 0)⟫_ℝ) /
      (2 * massChord α (u 0) v)) 0 at hh
  convert hh using 1
  have hzero : ⟪u 0, rotation A (u 0)⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (skew_self hA _)
  rw [inner_sub_left, hzero, zero_sub]
  have hv : ⟪v, rotation A (u 0)⟫_ℝ = ⟪rotation A (u 0), v⟫_ℝ :=
    real_inner_comm _ _
  rw [hv]
  change -α * (α * ⟪rotation A (u 0), v⟫_ℝ / massChord α (u 0) v) = _
  have hp : massChord α (u 0) v ≠ 0 := by linarith [chord_one_le α (u 0) v]
  field_simp

/-- The short-box rotation acts on the first direction by its generator and
leaves the distant direction fixed. -/
theorem angle_derivative (o v : Site R R) (y : (MobOffset ℓ → Amb n) → Amb n)
    (α : ℝ) (μ : Measure (Config (Site R R) n))
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : SpinSkew (rotation A))
    (heq : ∀ (g : Amb n ≃ₗᵢ[ℝ] Amb n) q, y (ambient (rotConfig g q)) = g (y (ambient q)))
    (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) (massAngleCentred μ y α o v))
    (hin : ∀ d : MobOffset ℓ, massRotationProfile o ℓ M (mobSite o d) = 1)
    (hout : ∀ d : MobOffset ℓ, mobSite (o + v) d ∉ massRotationBox o ℓ M)
    (q : Config (Site R R) n) :
    fderiv ℝ (massAngleCentred μ y α o v) (ambient q) (profileVelocity o ℓ M A q) =
      -α * massAngleWeight α A (y (ambient (mobCellSpins o q)))
        (y (ambient (mobCellSpins (o+v) q))) := by
  obtain ⟨g, _, hg0, _, hgd⟩ := RotationFlow.proof n (rotation A) hA
  let Q (t : ℝ) := siteRot (fun x => g (massRotationProfile o ℓ M x * t)) q
  have h0 : ambient (Q 0) = ambient q := by
    funext x
    simp [Q, siteRot, ambient, rotSpin, hg0]
  have hcurve : HasDerivAt (fun t => ambient (Q t)) (profileVelocity o ℓ M A q) 0 := by
    apply hasDerivAt_pi.mpr
    intro x
    have hinner : HasDerivAt (fun t : ℝ => massRotationProfile o ℓ M x * t)
        (massRotationProfile o ℓ M x) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (massRotationProfile o ℓ M x)
    have h := (hgd (massRotationProfile o ℓ M x * 0) (q x : Amb n)).scomp 0 hinner
    have hrot : rotation A (q x : Amb n) = Matrix.toEuclideanLin A (q x : Amb n) :=
      DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A) _
    simpa [Q, siteRot, ambient, rotSpin, hg0, profileVelocity, rotField,
      Function.comp_def, mul_comm, hrot] using h
  let u := y (ambient (mobCellSpins o q))
  let w := y (ambient (mobCellSpins (o+v) q))
  have hu (t : ℝ) : y (ambient (mobCellSpins o (Q t))) = g t u := by
    have he : mobCellSpins (s := ℓ) o (Q t) = rotConfig (g t) (mobCellSpins o q) := by
      funext d
      simp [Q, siteRot, mobCellSpins, rotConfig, hin]
    rw [he, heq]
  have hw (t : ℝ) : y (ambient (mobCellSpins (o+v) (Q t))) = w := by
    congr 2
    funext d
    apply Subtype.ext
    simp [Q, siteRot, mobCellSpins, rotSpin, profile_outside o ℓ M _ (hout d), hg0]
  have hFcurve := (hF.differentiable (by simp) (ambient q)).hasFDerivAt
  rw [← h0] at hFcurve
  have hh := hFcurve.comp_hasDerivAt 0 hcurve
  rw [h0] at hh
  have he (t : ℝ) : massAngleCentred μ y α o v (ambient (Q t)) =
      massChord α (g t u) w - ∫ η, massAngleRaw y α o v (ambient η) ∂μ := by
    unfold massAngleCentred massAngleRaw
    change massChord α (y (ambient (mobCellSpins o (Q t))))
      (y (ambient (mobCellSpins (o+v) (Q t)))) - _ = _
    rw [hu, hw]
  have hrot : HasDerivAt (fun t => g t u) (rotation A (g 0 u)) 0 := hgd 0 u
  have htest := (chord_derivative hA α w hrot).sub_const
    (∫ η, massAngleRaw y α o v (ambient η) ∂μ)
  change HasDerivAt (fun t => massAngleCentred μ y α o v (ambient (Q t))) _ 0 at hh
  rw [show (fun t => massAngleCentred μ y α o v (ambient (Q t))) = _ from funext he] at hh
  have h := hh.unique htest
  simpa [hg0, u, w] using h

end SigmaModel.MassTrial
