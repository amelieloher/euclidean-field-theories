module

public import SigmaModel.Proofs.Lift.InverseSource.FrameInverse
public import SigmaModel.Proofs.Lift.InverseSource.EvalCommon

/-! L4034–L4039. The polynomial source expansion gives a logarithmic
local budget, and the global source and polynomial jets give a common
polynomial strength budget. -/

public section

namespace SigmaModel.LiftInverseSource

open LiftFlatScore Filter Set
open scoped Topology

noncomputable section

variable {n L : ℕ} [NeZero L]

/-- Fixed-power jet estimates for the source and the source remainder. -/
theorem source_budgets (D : LiftStepData n L) (e : Sph n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n)
    (f₀ f₁ : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ)
    (hdeg₀ : f₀.totalDegree ≤ 2) (hdeg₁ : f₁.totalDegree ≤ 3)
    {B Kₛ K₉ : ℝ} (hB : 0 ≤ B) (hKₛ : 0 ≤ Kₛ) (hK₉ : 0 ≤ K₉)
    (h₀ : liftPolyNorm (fun _ => 1) f₀ ≤ B) (h₁ : liftPolyNorm (fun _ => 1) f₁ ≤ B)
    (esrc Eglob : ℕ) (hs : 1 ≤ Real.log D.strength) (hb : 1 ≤ D.strength)
    (hg : |spinNoise D.strength| ≤ 1)
    (hglob : ∀ p : D.CommonCoords, ‖p.1‖ ≤ Real.log D.strength ^ 45 →
      JetAt 2 (commonSource D e α) p (K₉ * D.strength ^ Eglob))
    (hsrc : LiftJetLe 2 (D.commonBox 58) (Kₛ * D.strength⁻¹ * Real.log D.strength ^ esrc)
      (fun p => commonSource D e α p - D.evalCommon f₀ p -
        spinNoise D.strength * D.evalCommon f₁ p)) :
    let s := Real.log D.strength
    let f := commonSource D e α
    let rem := fun p => f p - D.evalCommon f₀ p - spinNoise D.strength * D.evalCommon f₁ p
    let K := K₉ + Kₛ + 2 * (3 : ℝ) ^ 2 * 2 ^ 6 * B * 8
    ∀ p : D.CommonCoords, ‖p.1‖ ≤ s ^ 45 →
      JetAt 2 f p (K * D.strength ^ max Eglob 135 * (1 + ‖p.2‖) ^ 3) ∧
      JetAt 2 rem p (K * D.strength ^ max Eglob 135 * (1 + ‖p.2‖) ^ 3) ∧
      (‖p.2‖ ≤ s ^ 58 →
        JetAt 2 rem p (Kₛ * D.strength⁻¹ * s ^ esrc) ∧
        JetAt 2 f p (K * s ^ max esrc 309)) := by
  intro s f rem K p hp
  let X := (3 : ℝ) ^ 2 * 2 ^ 6 * B
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoly₀ := jointPolynomial_jet f₀ (hdeg₀.trans (by decide)) 2
    (fun _ => 1) (fun _ => le_rfl) h₀ hs p hp
  have hpoly₁ := jointPolynomial_jet f₁ hdeg₁ 2
    (fun _ => 1) (fun _ => le_rfl) h₁ hs p hp
  change JetAt 2 (D.evalCommon f₀) p (X * s ^ 135 * (1 + ‖p.2‖) ^ 3) at hpoly₀
  change JetAt 2 (D.evalCommon f₁) p (X * s ^ 135 * (1 + ‖p.2‖) ^ 3) at hpoly₁
  have hpoly₁' : JetAt 2 (fun q => spinNoise D.strength * D.evalCommon f₁ q) p
      (X * s ^ 135 * (1 + ‖p.2‖) ^ 3) :=
    (hpoly₁.smul (spinNoise D.strength)).mono (mul_le_of_le_one_left hpoly₁.nonneg hg)
  have hf := hglob p hp
  have hr := (hf.sub hpoly₀).sub hpoly₁'
  have hb₀ : 0 ≤ D.strength := zero_le_one.trans hb
  have hs' : s ≤ D.strength := by
    have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hb)
    dsimp [s]
    linarith
  let t := D.strength ^ max Eglob 135
  let z := (1 + ‖p.2‖) ^ (3 : ℕ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hz : 1 ≤ z := by dsimp [z]; exact one_le_pow₀ (by linarith [norm_nonneg p.2])
  have htb : D.strength ^ Eglob ≤ t := pow_le_pow_right₀ hb (le_max_left _ _)
  have hts : s ^ 135 ≤ t := (pow_le_pow_left₀ (zero_le_one.trans hs) hs' _).trans
    (pow_le_pow_right₀ hb (le_max_right _ _))
  have hK' : K₉ + 2 * X ≤ K := by dsimp [K, X]; linarith [hX]
  have hfg : K₉ * D.strength ^ Eglob ≤ K * t * z := by
    calc
      _ ≤ K₉ * t := by gcongr
      _ ≤ K * t := by
        apply mul_le_mul_of_nonneg_right _ ht
        linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hz
  refine ⟨hf.mono hfg, hr.mono ?_, fun hp' => ?_⟩
  · change K₉ * D.strength ^ Eglob + X * s ^ 135 * z + X * s ^ 135 * z ≤ K * t * z
    have h1 := mul_le_mul_of_nonneg_left htb hK₉
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hts hX)
      (zero_le_one.trans hz)
    nlinarith [mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hz),
      mul_le_mul_of_nonneg_left hz (show 0 ≤ K₉ * D.strength ^ Eglob by positivity),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' ht) (zero_le_one.trans hz)]
  · have hbox : p ∈ D.commonBox 58 := by
      refine ⟨hp, ?_⟩
      simpa only [Nat.cast_ofNat, ← Real.rpow_natCast] using hp'
    have hrem : JetAt 2 rem p (Kₛ * D.strength⁻¹ * s ^ esrc) :=
      ⟨hr.smooth, fun j hj => hsrc.2 j hj p hbox⟩
    refine ⟨hrem, ?_⟩
    have hadd := (hrem.add hpoly₀).add hpoly₁'
    refine (hadd.congr (Eventually.of_forall fun q => by dsimp [rem]; ring)).mono ?_
    have hpow : 1 + ‖p.2‖ ≤ 2 * s ^ 58 := by linarith [one_le_pow₀ (n := 58) hs]
    have hb' : D.strength⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
    have hlocal : X * s ^ 135 * (1 + ‖p.2‖) ^ 3 ≤ 8 * X * s ^ 309 := by
      calc
        _ ≤ X * s ^ 135 * (2 * s ^ 58) ^ 3 := by gcongr
        _ = _ := by rw [mul_pow, ← pow_mul]; ring
    have hrem' : Kₛ * D.strength⁻¹ * s ^ esrc ≤ Kₛ * s ^ max esrc 309 := by
      calc
        _ ≤ Kₛ * s ^ esrc := by
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hKₛ hb') (by positivity)
        _ ≤ _ := by gcongr; exact le_max_left _ _
    have hlocal' := hlocal.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs (le_max_right esrc 309)) (show 0 ≤ 8 * X by positivity))
    have hk : Kₛ + 2 * (8 * X) ≤ K := by dsimp [K, X]; linarith
    calc
      _ ≤ (Kₛ + 2 * (8 * X)) * s ^ max esrc 309 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)

end

end SigmaModel.LiftInverseSource
