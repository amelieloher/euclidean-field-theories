module

public import SigmaModel.Proofs.Cal.CancelContraction.CutoffProfile
public import SigmaModel.Proofs.Spin.Contraction.TangentAgreement
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth

/-!
# Values and tangent derivatives of the cancellation mask, P2:L4914–4918 and P2:L4938
-/

public section

namespace SigmaModel.CalCancelContraction

open Compact Bg Filter
open scoped Topology

noncomputable section

@[expose] def chordMask {X J : Type*} {n : ℕ} (χ : PassProfile 1 2) (ε : ℝ)
    (A : Finset J) (u v : J → X) (q : Config X n) : ℝ :=
  ∏ e ∈ A, χ.f (‖(q (u e) : Amb n) - (q (v e) : Amb n)‖ / ε)

theorem chordMask_bounds {X J : Type*} {n : ℕ} (χ : PassProfile 1 2) (ε : ℝ)
    (A : Finset J) (u v : J → X) (q : Config X n) :
    0 ≤ chordMask χ ε A u v q ∧ chordMask χ ε A u v q ≤ 1 :=
  ⟨Finset.prod_nonneg fun _ _ => (χ.bounds _).1,
    Finset.prod_le_one₀ (fun _ _ => (χ.bounds _).1) fun _ _ => (χ.bounds _).2⟩

theorem chordMask_plateau {X J : Type*} {n : ℕ} (χ : PassProfile 1 2) {ε : ℝ} (hε : 0 < ε)
    (A : Finset J) (u v : J → X) (q : Config X n)
    (h : ∀ e ∈ A, ‖(q (u e) : Amb n) - (q (v e) : Amb n)‖ ≤ ε) :
    chordMask χ ε A u v q = 1 := by
  exact Finset.prod_eq_one fun e he => χ.one _ ((div_le_one hε).2 (h e he))

theorem chordMask_zero {X J : Type*} {n : ℕ} (χ : PassProfile 1 2) {ε : ℝ} (hε : 0 < ε)
    (A : Finset J) (u v : J → X) (q : Config X n)
    {e : J} (he : e ∈ A) (h : 2 * ε ≤ ‖(q (u e) : Amb n) - (q (v e) : Amb n)‖) :
    chordMask χ ε A u v q = 0 :=
  Finset.prod_eq_zero he (χ.zero _ ((le_div_iff₀ hε).2 h))

/-- Along a tangent velocity each masked bond costs one inverse length scale times the
norm of the velocity difference at that bond. -/
theorem chordMask_derivative (χ : PassProfile 1 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {X J : Type} [Fintype X] {n : ℕ} {ε : ℝ}, 0 < ε →
      ∀ (A : Finset J) (u v : J → X) (q : Config X n),
      let f := normalizedExtension (chordMask χ ε A u v)
      ContDiffAt ℝ (⊤ : ℕ∞) f (ambientConfig q) ∧
      ∀ w : X → Amb n, (∀ x, inner ℝ (q x : Amb n) (w x) = 0) →
        ‖fderiv ℝ f (ambientConfig q) w‖ ≤ (C / ε) * ∑ e ∈ A, ‖w (u e) - w (v e)‖ := by
  obtain ⟨C, hC, hprofile⟩ := norm_cutoff_derivative χ
  refine ⟨C, hC, ?_⟩
  intro X J _ n ε hε A u v q f
  let raw := fun p : X → Amb n => ∏ e ∈ A, χ.f (‖p (u e) - p (v e)‖ / ε)
  let p := ambientConfig q
  let D (e : J) : (X → Amb n) →L[ℝ] Amb n :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Amb n) (u e) -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X => Amb n) (v e)
  obtain ⟨hCinf, hCd⟩ := hprofile (E := Amb n) hε
  have hraw : ContDiff ℝ (⊤ : ℕ∞) raw :=
    contDiff_prod fun e _ => hCinf.comp (D e).contDiff
  have hnonzero (x : X) : p x ≠ 0 := norm_ne_zero_iff.mp (by simp [p, ambientConfig])
  have hats : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : X → Amb n => fun x => hat (z x)) p :=
    contDiffAt_pi.mpr fun x => by
      change ContDiffAt ℝ (⊤ : ℕ∞) (hat ∘ fun z : X → Amb n => z x) p
      exact (CompactMinimumComparison.hat_smooth (hnonzero x)).comp p
        (contDiff_apply ℝ (Amb n) x).contDiffAt
  have hf : ContDiffAt ℝ (⊤ : ℕ∞) f p := by
    refine (hraw.contDiffAt.comp p hats).congr_of_eventuallyEq ?_
    have hnear : ∀ᶠ z : X → Amb n in 𝓝 p, ∀ x, z x ≠ 0 := by
      rw [Filter.eventually_all]
      exact fun x => (continuous_apply x).continuousAt.eventually_ne (hnonzero x)
    filter_upwards [hnear] with z hz
    change normalizedExtension (chordMask χ ε A u v) z = raw (fun x => hat (z x))
    unfold normalizedExtension
    rw [dite_eq_left hz]
    rfl
  refine ⟨hf, fun w hw => ?_⟩
  rw [SpinContraction.tangent_differential_agreement q w hw f raw
    (hf.differentiableAt (by simp)) (hraw.differentiable (by simp) _) ?_]
  · rw [Finset.mul_sum]
    refine product_pass_derivative A (fun e => (fun a : Amb n => χ.f (‖a‖ / ε)) ∘ D e)
      p w _ (fun e _ => (hCinf.comp (D e).contDiff).differentiable (by simp) _)
      (fun e _ => ?_) (fun e _ => ?_)
    · rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (χ.bounds _).1]
      exact (χ.bounds _).2
    · rw [((hCinf.differentiable (by simp) (D e p)).hasFDerivAt.comp p
        (D e).hasFDerivAt).fderiv]
      change ‖fderiv ℝ (fun a : Amb n => χ.f (‖a‖ / ε)) (D e p)
        (w (u e) - w (v e))‖ ≤ _
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hCd _) (norm_nonneg _))
  · intro q'
    change normalizedExtension (chordMask χ ε A u v) (fun x => (q' x : Amb n)) = _
    rw [CompactMinimumComparison.normalizedExtension_coe]
    rfl

end
end SigmaModel.CalCancelContraction
