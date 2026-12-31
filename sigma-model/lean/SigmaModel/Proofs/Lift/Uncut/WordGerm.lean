module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Loc.Near.Ambient

/-! Passage from ambient jets and local trace identities to rotation-word bounds,
L4016 (LiftUncutSmooth). -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg LiftFlatScore Filter
open scoped Topology

noncomputable section

/-- Rotation words depend only on the germ of the prescribed sphere function. -/
theorem local_ambient_word {I : Type} [Fintype I] {n : ℕ}
    (w : LocWord I n) (hw : w.IsUnit) (p : Config I n)
    (G : (I → Amb n) → ℝ) (F : Config I n → ℝ)
    (hF : ∀ᶠ v in 𝓝 p, G (ambientConfig v) = F v) :
    locWordDeriv w F p = locWordDeriv w (fun v => G (ambientConfig v)) p := by
  let ψ := fun t => locSpinFlow w t p
  have hψA : Continuous (fun t => ambientConfig (ψ t)) := by
    simp only [ψ, LocNear.spin_flow_ambient w hw]
    exact (LocNear.smooth_ambient_flow w 0).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hψ : Continuous ψ := by
    refine continuous_pi fun i => continuous_induced_rng.mpr ?_
    exact (continuous_apply i).comp hψA
  have h0 : ψ 0 = p := by
    funext i
    exact Subtype.ext (congrFun (LocNear.zero_ambient_flow w hw p) i)
  have ht : Tendsto ψ (𝓝 0) (𝓝 p) := h0 ▸ hψ.continuousAt.tendsto
  have heq : (fun v => G (ambientConfig v)) =ᶠ[𝓝 p] F := hF
  have he := (heq.comp_tendsto ht).iteratedFDeriv ℝ w.length
  exact (congrArg (fun A => A (fun j => Pi.single j 1)) he.eq_of_nhds).symm

open Classical in
/-- A pointwise ambient jet bound controls a sphere rotation word of any length. -/
theorem ambient_word_bound (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type} [Fintype I] {n : ℕ}
      (p : Config I n) (G : (I → Amb n) → ℝ) (F : Config I n → ℝ) (N : ℝ),
      (∀ᶠ v in 𝓝 p, G (ambientConfig v) = F v) →
      LiftFlatScore.JetAt r G (ambientConfig p) N →
      ∀ (w : LocWord I n), w.length = r → w.IsUnit →
      |locWordDeriv w F p| ≤ C*N := by
  cases r with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro I _ n p G F N hF hG w hw hunit
    rw [local_ambient_word w hunit p G F hF]
    rw [LocNear.ambient_word_jet w hunit p _ G (fun _ => rfl) (by rw [hw]; exact hG.smooth)]
    have he : w = [] := List.length_eq_zero_iff.mp hw
    rw [he, rotWord, one_mul, ← Real.norm_eq_abs]
    simpa only [norm_iteratedFDeriv_zero] using hG.norm_le 0 le_rfl
  | succ r =>
    obtain ⟨C, hC, hbound⟩ := RotWordAmbient.proof (r+1) (by omega)
    refine ⟨C, hC, ?_⟩
    intro I _ n p G F N hF hG w hw hunit
    have hs : ContDiffAt ℝ w.length G (ambientConfig p) := by rw [hw]; exact hG.smooth
    rw [local_ambient_word w hunit p G F hF,
      LocNear.ambient_word_jet w hunit p _ G (fun _ => rfl) hs, ← Real.norm_eq_abs]
    exact hbound n G p N hG.smooth (fun m _ hm => hG.norm_le m hm)
      w hw (fun a ha => (hunit a ha).2)

end

end SigmaModel.LiftUncutSmoothProof
