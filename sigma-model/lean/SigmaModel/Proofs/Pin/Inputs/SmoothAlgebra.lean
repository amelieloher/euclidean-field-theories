module

public import SigmaModel.Statements.Pin.Primitive
public import SigmaModel.Proofs.Tools.History.SmoothKernel
public import SigmaModel.Proofs.Lift.Twisted.Smooth

/-! Smooth ambient traces and operations on the primitive coefficients (L4601–L4618). -/

public section

namespace SigmaModel

open MeasureTheory
open scoped Matrix ENNReal
open Bg
noncomputable section

namespace PinSmooth

variable {G : Type*} [Fintype G] {n : ℕ}

theorem const (c : ℝ) : PinSmooth (fun _ : Config G n => c) :=
  ⟨fun _ => c, contDiff_const, fun _ => rfl⟩

theorem add {f g : Config G n → ℝ} (hf : PinSmooth f) (hg : PinSmooth g) :
    PinSmooth (fun q => f q + g q) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨K,hK,eK⟩ := hg
  exact ⟨fun u => F u + K u, hF.add hK, fun q => by simp only [eF,eK]⟩

theorem sub {f g : Config G n → ℝ} (hf : PinSmooth f) (hg : PinSmooth g) :
    PinSmooth (fun q => f q - g q) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨K,hK,eK⟩ := hg
  exact ⟨fun u => F u - K u, hF.sub hK, fun q => by simp only [eF,eK]⟩

theorem mul {f g : Config G n → ℝ} (hf : PinSmooth f) (hg : PinSmooth g) :
    PinSmooth (fun q => f q * g q) := by
  obtain ⟨F,hF,eF⟩ := hf
  obtain ⟨K,hK,eK⟩ := hg
  exact ⟨fun u => F u * K u, hF.mul hK, fun q => by simp only [eF,eK]⟩

theorem div_const {f : Config G n → ℝ} (hf : PinSmooth f) (c : ℝ) :
    PinSmooth (fun q => f q / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

theorem sum {I : Type*} [Fintype I] {f : I → Config G n → ℝ}
    (hf : ∀ i, PinSmooth (f i)) : PinSmooth (fun q => ∑ i, f i q) := by
  choose F hF eF using hf
  exact ⟨fun u => ∑ i, F i u, ContDiff.sum fun i _ => hF i,
    fun q => Finset.sum_congr rfl fun i _ => eF i q⟩

theorem pullback {H : Type*} [Fintype H] {f : Config H n → ℝ}
    (hf : PinSmooth f) (e : H → G) : PinSmooth (fun q => f (q ∘ e)) := by
  obtain ⟨F,hF,eF⟩ := hf
  exact ⟨fun u => F (u ∘ e), hF.comp (contDiff_pi.mpr fun _ => by fun_prop),
    fun q => eF (q ∘ e)⟩

theorem pullback_pair {H I : Type} [Fintype H] [Fintype I]
    {f : Config H n → Config I n → ℝ} (hf : LiftTwisted.Smooth f)
    (e : H → G) (d : I → G) :
    PinSmooth (fun q => f (q ∘ e) (q ∘ d)) := by
  obtain ⟨F,hF,eF⟩ := hf
  exact ⟨fun u => F (u ∘ e, u ∘ d), hF.comp ((contDiff_pi.mpr fun _ => by fun_prop).prodMk
    (contDiff_pi.mpr fun _ => by fun_prop)), fun q => eF (q ∘ e) (q ∘ d)⟩

theorem pair {G' H : Type} [Fintype G'] [Fintype H] {f : Config G' n → Config H n → ℝ}
    (hf : PinSmooth (fun q => f (q ∘ Sum.inl) (q ∘ Sum.inr))) : LiftTwisted.Smooth f := by
  obtain ⟨F,hF,eF⟩ := hf
  refine ⟨fun u => F (Sum.elim u.1 u.2), hF.comp (contDiff_pi.mpr fun x => ?_), ?_⟩
  · cases x <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  · intro q V
    have he : ambientConfig (Sum.elim q V) = Sum.elim (ambientConfig q) (ambientConfig V) := by
      funext x
      cases x <;> rfl
    simpa only [he, Function.comp_def, Sum.elim_inl, Sum.elim_inr] using eF (Sum.elim q V)

theorem continuous {f : Config G n → ℝ} (hf : PinSmooth f) : Continuous f := by
  obtain ⟨F,hF,eF⟩ := hf
  have he : f = F ∘ ambientConfig := funext fun q => (eF q).symm
  rw [he]
  exact hF.continuous.comp LocDerivative.ambientConfig_continuous

theorem history_continuous {X : TorusChain} {J : ℕ} {f : X.LocHistory J n → ℝ}
    (hf : PinSmooth (fun q => f (X.pinHistory q))) : Continuous f := by
  have h := hf.continuous
  have hc : Continuous (X.pinConfig : X.LocHistory J n → Config (X.PinSite J) n) := by
    unfold TorusChain.pinConfig
    fun_prop
  exact h.comp hc

theorem history_memLp {X : TorusChain} {J : ℕ} {f : X.LocHistory J n → ℝ}
    (hf : PinSmooth (fun q => f (X.pinHistory q)))
    (μ : Measure (X.LocHistory J n)) [IsFiniteMeasure μ] (p : ℝ≥0∞) :
    MemLp f p μ := by
  let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    hf.history_continuous.continuousOn
  exact MemLp.of_bound hf.history_continuous.aestronglyMeasurable C
    (ae_of_all _ fun q => hC q trivial)

end PinSmooth

end
end SigmaModel

