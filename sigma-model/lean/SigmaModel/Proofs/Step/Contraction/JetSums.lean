module

public import SigmaModel.Proofs.Tools.JetLe.Algebra
public import SigmaModel.Defs.Step.Over

/-! Finite sums and equality on the open rotation test region, L1883–L1893. -/

public section

namespace SigmaModel.Tools

variable {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G] {n r : ℕ}
  {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
  {N : ℝ} {f g : Config G n → 𝕜}

theorem jetLe_congr_test (hu : 0 < u) (h : T.JetLe r u o E f N)
    (he : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → f q = g q) :
    T.JetLe r u o E g N := by
  obtain ⟨a, ha, hb⟩ := h
  refine ⟨a, ha, fun j hj q hq A hA => ?_⟩
  have he' : (fun z => f (rotateSpins A z q)) =ᶠ[nhds 0]
      fun z => g (rotateSpins A z q) := by
    filter_upwards [LogSmooth.rotate_good hu q hq j A] with z hz
    exact he _ hz
  rw [← (he'.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hb j hj q hq A hA

theorem smoothLe_congr_test (hu : 0 < u) (h : T.SmoothLe r u o E f N)
    (he : ∀ q, (∀ e ∈ E, ‖T.diff q e‖ < 4 * u) → f q = g q) :
    T.SmoothLe r u o E g N := by
  refine ⟨?_, jetLe_congr_test hu h.2 he⟩
  intro q hq m A
  have he' : (fun z => f (rotateSpins A z q)) =ᶠ[nhds 0]
      fun z => g (rotateSpins A z q) := by
    filter_upwards [LogSmooth.rotate_good hu q hq m A] with z hz
    exact he _ hz
  exact (h.1 q hq m A).congr_of_eventuallyEq he'.symm

theorem smoothLe_sum {J : Type} (S : Finset J) {b : J → ℝ} {F : J → Config G n → 𝕜}
    (h : ∀ i ∈ S, T.SmoothLe r u o E (F i) (b i)) :
    T.SmoothLe r u o E (fun q => ∑ i ∈ S, F i q) (∑ i ∈ S, b i) :=
  ⟨fun q hq m A => ContDiffAt.sum fun i hi => (h i hi).1 q hq m A,
    jetLe_sum S (fun i hi => (h i hi).2) fun i hi => (h i hi).1⟩

theorem smoothLe_mono_set {E' : Finset (EdgeOf G)}
    (h : T.SmoothLe r u o E f N) (he : E ⊆ E') : T.SmoothLe r u o E' f N :=
  ⟨fun q hq => h.1 q (fun e hm => hq e (he hm)), jetLe_mono_set h.2 he⟩

end SigmaModel.Tools
