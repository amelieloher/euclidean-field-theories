module

public import SigmaModel.Proofs.Hist.RunLaw.Reference
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Sequential sampling from independent coordinates, for `CalSimulator`, P2:L4633–4635

For a prescribed sequence, each measurable update uses the current state and its
fresh coordinate. Its joint density is the product of the successive densities.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalSimulator

noncomputable section Sequential

variable {A : Type*} [MeasurableSpace A] {m : ℕ}

def sampleSequence {W M : Fin m → Type*}
    (sample : ∀ i, A → W i → M i) (next : ∀ i, A → M i → A)
    (a : A) (w : ∀ i, W i) : ∀ i, M i := by
  induction m generalizing a with
  | zero => exact fun i => i.elim0
  | succ m ih =>
    let x := sample 0 a (w 0)
    exact Fin.cons x (ih (fun i => sample i.succ) (fun i => next i.succ)
      (next 0 a x) (fun i => w i.succ))

def sequenceDensity {M : Fin m → Type*}
    (density : ∀ i, A → M i → ℝ≥0∞) (next : ∀ i, A → M i → A)
    (a : A) (x : ∀ i, M i) : ℝ≥0∞ := by
  induction m generalizing a with
  | zero => exact 1
  | succ m ih =>
    exact density 0 a (x 0) * ih (fun i => density i.succ) (fun i => next i.succ)
      (next 0 a (x 0)) (fun i => x i.succ)

theorem measurable_sampleSequence {W M : Fin m → Type*}
    [∀ i, MeasurableSpace (W i)] [∀ i, MeasurableSpace (M i)]
    {sample : ∀ i, A → W i → M i} {next : ∀ i, A → M i → A}
    (hs : ∀ i, Measurable fun p : A × W i => sample i p.1 p.2)
    (hn : ∀ i, Measurable fun p : A × M i => next i p.1 p.2) :
    Measurable fun p : A × (∀ i, W i) => sampleSequence sample next p.1 p.2 := by
  induction m with
  | zero => exact Measurable.of_eval fun i => i.elim0
  | succ m ih =>
    have h0 : Measurable fun p : A × (∀ i, W i) => sample 0 p.1 (p.2 0) :=
      (hs 0).comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
    have ht : Measurable fun p : A × (∀ i, W i) => next 0 p.1 (sample 0 p.1 (p.2 0)) :=
      (hn 0).comp (measurable_fst.prodMk h0)
    have hr := (ih (fun i => hs i.succ) (fun i => hn i.succ)).comp
      (ht.prodMk (Measurable.of_eval fun i : Fin m =>
        (measurable_pi_apply i.succ).comp measurable_snd))
    refine Measurable.of_eval fun i => ?_
    induction i using Fin.cases with
    | zero => exact h0
    | succ i => exact (measurable_pi_apply i).comp hr

theorem measurable_sequenceDensity {M : Fin m → Type*} [∀ i, MeasurableSpace (M i)]
    {density : ∀ i, A → M i → ℝ≥0∞} {next : ∀ i, A → M i → A}
    (hd : ∀ i, Measurable fun p : A × M i => density i p.1 p.2)
    (hn : ∀ i, Measurable fun p : A × M i => next i p.1 p.2) :
    Measurable fun p : A × (∀ i, M i) => sequenceDensity density next p.1 p.2 := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have h0 : Measurable fun p : A × (∀ i, M i) => (p.1, p.2 0) :=
      measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    exact ((hd 0).comp h0).mul ((ih (fun i => hd i.succ) (fun i => hn i.succ)).comp
      (((hn 0).comp h0).prodMk (Measurable.of_eval fun i : Fin m =>
        (measurable_pi_apply i.succ).comp measurable_snd)))

theorem lintegral_sampleSequence {W M : Fin m → Type*}
    [∀ i, MeasurableSpace (W i)] [∀ i, MeasurableSpace (M i)]
    (ν : ∀ i, Measure (W i)) (ρ : ∀ i, Measure (M i))
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsFiniteMeasure (ρ i)]
    {sample : ∀ i, A → W i → M i} {next : ∀ i, A → M i → A}
    {density : ∀ i, A → M i → ℝ≥0∞}
    (hs : ∀ i, Measurable fun p : A × W i => sample i p.1 p.2)
    (hn : ∀ i, Measurable fun p : A × M i => next i p.1 p.2)
    (hd : ∀ i, Measurable fun p : A × M i => density i p.1 p.2)
    (hdtop : ∀ i a x, density i a x ≠ ∞)
    (hlaw : ∀ i a, (ν i).map (sample i a) = (ρ i).withDensity (density i a))
    (a : A) (H : (∀ i, M i) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ w, H (sampleSequence sample next a w) ∂Measure.pi ν =
      ∫⁻ x, sequenceDensity density next a x * H x ∂Measure.pi ρ := by
  induction m generalizing a with
  | zero =>
    have hw : ∀ w, H (sampleSequence sample next a w) = H (fun i => i.elim0) := fun _ =>
      congrArg H (Subsingleton.elim _ _)
    have hx : ∀ x, sequenceDensity density next a x * H x = H (fun i => i.elim0) := by
      intro x
      change 1 * H x = _
      rw [one_mul, Subsingleton.elim x (fun i => i.elim0)]
    simp only [hw, hx, lintegral_const, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty,
      mul_one]
  | succ m ih =>
    have hm : Measurable fun w : (∀ i, W i) => sampleSequence sample next a w :=
      (measurable_sampleSequence hs hn).comp measurable_prodMk_left
    have hdm : Measurable fun x : (∀ i, M i) => sequenceDensity density next a x :=
      (measurable_sequenceDensity hd hn).comp measurable_prodMk_left
    rw [HistoryRunLaw.lintegral_pi_succ ν (show Measurable
      (fun w => H (sampleSequence sample next a w)) from hH.comp hm),
      HistoryRunLaw.lintegral_pi_succ ρ (show Measurable
        (fun x => sequenceDensity density next a x * H x) from hdm.mul hH)]
    let K (x : M 0) := ∫⁻ v, H (Fin.cons x
      (sampleSequence (fun i => sample i.succ) (fun i => next i.succ) (next 0 a x) v))
        ∂Measure.pi (fun i => ν i.succ)
    have hk : Measurable K := by
      refine Measurable.lintegral_prod_right' (f := fun p : M 0 × (∀ i : Fin m, W i.succ) =>
        H (Fin.cons p.1 (sampleSequence (fun i => sample i.succ) (fun i => next i.succ)
          (next 0 a p.1) p.2))) ?_
      have hx : Measurable fun p : M 0 × (∀ i : Fin m, W i.succ) => next 0 a p.1 :=
        (hn 0).comp (measurable_const.prodMk measurable_fst)
      have hy := (measurable_sampleSequence (fun i => hs i.succ) (fun i => hn i.succ)).comp
        (hx.prodMk measurable_snd)
      apply hH.comp (Measurable.of_eval fun i => ?_)
      induction i using Fin.cases with
      | zero => exact measurable_fst
      | succ i => exact (measurable_pi_apply i).comp hy
    change (∫⁻ w, K (sample 0 a w) ∂ν 0) = _
    have hsm : Measurable (sample 0 a) := (hs 0).comp measurable_prodMk_left
    have hdd : Measurable (density 0 a) := (hd 0).comp measurable_prodMk_left
    rw [← lintegral_map hk hsm, hlaw,
      lintegral_withDensity_eq_lintegral_mul _ hdd hk]
    refine lintegral_congr fun x => ?_
    have hHx : Measurable fun v => H (Fin.cons x v) := by
      apply hH.comp (Measurable.of_eval fun i => ?_)
      induction i using Fin.cases with
      | zero => exact measurable_const
      | succ i => exact measurable_pi_apply i
    simp only [Pi.mul_apply]
    rw [show K x = _ from ih (fun i => ν i.succ) (fun i => ρ i.succ)
      (fun i => hs i.succ) (fun i => hn i.succ) (fun i => hd i.succ)
      (fun i => hdtop i.succ) (fun i => hlaw i.succ) (next 0 a x) _ hHx]
    rw [← lintegral_const_mul' _ _ (hdtop 0 a x)]
    refine lintegral_congr fun v => ?_
    change _ = (density 0 a x * sequenceDensity (fun i => density i.succ)
      (fun i => next i.succ) (next 0 a x) v) * H (Fin.cons x v)
    exact (mul_assoc _ _ _).symm

end Sequential
end SigmaModel.CalSimulator
