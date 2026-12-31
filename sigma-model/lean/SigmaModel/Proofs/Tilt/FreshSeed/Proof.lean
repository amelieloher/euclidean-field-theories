module

public import SigmaModel.Statements.Tilt.Shared
public import SigmaModel.Proofs.Tilt.FreshSeed.Resample

/-!
# `TiltFreshSeed` (P2:L5679–5684)

A seed which is read for the first time is independent of all that was read before. The integral
is split over the finitely many names `i` of the seed. On the event that `next` names `i`, neither
the event nor `G i` depends on the value of the seed `i`, so this seed can be drawn afresh.
-/

public section

open MeasureTheory SigmaModel.Tilt
open scoped ENNReal

namespace SigmaModel

namespace TiltFreshSeed

variable {J : Type} [Fintype J] [LinearOrder J] {Ω : J → Type} [∀ j, MeasurableSpace (Ω j)]
  {N : ℕ}

/-- The seeds with the value `x` in the place `i`. -/
private def setSeed (z : Seeds J Ω N) (i : J × Fin (N+1)) (x : Ω i.1) : Seeds J Ω N :=
  (z.1, Function.update z.2 i.1 (Function.update (z.2 i.1) i.2 x))

omit [Fintype J] [∀ j, MeasurableSpace (Ω j)] in
private lemma setSeed_self (z : Seeds J Ω N) (i : J × Fin (N+1)) (x : Ω i.1) :
    (setSeed z i x).2 i.1 i.2 = x := by
  simp [setSeed]

omit [Fintype J] [∀ j, MeasurableSpace (Ω j)] in
private lemma setSeed_restore (z : Seeds J Ω N) (i : J × Fin (N+1)) (x : Ω i.1) :
    setSeed (setSeed z i x) i (z.2 i.1 i.2) = z := by
  simp [setSeed, Function.update_idem, Function.update_eq_self]

omit [Fintype J] in
private lemma measurable_setSeed (i : J × Fin (N+1)) :
    Measurable fun p : Seeds J Ω N × Ω i.1 => setSeed p.1 i p.2 := by
  have h₀ : Measurable fun p : Seeds J Ω N × Ω i.1 => (p.1.2 i.1, p.2) :=
    ((measurable_pi_apply i.1).comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have h₁ := (measurable_update' (X := fun _ : Fin (N+1) => Ω i.1) (a := i.2)).comp h₀
  exact (measurable_fst.comp measurable_fst).prodMk
    ((measurable_update' (X := fun j => Fin (N+1) → Ω j) (a := i.1)).comp
      ((measurable_snd.comp measurable_fst).prodMk h₁))

private instance : SFinite Hist.priorityReference := by
  unfold Hist.priorityReference
  infer_instance

/-- Drawing the seed `i` afresh keeps the integral. -/
private lemma lintegral_resample (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (i : J × Fin (N+1)) {h : Seeds J Ω N → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, h z ∂seedLaw ν N = ∫⁻ z, ∫⁻ x, h (setSeed z i x) ∂ν i.1 ∂seedLaw ν N := by
  have hg : Measurable fun z : Seeds J Ω N => ∫⁻ x, h (setSeed z i x) ∂ν i.1 :=
    Measurable.lintegral_prod_right'
      (f := fun p : Seeds J Ω N × Ω i.1 => h (setSeed p.1 i p.2))
      (hh.comp (measurable_setSeed i))
  unfold seedLaw
  rw [lintegral_prod _ hh.aemeasurable, lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun p => ?_
  exact lintegral_pi_pi_resample ν i.1 i.2 (f := fun a => h (p, a))
    (hh.comp measurable_prodMk_left)

/-- A function which does not depend on the seed `i` may be given a fresh value there. -/
private lemma lintegral_fresh (ν : ∀ j, Measure (Ω j)) [∀ j, IsProbabilityMeasure (ν j)]
    (i : J × Fin (N+1)) {f : Seeds J Ω N × Ω i.1 → ℝ≥0∞} (hf : Measurable f)
    (hinv : ∀ z x w, f (setSeed z i x, w) = f (z, w)) :
    ∫⁻ z, f (z, z.2 i.1 i.2) ∂seedLaw ν N = ∫⁻ z, ∫⁻ w, f (z, w) ∂ν i.1 ∂seedLaw ν N := by
  have hread : Measurable fun z : Seeds J Ω N => z.2 i.1 i.2 :=
    (measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp measurable_snd)
  have hh : Measurable fun z : Seeds J Ω N => f (z, z.2 i.1 i.2) :=
    hf.comp (measurable_id.prodMk hread)
  rw [lintegral_resample ν i hh]
  refine lintegral_congr fun z => lintegral_congr fun x => ?_
  rw [setSeed_self, hinv]

end TiltFreshSeed

open TiltFreshSeed in
theorem TiltFreshSeed.proof : TiltFreshSeed.Stmt := by
  intro J _ _ Ω _ ν _ N set next hmeas hnext G hG hinv
  let f : ∀ i : J × Fin (N+1), Seeds J Ω N × Ω i.1 → ℝ≥0∞ := fun i p =>
    if next p.1 = some i then G i p else 0
  have hf : ∀ i, Measurable (f i) := fun i =>
    Measurable.ite (measurable_fst (hmeas i)) (hG i) measurable_const
  have hfinv : ∀ i z x w, f i (setSeed z i x, w) = f i (z, w) := by
    intro i z x w
    by_cases h : next z = some i
    · have h' : next (setSeed z i x) = some i := hnext z i x h
      have e : G i (setSeed z i x, w) = G i (z, w) := hinv z i x w h
      simp [f, h, h', e]
    · have h' : next (setSeed z i x) ≠ some i := fun h' => by
        have h'' : next (setSeed (setSeed z i x) i (z.2 i.1 i.2)) = some i :=
          hnext _ i _ h'
        rw [setSeed_restore] at h''
        exact h h''
      simp [f, h, h']
  have hread : ∀ i : J × Fin (N+1), Measurable fun z : Seeds J Ω N => z.2 i.1 i.2 := fun i =>
    (measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp measurable_snd)
  have hleft : ∀ z : Seeds J Ω N, (match next z with
      | none => 0
      | some i => G i (z, z.2 i.1 i.2)) = ∑ i, f i (z, z.2 i.1 i.2) := by
    intro z
    cases h : next z with
    | none => simp [f, h]
    | some i => simp [f, h]
  have hright : ∀ z : Seeds J Ω N, (match next z with
      | none => 0
      | some i => ∫⁻ w, G i (z, w) ∂ν i.1) = ∑ i, ∫⁻ w, f i (z, w) ∂ν i.1 := by
    intro z
    have e : ∀ i : J × Fin (N+1), ∫⁻ w, f i (z, w) ∂ν i.1 =
        if next z = some i then ∫⁻ w, G i (z, w) ∂ν i.1 else 0 := by
      intro i
      by_cases h : next z = some i <;> simp [f, h]
    simp only [e]
    cases h : next z with
    | none => simp
    | some i => simp
  refine (lintegral_congr hleft).trans (Eq.trans ?_ (lintegral_congr hright).symm)
  rw [lintegral_finsetSum _ fun i _ => by
      exact (hf i).comp (measurable_id.prodMk (hread i)),
    lintegral_finsetSum _ fun i _ => by exact (hf i).lintegral_prod_right']
  exact Finset.sum_congr rfl fun i _ => lintegral_fresh ν i (hf i) (hfinv i)

end SigmaModel
