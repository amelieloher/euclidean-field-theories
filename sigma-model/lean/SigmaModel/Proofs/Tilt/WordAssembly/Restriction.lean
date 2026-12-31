module

public import SigmaModel.Proofs.Tilt.WordAssembly.Components

/-!
# `TiltWordCoupling` from the sampler of one attempt, the law of the shared run, its
restriction to a component, the comparison of two restricted runs and the probability of a
split.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Tilt SigmaModel.Hist
open scoped ENNReal

namespace SigmaModel.Tilt.WordAsm

noncomputable section

variable {g : Grid} {n : ℕ} [LinearOrder g.TestLabel]
  (d : StepData g.X g.Y g.Y g.TestLabel n)

abbrev Two (g : Grid) (n : ℕ) := State g.X g.Y n × State g.X g.Y n

theorem measurable_disc (A : Finset g.TestLabel) :
    Measurable fun p : Two g n => discrepancy d A p.1 p.2 := by
  unfold discrepancy
  refine Measurable.add (Finset.measurable_sum _ fun x _ => ?_)
    (Finset.measurable_sum _ fun y _ => ?_)
  · have h1 : Measurable fun p : Two g n => p.1.1 x :=
      (measurable_pi_apply x).comp (measurable_fst.comp measurable_fst)
    have h2 : Measurable fun p : Two g n => p.2.1 x :=
      (measurable_pi_apply x).comp (measurable_fst.comp measurable_snd)
    exact h1.edist h2
  · have h1 : Measurable fun p : Two g n => p.1.2 y :=
      (measurable_pi_apply y).comp (measurable_snd.comp measurable_fst)
    have h2 : Measurable fun p : Two g n => p.2.2 y :=
      (measurable_pi_apply y).comp (measurable_snd.comp measurable_snd)
    exact h1.edist h2

theorem disc_ne_top (A : Finset g.TestLabel) (r r' : State g.X g.Y n) :
    discrepancy d A r r' ≠ ∞ := by
  unfold discrepancy
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun _ _ => edist_ne_top _ _,
    ENNReal.sum_ne_top.mpr fun _ _ => edist_ne_top _ _⟩

/-- The factor of a component. -/
def factor (C B : ℝ) (A : Finset g.TestLabel) : ℝ≥0∞ := ENNReal.ofReal (C^A.card*B)

open Classical in
/-- The margins. -/
def margin {Ω : g.TestLabel → Type} (E : Finset g.TestLabel → Set (Two g n × Seeds g.TestLabel Ω d.budget))
    (C B : ℝ) (z : Two g n × Seeds g.TestLabel Ω d.budget) (A : Finset g.TestLabel) : ℝ≥0∞ :=
  if Hist.connected d.rules A ∧ z ∈ E A then
    max 1 (2/(factor C B A * discrepancy d A z.1.1 z.1.2)) else 1

theorem sphere_edist_le_two (a b : Sph n) : edist a b ≤ 2 := by
  rw [edist_dist]
  refine (ENNReal.ofReal_le_ofReal (?_ : dist a b ≤ 2)).trans (by simp)
  change dist (a : Amb n) (b : Amb n) ≤ 2
  refine (dist_le_norm_add_norm _ _).trans ?_
  simp [one_add_one_eq_two]

/-- One component: a split is paid by the margin, else the discrepancy is multiplied by the
constant. -/
theorem component_le {Ω : g.TestLabel → Type}
    (E : Finset g.TestLabel → Set (Two g n × Seeds g.TestLabel Ω d.budget)) {C C₁ B : ℝ}
    (hC₁ : C₁ ≤ C) (hC : 1 ≤ C) (hB : 1 ≤ B) (r r' : State g.X g.Y n)
    (ω : Seeds g.TestLabel Ω d.budget) (A : Finset g.TestLabel) (hA : Hist.connected d.rules A)
    (h0 : ((r,r'),ω) ∈ E A → discrepancy d A r r' ≠ 0) (o o' : Sph n)
    (h : ((r,r'),ω) ∈ E A ∨ edist o o' ≤ ENNReal.ofReal C₁ * discrepancy d A r r') :
    edist o o' ≤ factor C B A * margin d E C B ((r,r'),ω) A * discrepancy d A r r' := by
  have hcard : 1 ≤ A.card := Finset.card_pos.mpr hA.1
  have hf : ENNReal.ofReal C ≤ factor C B A := by
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : C^1 ≤ C^A.card := pow_le_pow_right₀ hC hcard
    nlinarith [pow_one C]
  by_cases hs : ((r,r'),ω) ∈ E A
  · have hm : margin d E C B ((r,r'),ω) A =
        max 1 (2/(factor C B A * discrepancy d A r r')) := by
      unfold margin; exact ite_eq_left ⟨hA, hs⟩
    rw [hm]
    have hx0 : factor C B A * discrepancy d A r r' ≠ 0 := by
      refine mul_ne_zero (ne_of_gt (lt_of_lt_of_le ?_ hf)) (h0 hs)
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hxt : factor C B A * discrepancy d A r r' ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (disc_ne_top d A r r')
    calc edist o o' ≤ 2 := sphere_edist_le_two o o'
      _ = 2/(factor C B A * discrepancy d A r r') * (factor C B A * discrepancy d A r r') :=
          (ENNReal.div_mul_cancel hx0 hxt).symm
      _ ≤ max 1 (2/(factor C B A * discrepancy d A r r')) *
          (factor C B A * discrepancy d A r r') := by gcongr; exact le_max_right _ _
      _ = _ := by ring
  · have hm : margin d E C B ((r,r'),ω) A = 1 := by
      unfold margin; exact ite_eq_right fun h => hs h.2
    rw [hm, mul_one]
    refine (h.resolve_left hs).trans ?_
    gcongr
    exact (ENNReal.ofReal_le_ofReal hC₁).trans hf

/-- The bound of an output on the runs. `hloc` collects the restriction to a component and the
comparison of the restricted runs. -/
theorem output_le {Ω : g.TestLabel → Type}
    (E : Finset g.TestLabel → Set (Two g n × Seeds g.TestLabel Ω d.budget)) {C C₁ B : ℝ}
    (hC₁ : C₁ ≤ C) (hC : 1 ≤ C) (hB : 1 ≤ B) (hl : ∀ j, (d.rules j).Local)
    (hobs : d.obsBlock = id) (r r' : State g.X g.Y n) (ω : Seeds g.TestLabel Ω d.budget)
    (l l' : List (Attempt d.rules))
    (h0 : ∀ A, Hist.connected d.rules A → ((r,r'),ω) ∈ E A → discrepancy d A r r' ≠ 0)
    (hloc : ∀ A, Hist.connected d.rules A →
      (∀ a ∈ failuresOf d l ∪ failuresOf d l', ∀ x ∈ Hist.neighbours d.rules a,
        x ∈ Hist.neighbourhood d.rules A → a ∈ A) →
      ∀ y ∈ componentPatch d A, ((r,r'),ω) ∈ E A ∨
        edist ((runState r l).2 y) ((runState r' l').2 y) ≤
          ENNReal.ofReal C₁ * discrepancy d A r r')
    (y : g.Y) :
    edist ((runState r l).2 y) ((runState r' l').2 y) ≤ edist (r.2 y) (r'.2 y) +
      ∑ A ∈ connectedTouching d y, if A ⊆ failuresOf d l ∪ failuresOf d l' then
        factor C B A * margin d E C B ((r,r'),ω) A * discrepancy d A r r' else 0 := by
  by_cases hy : ∃ j ∈ failuresOf d l ∪ failuresOf d l', y ∈ (d.rules j).patch
  · obtain ⟨j, hj, hyj⟩ := hy
    obtain ⟨A, hAF, hjA, hA, hsep⟩ := exists_component d.rules _ hj
    have hyA : y ∈ componentPatch d A := by
      simp only [componentPatch, Hist.neighbourhood, Finset.mem_biUnion]
      exact ⟨j, ⟨j, hjA, HistoryRunLaw.self_mem_neighbours j⟩, hyj⟩
    have h1 := component_le d E hC₁ hC hB r r' ω A hA (h0 A hA) _ _ (hloc A hA hsep y hyA)
    have hAt : A ∈ connectedTouching d y := by
      simp only [connectedTouching, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hA, j, hjA, hyj⟩
    refine h1.trans (le_trans ?_ le_add_self)
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun A =>
      if A ⊆ failuresOf d l ∪ failuresOf d l' then
        factor C B A * margin d E C B ((r,r'),ω) A * discrepancy d A r r' else 0)
      (fun _ _ => zero_le) hAt)
    exact (ite_eq_left hAF).symm
  · have hy' : ∀ j ∈ failuresOf d l ∪ failuresOf d l', y ∉ (d.rules j).patch :=
      fun j hj hjy => hy ⟨j, hj, hjy⟩
    have e : d.obsBlock y = y := congrFun hobs y
    have h1 := run_untouched d hl l y (fun a ha h => by
      rw [e] at h; exact hy' a (Finset.mem_union_left _ ha) h) r
    have h2 := run_untouched d hl l' y (fun a ha h => by
      rw [e] at h; exact hy' a (Finset.mem_union_right _ ha) h) r'
    rw [h1, h2]
    exact le_self_add

end
end SigmaModel.Tilt.WordAsm
