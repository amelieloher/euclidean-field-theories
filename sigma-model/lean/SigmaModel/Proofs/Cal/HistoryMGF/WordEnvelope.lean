module

public import SigmaModel.Proofs.Cal.HistoryMGF.Windows
public import SigmaModel.Proofs.Hist.InverseEnergy.Palm
public import SigmaModel.Proofs.Hist.Log.Tools
public import SigmaModel.Proofs.Hist.RateRows.Geometry

/-! # Summing the insertion envelope over windows (CalHistoryMGF, P2:L4762–4766) -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.CalHistoryMGF

open Hist Compact HistoryInverseEnergy

noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n}

private def wordDecay (d : StepData X Y (Site R R) J n) (c : ℝ) (g : d.Word) : ℝ :=
  Real.exp (-c * d.b * g.1.count)

private def siteProfile (d : StepData X Y (Site R R) J n) (c : ℝ) (x : Site R R) :
    d.Word → ℝ :=
  {g : d.Word | x ∈ g.sites}.indicator (wordDecay d c)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
private theorem measurable_sites (x : Site R R) :
    MeasurableSet {g : d.Word | x ∈ g.sites} := by
  apply Measurable.setOf
  exact measurable_shape_fun (d := d) (fun s => x ∈ s.1.biUnion (fun j => (d.rules j).patch))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
private theorem profile_bounded (c : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ d.b) (x : Site R R) :
    BoundedMeasurable (siteProfile d c x) := by
  classical
  refine ⟨(measurable_shape_fun (d := d) (fun s => Real.exp (-c * d.b * s.count))).indicator
    (measurable_sites x), 1, fun g => ?_⟩
  simp only [siteProfile, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs
  · rw [wordDecay, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (by
      simpa [neg_mul] using neg_nonpos.mpr
        (mul_nonneg (mul_nonneg hc hb) (Nat.cast_nonneg g.1.count)))
  · simp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem profile_integral_le [IsFiniteMeasure (wordMeasure d)] {c D : ℝ}
    (hc : 0 ≤ c) (hb : 0 ≤ d.b) (hD : 0 ≤ D) (x : Site R R)
    (hx : ∫⁻ g in {g : d.Word | x ∈ g.sites}, ENNReal.ofReal (wordDecay d c g)
      ∂wordMeasure d ≤ ENNReal.ofReal D) :
    (∫ g, siteProfile d c x g ∂wordMeasure d) ≤ D := by
  have hn (g : d.Word) : 0 ≤ siteProfile d c x g :=
    Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _
  apply (ENNReal.ofReal_le_ofReal_iff hD).mp
  rw [ofReal_integral_eq_lintegral_ofReal ((profile_bounded c hc hb x).integrable _)
    (ae_of_all _ hn)]
  refine (lintegral_congr (g := {g : d.Word | x ∈ g.sites}.indicator
      (fun g => ENNReal.ofReal (wordDecay d c g))) fun g => ?_).le.trans ?_
  · simp only [siteProfile, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs <;> simp
  · rwa [lintegral_indicator (measurable_sites x)]

/-- The profile summed over all sites of all the windows. -/
def windowEnvelope (d : StepData X Y (Site R R) J n) (c : ℝ)
    (A : Fin m → Finset (Site R R)) (g : d.Word) : ℝ :=
  ∑ a, ∑ x ∈ A a, siteProfile d c x g

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem windowEnvelope_integrable [IsFiniteMeasure (wordMeasure d)] {c : ℝ}
    (hc : 0 ≤ c) (hb : 0 ≤ d.b) (A : Fin m → Finset (Site R R)) :
    Integrable (windowEnvelope d c A) (wordMeasure d) :=
  integrable_finsetSum _ fun _ _ =>
    integrable_finsetSum _ fun x _ => (profile_bounded c hc hb x).integrable _

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
theorem windowCount_mul_decay_le (c : ℝ) (A : Fin m → Finset (Site R R)) (g : d.Word) :
    (windowCount A g.sites : ℝ) * Real.exp (-c * d.b * g.1.count) ≤ windowEnvelope d c A g := by
  calc
    _ ≤ (∑ a, ∑ x ∈ A a, if x ∈ g.sites then (1 : ℝ) else 0) * wordDecay d c g :=
      mul_le_mul_of_nonneg_right (windowCount_le_sum A g.sites) (Real.exp_nonneg _)
    _ = _ := by
      simp only [windowEnvelope, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      simp only [siteProfile, Set.indicator_apply, Set.mem_ofPred_eq]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem windowEnvelope_integral_le [IsFiniteMeasure (wordMeasure d)] {c D : ℝ}
    (hc : 0 ≤ c) (hb : 0 ≤ d.b) (hD : 0 ≤ D) {A : Fin m → Finset (Site R R)} {diam : ℕ}
    (hA : ∀ a, (A a).Nonempty ∧ setDiameter (A a) ≤ diam)
    (hx : ∀ x : Site R R, ∫⁻ g in {g : d.Word | x ∈ g.sites},
        ENNReal.ofReal (Real.exp (-c * d.b * g.1.count)) ∂wordMeasure d ≤ ENNReal.ofReal D) :
    (∫ g, windowEnvelope d c A g ∂wordMeasure d) ≤ D * ((2 * diam + 1 : ℕ) ^ 2 : ℕ) * m := by
  unfold windowEnvelope
  rw [integral_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun x _ => (profile_bounded c hc hb x).integrable _]
  calc
    _ ≤ ∑ a : Fin m, D * ((2 * diam + 1 : ℕ) ^ 2 : ℕ) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [integral_finsetSum _ fun x _ => (profile_bounded c hc hb x).integrable _]
      calc
        _ ≤ ∑ _x ∈ A a, D := Finset.sum_le_sum fun x _ => profile_integral_le hc hb hD x (hx x)
        _ = D * (A a).card := by simp [mul_comm]
        _ ≤ _ := by
          obtain ⟨x, hx'⟩ := (hA a).1
          have hsub : A a ⊆ ball x diam := fun y hy =>
            CompactLocalCentres.mem_ball_of_dist_le x y diam
              ((HistoryRateRows.siteDist_le_setDiameter hx' hy).trans (hA a).2)
          have hcard := (Finset.card_le_card hsub).trans (HistLog.card_ball_le x diam)
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hD
    _ = _ := by simp [mul_comm]

end
end SigmaModel.CalHistoryMGF

