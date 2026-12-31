module

public import SigmaModel.Defs.Moves.Increment
public import SigmaModel.Proofs.Moves.ObservationSelectors.LocalFlowTests
public import SigmaModel.Proofs.Moves.ObservationSelectors.BondMatch

/-!
# Local computed energy increments for CompactObservationSelectors
P2:L1726–1734, L1769.

The computed increment uses its zero extension off the local chart.
The penalty on the affected bonds is transported exactly by a patch match.
-/

public section

open MeasureTheory Set SigmaModel.Compact

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {R n : ℕ} [NeZero R]

/-- Zero extension of the computed increment from pairs in the local chart. -/
@[expose] def guardedIncrement (τ : ℝ) (A : Finset (Site R R)) (r : ℕ)
    (Δ : Config (Site R R) n → Config (Site R R) n → ℝ)
    (w : Config (Site R R) n × Config (Site R R) n) : ℝ := by
  classical
  exact if w ∈ IncrementPairs τ A r then Δ w.1 w.2 else 0

/-- Local increments are continuous on their legal pairs, because the second input is read
only at sites in the changed set. -/
theorem localIncrement_continuousOn {τ C agr : ℝ} {s l r : ℕ}
    {U : Config (Site R R) n → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
    (hΔ : LocalIncrement τ C agr s l r U Δ) {A : Finset (Site R R)} {y : Site R R}
    (hA : A ⊆ ball y l) :
    ContinuousOn (fun w : Config (Site R R) n × Config (Site R R) n => Δ A w.1 w.2)
      (IncrementPairs τ A r) := by
  let F := fun w : Config (Site R R ⊕ Site R R) n => Δ A (replaceOn A w).1 (replaceOn A w).2
  let G := fun w : Config (Site R R) n × Config (Site R R) n =>
    Bg.ambientConfig (joinState w)
  have hG : Continuous G := by
    refine continuous_pi fun x => ?_
    rcases x with x | x
    · exact continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
    · exact continuous_subtype_val.comp ((continuous_apply x).comp continuous_snd)
  have hr (w : Config (Site R R) n × Config (Site R R) n) (hw : w ∈ IncrementPairs τ A r) :
      replaceOn A (joinState w) = w := by
    refine Prod.ext rfl (funext fun x => ?_)
    by_cases hx : x ∈ A
    · simp [replaceOn, hx, joinState]
    · simpa only [replaceOn, hx, ite_false, Function.comp_apply, joinState, Sum.elim_inl]
        using hw.1 x hx
  have hmem (w : Config (Site R R) n × Config (Site R R) n)
      (hw : w ∈ IncrementPairs τ A r) :
      G w ∈ ambientChart {q | replaceOn A q ∈ IncrementPairs τ A r} :=
    CompactLocalCentres.ambientChart_coe _ (joinState w)
      (by simpa only [Set.mem_ofPred_eq, hr w hw])
  refine ((hΔ A y hA).2.2.1.continuousOn.comp hG.continuousOn hmem).congr fun w hw => ?_
  symm
  change normalizedExtension F (G w) = _
  rw [show G w = (fun x => (joinState w x : Amb n)) from rfl,
    CompactLocalCentres.normalizedExtension_coe]
  simp only [F, hr w hw]

/-- Compute the penalty increment using only the bonds touching the fine support. -/
@[expose] def penaltyIncrement (d : Tests) (A : Finset (Site R R))
    (q q' : Config (Site R R) n) : ℝ :=
  d.ζ * ∑ e : Incident A, (d.B d.δ (chord q' e.val) - d.B d.δ (chord q e.val))

/-- The computed spin increment combines the retracted regular energy with the exact penalty. -/
@[expose] def computedSpinIncrement (d : Tests) (A : Finset (Site R R)) (r : ℕ)
    (Δ : Config (Site R R) n → Config (Site R R) n → ℝ)
    (q q' : Config (Site R R) n) : ℝ :=
  guardedIncrement d.τ A r Δ (q, q') + penaltyIncrement d A q q'

theorem penaltyIncrement_eq (d : Tests) (A : Finset (Site R R))
    {q q' : Config (Site R R) n} (h : ∀ x ∉ A, q x = q' x) :
    penaltyIncrement d A q q' = d.V q' - d.V q := by
  unfold penaltyIncrement Tests.V
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  let E : Finset (Bond R) := Finset.univ.filter fun e => e.1 ∈ A ∨ e.tip ∈ A
  let e : Incident A ≃ E := Equiv.subtypeEquivRight (fun x => by simp [E])
  let f (x : Bond R) := d.B d.δ (chord q' x) - d.B d.δ (chord q x)
  calc
    _ = ∑ x : E, f x.val := Fintype.sum_equiv e _ _ fun _ => rfl
    _ = ∑ x ∈ E, f x := Finset.sum_coe_sort E f
    _ = ∑ x : Bond R, f x := by
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have hnone : x.1 ∉ A ∧ x.tip ∉ A := by simpa [E] using hx
      simp only [f, chord, h _ hnone.1, h _ hnone.2, sub_self]

/-- The only approximation in the computed spin increment is that of the regular energy. -/
theorem computedSpinIncrement_error {d : Tests} {C agr : ℝ} {s l r : ℕ}
    {U : Config (Site R R) n → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
    (hΔ : LocalIncrement d.τ C agr s l r U Δ) {A : Finset (Site R R)} {y : Site R R}
    (hA : A ⊆ ball y l) {q q' : Config (Site R R) n} (hq : q ∈ chart d.τ)
    (hq' : q' ∈ chart d.τ) (hfix : ∀ x ∉ A, q x = q' x) :
    |computedSpinIncrement d A r (Δ A) q q' - (spinEnergy d U q' - spinEnergy d U q)| ≤
      C * A.card * Real.exp (-agr * s) := by
  have hpair : (q, q') ∈ IncrementPairs d.τ A r := ⟨hfix, fun e _ _ => ⟨hq e, hq' e⟩⟩
  have heq : computedSpinIncrement d A r (Δ A) q q' -
      (spinEnergy d U q' - spinEnergy d U q) = Δ A q q' - (U q' - U q) := by
    simp only [computedSpinIncrement, guardedIncrement, ite_eq_left hpair, spinEnergy,
      penaltyIncrement_eq d A hfix]
    ring
  rw [heq]
  exact (hΔ A y hA).2.2.2 q hq q' hq' hfix

theorem inchart_iff_of_read_agreement {τ : ℝ} {A : Finset (Site R R)} {r : ℕ}
    {q q' v v' : Config (Site R R) n}
    (h₁ : ∀ x ∉ A, q x = q' x) (h₂ : ∀ x ∉ A, v x = v' x)
    (h : ∀ x ∈ neighbourhood A r, q x = v x ∧ q' x = v' x) :
    (q, q') ∈ IncrementPairs τ A r ↔ (v, v') ∈ IncrementPairs τ A r := by
  have hch (e : Bond R) (hs : e.1 ∈ neighbourhood A r) (ht : e.tip ∈ neighbourhood A r) :
      chord q e = chord v e ∧ chord q' e = chord v' e := by
    simp only [chord, (h e.1 hs).1, (h e.tip ht).1, (h e.1 hs).2, (h e.tip ht).2, and_self]
  constructor
  · intro hv
    refine ⟨h₂, fun e hs ht => ?_⟩
    rw [← (hch e hs ht).1, ← (hch e hs ht).2]
    exact hv.2 e hs ht
  · intro hv
    refine ⟨h₁, fun e hs ht => ?_⟩
    rw [(hch e hs ht).1, (hch e hs ht).2]
    exact hv.2 e hs ht

/-- The increment tests read only the pair on the specified neighbourhood. -/
theorem guardedIncrement_congr {τ C agr : ℝ} {s l r : ℕ}
    {U : Config (Site R R) n → ℝ}
    {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
    (hΔ : LocalIncrement τ C agr s l r U Δ) {A : Finset (Site R R)} {y : Site R R}
    (hA : A ⊆ ball y l) {q q' v v' : Config (Site R R) n}
    (h₁ : ∀ x ∉ A, q x = q' x) (h₂ : ∀ x ∉ A, v x = v' x)
    (h : ∀ x ∈ neighbourhood A r, q x = v x ∧ q' x = v' x) :
    guardedIncrement τ A r (Δ A) (q, q') = guardedIncrement τ A r (Δ A) (v, v') := by
  classical
  have he := inchart_iff_of_read_agreement h₁ h₂ h (τ := τ)
  by_cases hq : (q, q') ∈ IncrementPairs τ A r
  · simp only [guardedIncrement, ite_eq_left hq, ite_eq_left (he.mp hq)]
    exact (hΔ A y hA).1 (q, q') hq (v, v') (he.mp hq) h
  · simp only [guardedIncrement, ite_eq_right hq, ite_eq_right (he.not.mp hq)]

/-- The penalty is exact on matched pairs, including when the periods differ. -/
theorem penaltyIncrement_on_match {R' : ℕ} [NeZero R'] (hR : 3 ≤ R) (hR' : 3 ≤ R')
    (d : Tests) {A : Finset (Site R R)} {A' : Finset (Site R' R')} {r : ℕ}
    (hr : 1 ≤ r) (m : Match A A' r)
    {q q' : Config (Site R R) n} {v v' : Config (Site R' R') n}
    (h₁ : ∀ x ∉ A, q x = q' x) (h₂ : ∀ x ∉ A', v x = v' x)
    (ha : m.agree q v) (ha' : m.agree q' v') :
    penaltyIncrement d A q q' = penaltyIncrement d A' v v' := by
  rw [penaltyIncrement_eq d A h₁, penaltyIncrement_eq d A' h₂]
  unfold Tests.V
  rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    matched_bond_increment m hR hR' hr (d.B d.δ) h₁ h₂ ha ha']

end
end SigmaModel.CompactObservationSelectors
