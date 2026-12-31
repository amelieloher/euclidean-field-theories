module

public import SigmaModel.Proofs.Hist.JetLocalisation.SplitIncrements
public import SigmaModel.Proofs.Hist.JetLocalisation.PolynomialSplit

/-! Mixed exponent groups decay, and unmixed groups can use their own side, P2:L2278–2280. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s : ℕ} {r : State X Y n}
  {E : Set d.Word} {I : Fin m → X ⊕ Y} {v : Fin m → Amb n}
  {γ : d.Collection} {A D T V : Finset (Fin m)}
  {P₁ : Finpartition T} {P₂ : Finpartition V} {g : P₁.parts → d.Word} {f : P₂.parts → d.Word}

structure ShortSeparation (d : StepData X Y (Site R R) J n)
    (C : ℝ) (P : ℕ) (c₀ cPath α : ℝ) (sStar : ℕ) (M M₀ β₀ : ℝ)
    (s : ℕ) (r : State X Y n) (I : Fin m → X ⊕ Y) (v : Fin m → Amb n)
    (A D : Finset (Fin m)) (γ : d.Collection) : Prop
    extends SplitDomain d C P c₀ cPath M s I A D γ where
  point : PointData d C P c₀ cPath α sStar M₀ β₀ r
  scalePos : 0 < M
  admissible : admissibleJet I
  direction : ∀ i, ‖v i‖ ≤ 1
  disjoint : Disjoint A D

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
private theorem neighbourhood_subset_of_labels {K U : Finset (Fin m)} (h : K ⊆ U)
    {s t : ℕ} (hst : s ≤ t) :
    Compact.neighbourhood (jetSites d I K) s ⊆ Compact.neighbourhood (jetSites d I U) t := by
  intro x hx
  obtain ⟨y, hy, hd⟩ := (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, Finset.image_subset_image h hy, hd.trans hst⟩

theorem ShortSeparation.jet_le
    (H : ShortSeparation d C P c₀ cPath α sStar M M₀ β₀ s r I v A D γ)
    {η : d.Collection} (hη : ShortInserted d r M s η) {K : Finset (Fin m)} (hK : K.Nonempty) :
    |subsetJet (fun q => d.exponent q η) r I v K| ≤ shortJetBound C d.b P M s := by
  refine (subset_exponent_jet_short_decay H.point H.scalePos
    H.admissible H.direction hη hK).trans ?_
  have hD := one_le_shortJetBound (d := d) (P := P) (s := s) H.rules.positive.1
    H.rules.positive.2.1 H.scalePos
  refine mul_le_of_le_one_right (zero_le_one.trans hD) (Real.exp_le_one_iff.mpr ?_)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr H.point.rate) (Nat.cast_nonneg _)

theorem ShortSeparation.split_jet_sub
    (H : ShortSeparation d C P c₀ cPath α sStar M M₀ β₀ s r I v A D γ)
    (B : SplitInsertions d E r M s I A D γ P₁ P₂ g f)
    {K : Finset (Fin m)} (hK : K.Nonempty) :
    let η := shortCollection d E r M s I γ
    let ζ := insertMany d f (insertMany d g η)
    let ξ₁ := insertMany d g (sideCollection d E r M s I A γ)
    let ξ₂ := insertMany d f (sideCollection d E r M s I D γ)
    |subsetJet (fun q => d.exponent q ζ) r I v K -
      splitFactor A D (subsetJet (fun q => d.exponent q ξ₁) r I v)
        (subsetJet (fun q => d.exponent q ξ₂) r I v) K| ≤
      shortJetBound C d.b P M s * Real.exp (-α * s) := by
  let η := shortCollection d E r M s I γ
  let ξ := insertMany d g η
  let ζ := insertMany d f ξ
  let ξ₁ := insertMany d g (sideCollection d E r M s I A γ)
  let ξ₂ := insertMany d f (sideCollection d E r M s I D γ)
  have hη : ShortInserted d r M s η := shortCollection_shortInserted H.point H.valid I
  have hζ : ShortInserted d r M s ζ :=
    (hη.insertMany H.point g B.first).insertMany H.point f B.second
  have hξ₁ : ShortInserted d r M s ξ₁ :=
    (shortCollection_shortInserted H.point H.valid (I ∘ A.orderEmbOfFin rfl)).insertMany
      H.point g B.left
  have hξ₂ : ShortInserted d r M s ξ₂ :=
    (shortCollection_shortInserted H.point H.valid (I ∘ D.orderEmbOfFin rfl)).insertMany
      H.point f B.right
  obtain ⟨h₁, h₂⟩ := B.slot_matches H.toSplitDomain H.point.base
  dsimp only
  by_cases hA : K ⊆ A
  · rw [splitFactor, ite_eq_left hA]
    exact subset_exponent_jet_short_agreement H.point H.scalePos H.admissible H.direction hζ
      hξ₁.toInserted hK (fun o ho j => (h₁ o
        (neighbourhood_subset_of_labels hA (by omega) ho) j).2.2)
  · by_cases hD : K ⊆ D
    · rw [splitFactor, ite_eq_right hA, ite_eq_left hD]
      exact subset_exponent_jet_short_agreement H.point H.scalePos H.admissible H.direction hζ
        hξ₂.toInserted hK (fun o ho j => (h₂ o
          (neighbourhood_subset_of_labels hD (by omega) ho) j).2)
    · rw [splitFactor, ite_eq_right hA, ite_eq_right hD, sub_zero]
      have hmeet {S T : Finset (Fin m)} (hc : S ∪ T = Finset.univ) (hn : ¬ K ⊆ T) :
          (K ∩ S).Nonempty := by
        obtain ⟨i, hi, hn'⟩ := Finset.not_subset.mp hn
        have hmem : i ∈ S ∪ T := hc ▸ Finset.mem_univ _
        exact ⟨i, Finset.mem_inter.mpr ⟨hi, (Finset.mem_union.mp hmem).resolve_right hn'⟩⟩
      have hd := separation_crossing_diameter H.separation (hmeet H.cover hD)
        (hmeet (Finset.union_comm A D ▸ H.cover) hA)
      have hle : (s : ℝ) ≤ diameter (d.blockOf ∘ I ∘ K.orderEmbOfFin rfl) := by
        exact_mod_cast (show s ≤ _ from (by omega : s ≤ 10 * s).trans hd)
      have hD₀ := one_le_shortJetBound (d := d) (P := P) (s := s) H.rules.positive.1
        H.rules.positive.2.1 H.scalePos
      exact (subset_exponent_jet_short_decay H.point H.scalePos H.admissible
        H.direction hζ hK).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr H.point.rate))) (zero_le_one.trans hD₀))

end SigmaModel.HistoryJetLocalisation
