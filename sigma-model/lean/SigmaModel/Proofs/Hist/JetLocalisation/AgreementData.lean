module

public import SigmaModel.Proofs.Hist.JetLocalisation.ShortGeometry
public import SigmaModel.Proofs.Hist.JetLocalisation.InsertionSupport
public import SigmaModel.Proofs.Hist.JetLocalisation.ExponentJets
public import SigmaModel.Proofs.Hist.JetLocalisation.LocalJets

/-! Estimates on the common short insertion domain, P2:L2260–2275. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryInsertionSmallness

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s : ℕ}
  {r r' : State X Y n} {I : Fin m → X ⊕ Y} {v : Fin m → Amb n}
  {E : Set d.Word} {γ : d.Collection}

structure ShortAgreement (d : StepData X Y (Site R R) J n)
    (C : ℝ) (P : ℕ) (c₀ cPath α : ℝ) (sStar : ℕ) (M M₀ β₀ : ℝ) (s : ℕ)
    (r r' : State X Y n) (I : Fin m → X ⊕ Y) (v : Fin m → Amb n)
    (γ : d.Collection) : Prop where
  point : PointData d C P c₀ cPath α sStar M₀ β₀ r
  hr' : r' ∈ d.chart
  drop' : Drop d c₀ r'
  hM : 0 < M
  size : SizeBound d M
  smooth : ∀ g : d.Word, g.IsHistory d.cap → SmoothOn (d.localWeight g) Set.univ
  spatial : d.Agree (Compact.neighbourhood (jetSites d I Finset.univ) (4 * s)) r r'
  admissible : admissibleJet I
  norm : ∀ i, ‖v i‖ ≤ 1
  valid : Collection.Valid d.cap γ

omit [DecidableEq X] [DecidableEq Y] in
theorem neighbourhood_mono_radius {A : Finset (Site R R)} {a b : ℕ} (h : a ≤ b) :
    Compact.neighbourhood A a ⊆ Compact.neighbourhood A b := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, hx.trans h⟩

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
theorem label_neighbourhood (I : Fin m → X ⊕ Y) (K : Finset (Fin m)) (s : ℕ) :
    Compact.neighbourhood (jetSites d (I ∘ K.orderEmbOfFin rfl) Finset.univ) s ⊆
      Compact.neighbourhood (jetSites d I Finset.univ) s := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, _,
    Finset.mem_image_of_mem _ (Finset.mem_univ (K.orderEmbOfFin rfl i)), hx⟩

/-- Bounds on individual energy jet factors and their difference at the two chart states. -/
theorem ShortAgreement.jet_estimates
    (H : ShortAgreement d C P c₀ cPath α sStar M M₀ β₀ s r r' I v γ)
    (ξ : d.Collection) (hu : Inserted d r ξ) (hu' : Inserted d r' ξ)
    {K : Finset (Fin m)} (hK : K.Nonempty) :
    let D := (2 * chainConst C + C + 1) * d.b ^ (P + 1) *
      HistoryInsertionSmallness.growth C ^ (9 * jetLoad I ξ)
    |subsetJet (fun q => d.exponent q ξ) r I v K| ≤ D ∧
    |subsetJet (fun q => d.exponent q ξ) r' I v K| ≤ D ∧
    |subsetJet (fun q => d.exponent q ξ) r I v K -
      subsetJet (fun q => d.exponent q ξ) r' I v K| ≤ D * Real.exp (-α * s) := by
  let hp := H.point
  let J := I ∘ K.orderEmbOfFin rfl
  have hba := hp.rules.positive.2.1
  have hC := hp.rules.positive.1
  have hCc := chainConst_nonneg (zero_le_one.trans hC)
  have hg := zero_le_one.trans (one_le_growth hC)
  have hL : (chainConst C + C + 1) * d.b ^ (P + 1) *
      HistoryInsertionSmallness.growth C ^ (9 * jetLoad I ξ) ≤
        (2 * chainConst C + C + 1) * d.b ^ (P + 1) *
          HistoryInsertionSmallness.growth C ^ (9 * jetLoad I ξ) := by
    gcongr
    linarith
  have hN (i : Fin K.card) : ((moves d ξ).filter (keep d (d.blockOf (J i)))).length ≤
      jetLoad I ξ := by
    have hvalid : ∀ g ∈ memberList ξ, g.Valid := by
      intro g hg
      obtain ⟨j, hj⟩ := HistoryInsertionSmallness.mem_memberList.mp hg
      exact (hu.valid.1 j g hj).1.1
    refine (filter_length_le hvalid _).trans (Finset.single_le_sum
      (f := fun o => HistoryInsertionSmallness.load ξ o) (fun _ _ => Nat.zero_le _) ?_)
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (K.orderEmbOfFin rfl i))
  have hsub := HistLog.admissible_sub H.admissible hK
  have hnv : ∀ i, ‖(v ∘ K.orderEmbOfFin rfl) i‖ ≤ 1 := fun _ => H.norm _
  have hbase : d.Agree (Compact.neighbourhood (jetSites d J Finset.univ) (2 * s)) r r' :=
    fun z hz => H.spatial z (neighbourhood_mono_radius (by omega)
      (label_neighbourhood I K (2 * s) hz))
  have ha := HistoryLocalAgreement.undo_agree hp.rules ξ hbase
  refine ⟨(phi_le hp.rules hp.smooth hp.incoming hp.rate hp.base ξ hu.valid hu.chart
    H.admissible H.norm hK).trans hL,
    (phi_le hp.rules hp.smooth hp.incoming hp.rate H.hr' ξ hu'.valid hu'.chart
      H.admissible H.norm hK).trans hL, ?_⟩
  unfold subsetJet
  refine (exponent_jet_agreement hp.rules hp.smooth hp.incoming ξ ξ hp.base H.hr'
    hu.chart hu'.chart J _ hsub hnv hN (fun _ => rfl) hbase ha).trans ?_
  gcongr
  linarith

/-- A common short insertion changes only the inner neighbourhood. Its mixed exponent
increment therefore sees the same exterior spins out to a further distance `s`. -/
theorem ShortAgreement.increment_estimate
    (H : ShortAgreement d C P c₀ cPath α sStar M M₀ β₀ s r r' I v γ)
    (hs : sStar ≤ s) {S : Finset (Finset (Fin m))} (hS : ∀ K ∈ S, K.Nonempty)
    (g : S → d.Word) (η : d.Collection) (hη : Inserted d r η) (hη' : Inserted d r' η)
    (hg : insertionAllowed d g E (shortHistory d M s) r I η) :
    let ξ := insertMany d g η
    |(d.exponent r ξ - d.exponent r η) - (d.exponent r' ξ - d.exponent r' η)| ≤
      C * d.b ^ (P + 1) * (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card *
        Real.exp (-α * s) := by
  let hp := H.point
  let A := Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)
  have hg' := insertionAllowed_congr hp.rules E H.size I H.spatial η hS g hg
  have hm := insertedMoving hp.rules H.size hS g hg
  have hf := (insertMany_fixed hp.rules g η hη.valid hg A hm).2.2
  have hf' := (insertMany_fixed hp.rules g η hη'.valid hg' A hm).2.2
  have hξ := (insertMany_support hp.drop g hη hg).1
  have hξ' := (insertMany_support H.drop' g hη' hg').1
  have ha : d.Agree (Compact.neighbourhood A s) r r' := by
    intro z hz
    exact H.spatial z (neighbourhood_mono_radius (by omega)
      (HistLog.neighbourhood_neighbourhood _ (s / 8) s hz))
  exact exponent_increment_sub_le (zero_le_one.trans hp.rules.positive.2.1) hp.incoming A s hs
    η _ η _ hη.chart hξ.chart hη'.chart hξ'.chart hf hf'
    (HistoryLocalAgreement.undo_agree hp.rules η ha)
    (HistoryLocalAgreement.undo_agree hp.rules _ ha)

end SigmaModel.HistoryJetLocalisation
