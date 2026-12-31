module

public import SigmaModel.Proofs.Tools.Place.Stencil
public import SigmaModel.Proofs.Exp.WeightSplit.Factors
public import SigmaModel.Proofs.Obs.Loads.Walk
public import SigmaModel.Proofs.Loc.SiteSums.Geometry

/-! Finite supports and valid labels for the comparison retained at L7073–L7092. -/

public section

namespace SigmaModel.CountRawKept

open Finset

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private def graphBox (T : Periods G) (o : G) (r : ℕ) :
    Fin (2 * r + 1) × Fin (2 * r + 1) → G := fun p =>
  o + T.proj ![(p.1.val : ℤ) - r, (p.2.val : ℤ) - r]

private theorem graphBall_subset_range (T : Periods G) (o : G) (r : ℕ) :
    {x | T.graphDist o x ≤ r} ⊆ Set.range (graphBox T o r) := by
  classical
  intro y hy
  obtain ⟨z, hz, hdz⟩ := LocSiteSums.graphDist_witness T o y
  have hd : stepNorm z ≤ r := hdz.trans_le hy
  have hcoord (k : Fin 2) : ∃ j : Fin (2 * r + 1), (j.val : ℤ) - r = z k := by
    have h₀ : (z 0).natAbs + (z 1).natAbs ≤ r := hd
    have hkr : (z k).natAbs ≤ r := by
      fin_cases k
      · change (z 0).natAbs ≤ r; omega
      · change (z 1).natAbs ≤ r; omega
    have hnonneg : 0 ≤ z k + (r : ℤ) := by omega
    have hcast := Int.toNat_of_nonneg hnonneg
    exact ⟨⟨(z k + (r : ℤ)).toNat, by omega⟩, by dsimp; omega⟩
  obtain ⟨i, hi⟩ := hcoord 0
  obtain ⟨j, hj⟩ := hcoord 1
  refine ⟨(i, j), ?_⟩
  have hvec : ![(i.val : ℤ) - r, (j.val : ℤ) - r] = z := by
    funext k
    fin_cases k <;> assumption
  simp [graphBox, hvec, hz]

/-- A graph ball in any lattice quotient is contained in a finite coordinate box. -/
theorem finite_graphBall (T : Periods G) (o : G) (r : ℕ) :
    {x | T.graphDist o x ≤ r}.Finite :=
  (Set.finite_range (graphBox T o r)).subset (graphBall_subset_range T o r)

/-- Uniform cardinal bound for graph balls, including on the plane. -/
theorem finite_graphBall_card (T : Periods G) (o : G) (r : ℕ) :
    (finite_graphBall T o r).toFinset.card ≤ (2 * r + 1) ^ 2 := by
  classical
  have hsub : (finite_graphBall T o r).toFinset ⊆ univ.image (graphBox T o r) := by
    intro y hy
    obtain ⟨x, rfl⟩ := graphBall_subset_range T o r ((finite_graphBall T o r).mem_toFinset.mp hy)
    exact mem_image_of_mem _ (mem_univ _)
  exact (card_le_card hsub).trans (card_image_le.trans (by simp [Fintype.card_prod, pow_two]))

/-- Only finitely many labels with legitimate old bond assignments fit in a finite output set. -/
theorem finite_valid_labels {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
    (X : StepOn 𝕜 n G G') (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (B : Finset G') :
    {l : StepLabel G G' | X.supp l ⊆ B ∧
      (∀ P J, l = .old P J → X.T.sites J ⊆ P)}.Finite := by
  classical
  let I := sitesOf X.g X.T X.T' B
  let E := I ×ˢ (univ : Finset (Fin 2))
  let E' := B ×ˢ (univ : Finset (Fin 2))
  let labels : Finset (StepLabel G G') :=
    ((E ×ˢ (univ : Finset Bool)).image (fun p => .fineMark p.1 p.2)) ∪
    (B.image StepLabel.blockMark) ∪ (E'.image StepLabel.outMark) ∪
    ((I.powerset ×ˢ E.powerset).image (fun p => .old p.1 p.2)) ∪
    (E.image (fun e => .prof (.inl e))) ∪ (B.image (fun y => .prof (.inr y))) ∪
    (B.image StepLabel.chart) ∪
    ((((univ : Finset TermKind) ×ˢ B) ×ˢ (B.powerset ×ˢ
      (univ : Finset (Fin 3)))).image (fun p => .term p.1.1 p.1.2 p.2.1 p.2.2))
  refine labels.finite_toSet.subset ?_
  intro l hl
  have hp := (ExpWeightSplit.place_subset_support X hg hc l).trans hl.1
  have hsite (x : G) (hx : X.T.blockOf X.g X.T' x ∈ B) : x ∈ I :=
    (Tools.mem_sites_iff hg hc B x).2 hx
  have he (e : EdgeOf G) (hx : X.T.blockOf X.g X.T' e.1 ∈ B) : e ∈ E := by
    simp [E, hsite _ hx]
  cases l with
  | fineMark e b =>
    have hx : X.T.blockOf X.g X.T' e.1 ∈ B :=
      hp (by simp [StepOn.place])
    change StepLabel.fineMark e b ∈ labels
    simp only [labels, mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
      (mem_image.mpr ⟨(e, b), mem_product.mpr ⟨he e hx, mem_univ _⟩, rfl⟩)))))))
  | blockMark Y =>
    have hx : Y ∈ B := hp (by simp [StepOn.place])
    simp [labels, hx]
  | outMark f =>
    have hx : f.1 ∈ B := hp (by simp [StepOn.place])
    have hx' : f ∈ E' := by simp [E', hx]
    simp [labels, hx']
  | old P J =>
    have hP : P ⊆ I := by
      intro x hx
      apply hsite
      apply hp
      have hn : P ≠ ∅ := nonempty_iff_ne_empty.mp ⟨x, hx⟩
      simp [StepOn.place, hn, blocksOf]
      exact ⟨x, hx, rfl⟩
    have hJ : J ⊆ E := by
      intro e he'
      have hx : e.1 ∈ P := hl.2 P J rfl (by
        simp only [Periods.sites, mem_union, mem_image]
        exact Or.inl ⟨e, he', rfl⟩)
      simp [E, hP hx]
    simpa [labels] using And.intro hP hJ
  | prof a =>
    cases a with
    | inl e =>
      have hx : X.T.blockOf X.g X.T' e.1 ∈ B := hp (by simp [StepOn.place])
      simp [labels, he e hx]
    | inr Y =>
      have hx : Y ∈ B := hp (by simp [StepOn.place])
      simp [labels, hx]
  | chart o =>
    have hx : o ∈ B := hp (by simp [StepOn.place])
    simp [labels, hx]
  | term κ o P r =>
    have ho : o ∈ B := hp (by simp [StepOn.place])
    have hP : P ⊆ B := fun x hx => hp (by simp [StepOn.place, hx])
    simpa [labels, ho] using hP

/-- Uniform finiteness of bounded-length tuples over a finite set of entries. -/
theorem finite_tuples {Λ : Type} (s : Finset Λ) (A : ℕ) :
    {c : Bg.Polymer.Tuple Λ | c.1 + 1 ≤ A ∧ ∀ i, c.2 i ∈ s}.Finite := by
  classical
  let S := {c : Bg.Polymer.Tuple Λ | c.1 + 1 ≤ A ∧ ∀ i, c.2 i ∈ s}
  let f : S → Σ k : Fin A, Fin (k.val + 1) → ↥s :=
    fun c => ⟨⟨c.1.1, by have := c.2.1; omega⟩,
      fun i => ⟨c.1.2 i, c.2.2 i⟩⟩
  have hf : Function.Injective f := by
    intro c d h
    have h' := congrArg (fun z : (Σ k : Fin A, Fin (k.val + 1) → ↥s) =>
      (⟨z.1.val, fun i => (z.2 i).val⟩ : Bg.Polymer.Tuple Λ)) h
    exact Subtype.ext h'
  exact @Set.toFinite _ S (Finite.of_injective f hf)

/-- The number of bounded-length tuples is bounded using only the size of the entry list. -/
theorem finite_tuples_card {Λ : Type} (s : Finset Λ) (A : ℕ) :
    (finite_tuples s A).toFinset.card ≤ ∑ k : Fin A, s.card ^ (k.val + 1) := by
  classical
  let D := (finite_tuples s A).toFinset
  let f : ↥D → Σ k : Fin A, Fin (k.val + 1) → ↥s := fun c =>
    have hc := (finite_tuples s A).mem_toFinset.mp c.2
    ⟨⟨c.1.1, by have := hc.1; omega⟩, fun i => ⟨c.1.2 i, hc.2 i⟩⟩
  have hf : Function.Injective f := by
    intro c d h
    have h' := congrArg (fun z : (Σ k : Fin A, Fin (k.val + 1) → ↥s) =>
      (⟨z.1.val, fun i => (z.2 i).val⟩ : Bg.Polymer.Tuple Λ)) h
    exact Subtype.ext h'
  have hcard := Fintype.card_le_of_injective f hf
  simpa [D, Fintype.card_sigma, Fintype.card_fun] using hcard

/-- The label supports are fixed when the grid, periods and walk scale are fixed. -/
theorem support_geometry_eq {n : ℕ} {X Y : StepOn ℂ n G G'}
    (hg : X.g = Y.g) (hM : X.M = Y.M) (hT : X.T = Y.T) (hT' : X.T' = Y.T') :
    X.supp = Y.supp := by
  funext l
  simp only [StepOn.supp, hg, hM, hT']
  congr 1
  cases l <;> simp [StepOn.place, hg, hT, hT']

/-- All selection tests and anchors agree at common geometric data. -/
theorem selections_geometry_eq {n : ℕ} {X Y : StepOn ℂ n G G'}
    (hg : X.g = Y.g) (hM : X.M = Y.M) (hT : X.T = Y.T) (hT' : X.T' = Y.T') :
    Y.selections = {X.selections with weight := Y.selections.weight} := by
  obtain ⟨⟨g, O, S, i, sym, poly, b, M, M', p, u, u', W, Kc⟩, T, T', F, K⟩ := X
  obtain ⟨⟨g', O', S', i', sym', poly', b', m, m', p', v, v', W', Kc'⟩,
    U, U', F', K'⟩ := Y
  simp only at hg hM hT hT'
  subst g' m U U'
  simp only [StepOn.selections]
  congr 1
  funext C
  apply propext
  constructor <;> intro h <;> exact ⟨h.declared, h.old, h.disjoint, h.assigned, h.power⟩

end SigmaModel.CountRawKept
