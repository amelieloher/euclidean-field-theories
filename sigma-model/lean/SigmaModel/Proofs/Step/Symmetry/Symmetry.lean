module

public import SigmaModel.Proofs.Step.Symmetry.Square

/-!
# FormalSymmetry (L1093, L1924–L1934, L1972)
Translations are compatible with folding, and quarter turns and axis exchange generate the
square symmetries of the plane formal coefficients.
-/

public section

namespace SigmaModel

open StepSymmetry

private theorem moved_id {X X' : Type} (F : Gram X X') : Gram.IsMoved id F F := by
  have h : (Leg.mapOut (X := X) (id : X' → X')) = id := by
    funext a
    cases a <;> rfl
  intro m
  rw [h, Sym2.map_id, Finsupp.mapDomain_id]

private theorem moved_comp {X X' : Type} {F : Gram X X'} {f g : X' → X'}
    (hf : Gram.IsMoved f F F) (hg : Gram.IsMoved g F F) : Gram.IsMoved (g ∘ f) F F := by
  have he : (Sym2.map (Leg.mapOut (X := X) (g ∘ f))) =
      Sym2.map (Leg.mapOut g) ∘ Sym2.map (Leg.mapOut f) := by
    funext s
    rw [Function.comp_apply, Sym2.map_map]
    congr 1
    funext a
    cases a <;> rfl
  intro m
  rw [he, Finsupp.mapDomain_comp, hg, hf]

private theorem square_all {F : Gram Lattice Lattice} {sym : Finset (Bool × Bool × Bool)}
    (hs : sym = turnCodes ∨ sym = Finset.univ)
    (hq : Gram.IsMoved quarterTurn F F) (hw : sym = Finset.univ → Gram.IsMoved swapAxes F F)
    (γ : Bool × Bool × Bool) (hγ : γ ∈ sym) :
    Gram.IsMoved (symMap γ) F F := by
  have hs' (γ : Bool × Bool × Bool) (hn : γ ∉ turnCodes) (hm : γ ∈ sym) :
      Gram.IsMoved swapAxes F F := hw (hs.resolve_left fun he => hn (he ▸ hm))
  have hq2 := moved_comp hq hq
  have hq3 := moved_comp hq hq2
  rcases γ with ⟨b,c,d⟩
  cases b <;> cases c <;> cases d
  · have he : symMap (false, false, false) = id := by
      funext x i
      fin_cases i <;> rfl
    rw [he]
    exact moved_id F
  · have he : symMap (false, false, true) = swapAxes ∘ quarterTurn := by
      funext x i
      fin_cases i <;> rfl
    rw [he]
    exact moved_comp hq (hs' _ (by decide) hγ)
  · have he : symMap (false, true, false) = quarterTurn ∘ swapAxes := by
      funext x i
      fin_cases i <;> rfl
    rw [he]
    exact moved_comp (hs' _ (by decide) hγ) hq
  · have he : symMap (false, true, true) = quarterTurn ∘ quarterTurn := by
      funext x i
      fin_cases i <;> simp [symMap, toLattice, toPlane, sqMap, quarterTurn, coordInt] <;> rfl
    rw [he]
    exact hq2
  · have he : symMap (true, false, false) = swapAxes := by
      funext x i
      fin_cases i <;> rfl
    rw [he]
    exact hs' _ (by decide) hγ
  · have he : symMap (true, false, true) = (quarterTurn ∘ quarterTurn) ∘ quarterTurn := by
      funext x i
      fin_cases i <;> simp [symMap, toLattice, toPlane, sqMap, quarterTurn, coordInt] <;> rfl
    rw [he]
    exact hq3
  · have he : symMap (true, true, false) = quarterTurn := by
      funext x i
      fin_cases i <;> rfl
    rw [he]
    exact hq
  · have he : symMap (true, true, true) = (quarterTurn ∘ quarterTurn) ∘ swapAxes := by
      funext x i
      fin_cases i <;>
        simp [symMap, toLattice, toPlane, sqMap, quarterTurn, swapAxes, coordInt] <;> rfl
    rw [he]
    exact moved_comp (hs' _ (by decide) hγ) hq2

private theorem translated {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted 𝒞 g sym κ C ε ε') (n : ℕ) (a : PolyCoef)
    {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (T : Periods G) (T' : Periods G')
    (hc : Periods.IsCoarse g T T') (Y Z : G') :
    let I := formalInput n 𝒞.c₀ sym g O a T T'
    Gram.IsMoved (· + Z) (I.second Y) (I.second (Y + Z)) ∧
      Gram.IsMoved (· + Z) (I.fourth Y) (I.fourth (Y + Z)) ∧
      ∀ j, Gram.IsMoved (· + Z) (PowerSeries.coeff j (I.energyAt Y))
        (PowerSeries.coeff j (I.energyAt (Y + Z))) := by
  let A := translationAction h n a T T' hc (T'.lift Z)
  have he : (A.coarse : G' → G') = (· + Z) := by
    funext x
    change x + T'.proj (T'.lift Z) = x + Z
    rw [T'.proj_lift]
  exact ⟨by simpa only [he] using A.second_isMoved Y,
    by simpa only [he] using A.fourth_isMoved Y,
    fun j => by simpa only [he] using A.energy_isMoved Y j⟩

private theorem turned {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {sym : Finset (Bool × Bool × Bool)} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    {ε ε' : EdgeCoef} (h : O.IsAdapted 𝒞 g sym κ C ε ε') (n : ℕ) (a : PolyCoef) :
    let I := planeInput n 𝒞.c₀ sym g O a
    Gram.IsMoved quarterTurn (I.second 0) (I.second 0) ∧
      Gram.IsMoved quarterTurn (I.fourth 0) (I.fourth 0) ∧
      ∀ j, Gram.IsMoved quarterTurn (I.energyCoef j) (I.energyCoef j) := by
  let A := turnAction h n a
  have he : (A.coarse : Lattice → Lattice) = quarterTurn := by
    funext x
    change quarterTurn x + 0 = quarterTurn x
    exact add_zero _
  have hz : quarterTurn 0 = 0 := by funext i; fin_cases i <;> simp [quarterTurn]
  exact ⟨by simpa only [he, hz] using A.second_isMoved 0,
    by simpa only [he, hz] using A.fourth_isMoved 0,
    fun j => by simpa only [he, hz, FormalInput.energyCoef] using A.energy_isMoved 0 j⟩

private theorem swapped {𝒞 : StepClass} {g : StepGrid} {O : StepOps Lattice Lattice}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ} {ε ε' : EdgeCoef}
    (h : O.IsAdapted 𝒞 g Finset.univ κ C ε ε') (n : ℕ) (a : PolyCoef) :
    let I := planeInput n 𝒞.c₀ Finset.univ g O a
    Gram.IsMoved swapAxes (I.second 0) (I.second 0) ∧
      Gram.IsMoved swapAxes (I.fourth 0) (I.fourth 0) ∧
      ∀ j, Gram.IsMoved swapAxes (I.energyCoef j) (I.energyCoef j) := by
  let A := swapAction h n a
  have he : (A.coarse : Lattice → Lattice) = swapAxes := rfl
  have hz : swapAxes 0 = 0 := by funext i; fin_cases i <;> rfl
  exact ⟨by simpa only [he, hz] using A.second_isMoved 0,
    by simpa only [he, hz] using A.fourth_isMoved 0,
    fun j => by simpa only [he, hz, FormalInput.energyCoef] using A.energy_isMoved 0 j⟩

theorem FormalSymmetry.proof : FormalSymmetry.Stmt := by
  intro 𝒞 g O sym κ C ε ε' h n a σ N hσ ha
  constructor
  · intro G G' _ _ T T' hc Y Z
    exact translated h n a T T' hc Y Z
  · dsimp only
    rw [formalInput_plane]
    intro γ hγ
    have hs : sym = turnCodes ∨ sym = Finset.univ :=
      h.symm.elim Or.inl (fun hh => Or.inr hh.1)
    obtain ⟨hq2, hq4, hqE⟩ := turned h n a
    have hw : sym = Finset.univ →
        let I := planeInput n 𝒞.c₀ sym g O a
        Gram.IsMoved swapAxes (I.second 0) (I.second 0) ∧
          Gram.IsMoved swapAxes (I.fourth 0) (I.fourth 0) ∧
          ∀ j, Gram.IsMoved swapAxes (I.energyCoef j) (I.energyCoef j) := by
      intro he
      subst sym
      exact swapped h n a
    exact ⟨square_all hs hq2 (fun he => (hw he).1) γ hγ,
      square_all hs hq4 (fun he => (hw he).2.1) γ hγ,
      fun j => square_all hs (hqE j) (fun he => (hw he).2.2 j) γ hγ⟩

end SigmaModel


