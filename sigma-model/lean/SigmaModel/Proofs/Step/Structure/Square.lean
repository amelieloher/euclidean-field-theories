module

public import SigmaModel.Proofs.Step.Structure.Translation
public import SigmaModel.Proofs.Step.Structure.SquarePath
public import SigmaModel.Proofs.Exp.SquareSymmetry.Code
public import SigmaModel.Proofs.Obs.Classes.PolyTerms

/-! Square covariance of each restored counter term (L2097–L2127). -/

public section

namespace SigmaModel.StepRestoration

open Classical ExpTranslation ExpSquareSymmetry LocSiteSums RestoreBoundsAux

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

theorem sites_square (γ : Bool × Bool × Bool) (E : Finset (EdgeOf Lattice)) :
    Periods.plane.sites (E.image (symEdge γ)) =
      (Periods.plane.sites E).image (symMap γ) := by
  ext x
  simp only [Periods.sites, Finset.image_union, Finset.image_image, Finset.mem_union,
    Finset.mem_image, Function.comp_apply]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · rcases coarse_endpoints γ e with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact Or.inl ⟨e, he, ha.symm⟩
      · exact Or.inr ⟨e, he, ha.symm⟩
    · rcases coarse_endpoints γ e with ⟨_, hb⟩ | ⟨_, hb⟩
      · exact Or.inr ⟨e, he, hb.symm⟩
      · exact Or.inl ⟨e, he, hb.symm⟩
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    · rcases coarse_endpoints γ e with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact Or.inl ⟨e, he, ha⟩
      · exact Or.inr ⟨e, he, hb⟩
    · rcases coarse_endpoints γ e with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact Or.inr ⟨e, he, hb⟩
      · exact Or.inl ⟨e, he, ha⟩

theorem squareGraph_square_shift (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (γ : Bool × Bool × Bool) (hg : γ ∈ R.sym) (Y : Lattice) (f h : EdgeOf Lattice) :
    R.squareGraph (symMap γ Y) (edgeShift (symMap γ Y - Y) f)
      (edgeShift (symMap γ Y - Y) h) =
      (R.squareGraph Y f h).image (symEdge γ) := by
  let a := symMap γ Y - Y
  have ha : Y + a = symMap γ Y := by dsimp [a]; abel
  rw [← ha, show Y + a - Y = a by abel, squareGraph_translate]
  let d : Fin 2 → Site 0 0 × Site 0 0 :=
    ![(toPlane (f.1 - Y), toPlane (f.1 + unitStep f.2 - Y)),
      (toPlane (h.1 - Y), toPlane (h.1 + unitStep h.2 - Y))]
  change (R.graph Y d).image (edgeShift a) = (R.graph Y d).image (symEdge γ)
  rw [← graph_translate R a Y d, ha, graph_square R hs γ hg]

theorem turned_comp (γ δ : Bool × Bool × Bool) (Y : Lattice) (V : Config Lattice n) :
    Restoration.turned δ Y (Restoration.turned γ Y V) =
      Restoration.turned (StepSymmetry.composeCode γ δ) Y V := by
  funext x
  simp only [Restoration.turned, add_sub_cancel_left, symMap_comp]

theorem squareAvg_centered (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (γ : Bool × Bool × Bool) (hg : γ ∈ R.sym) (Y : Lattice)
    (e f h : EdgeOf Lattice) (V : Config Lattice n) :
    R.squareAvg Y e f h (Restoration.turned γ Y V) = R.squareAvg Y e f h V := by
  unfold Restoration.squareAvg
  congr 1
  simp only [turned_comp]
  let F (δ : Bool × Bool × Bool) := R.squarePart Y e f h (Restoration.turned δ Y V)
  change (∑ δ ∈ R.sym, F (StepSymmetry.composeCode γ δ)) = ∑ δ ∈ R.sym, F δ
  calc
    _ = ∑ δ ∈ R.sym.image (StepSymmetry.composeCode γ), F δ := by
      rw [Finset.sum_image (fun _ _ _ _ he => StepSymmetry.composeCode_injective γ he)]
    _ = _ := by rw [StepSymmetry.image_composeCode hs hg]

theorem centered_shift (γ : Bool × Bool × Bool) (Y : Lattice) (V : Config Lattice n) :
    Restoration.turned γ Y (fun x => V (x + (symMap γ Y - Y))) = fun x => V (symMap γ x) := by
  funext x
  simp only [Restoration.turned, sym_sub]
  congr 1
  abel

theorem energy_square (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (γ : Bool × Bool × Bool) (hg : γ ∈ R.sym) (Y : Lattice) (P : Finset Lattice)
    (E : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    R.energyRaw (symMap γ Y) (P.image (symMap γ)) (E.image (symEdge γ)) V =
      R.energyRaw Y P E (fun x => V (symMap γ x)) := by
  let a := symMap γ Y - Y
  have ha : Y + a = symMap γ Y := by dsimp [a]; abel
  have hi : Function.Injective (symMap γ) := (coarseSite γ).injective
  have hj : Function.Injective (symEdge γ) := (coarseBond γ).injective
  unfold Restoration.energyRaw
  apply congrArg RCLike.ofReal
  let e := (Equiv.addRight a).prodCongr (Equiv.refl (Fin 2))
  rw [← (e.prodCongr (e.prodCongr e)).tsum_eq]
  apply tsum_congr
  intro l
  change (if Periods.plane.sites (E.image (symEdge γ)) = P.image (symMap γ) ∧
    R.squareGraph (symMap γ Y) (edgeShift a l.2.1) (edgeShift a l.2.2) = E.image (symEdge γ)
    then R.squareAvg (symMap γ Y) (edgeShift a l.1) (edgeShift a l.2.1) (edgeShift a l.2.2) V
    else 0) = _
  have hcond : Periods.plane.sites (E.image (symEdge γ)) = P.image (symMap γ) ∧
      R.squareGraph (symMap γ Y) (edgeShift a l.2.1) (edgeShift a l.2.2) = E.image (symEdge γ) ↔
      Periods.plane.sites E = P ∧ R.squareGraph Y l.2.1 l.2.2 = E := by
    rw [sites_square, squareGraph_square_shift R hs γ hg]
    simp only [(Finset.image_injective hi).eq_iff, (Finset.image_injective hj).eq_iff]
  apply if_congr hcond
  · rw [← ha, squareAvg_translate]
    change R.squareAvg Y l.1 l.2.1 l.2.2 (fun x => V (x + (symMap γ Y - Y))) = _
    rw [← centered_shift γ Y V, squareAvg_centered R hs γ hg]
  · rfl

theorem poly_square (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (γ : Bool × Bool × Bool) (hg : γ ∈ R.sym) (B : 𝕜) (Y : Lattice)
    (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    R.polyRaw B (symMap γ Y) (P.image (symMap γ)) (E.image (symEdge γ)) V =
      R.polyRaw B Y P E (fun x => V (symMap γ x)) := by
  have hi : Function.Injective (symMap γ) := (coarseSite γ).injective
  have hj : Function.Injective (symEdge γ) := (coarseBond γ).injective
  unfold Restoration.polyRaw
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  apply congrArg RCLike.ofReal
  apply tsum_congr
  intro d
  have hcond : Periods.plane.sites (E.image (symEdge γ)) = P.image (symMap γ) ∧
      R.graph (symMap γ Y) d = E.image (symEdge γ) ↔
      Periods.plane.sites E = P ∧ R.graph Y d = E := by
    rw [sites_square, graph_square R hs γ hg]
    simp only [(Finset.image_injective hi).eq_iff, (Finset.image_injective hj).eq_iff]
  apply if_congr hcond
  · congr 1
    have hp' : 1 ≤ p.2 := by
      simp [polyOrders] at hp
      rcases hp with h|h|h|h|h <;> simp [h]
    have h := (PolyTerms.proof n p.2 R.sym d (toPlane Y) hp' hs).2.2.2.1 γ hg
      (Periods.plane.extend V)
    change polyTermOn R.sym d (sqMap γ (toPlane Y)) (Periods.plane.extend V) = _
    rw [h]
    rfl
  · rfl

end SigmaModel.StepRestoration
