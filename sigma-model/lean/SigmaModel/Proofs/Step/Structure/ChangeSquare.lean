module

public import SigmaModel.Proofs.Step.Structure.CounterSquare
public import SigmaModel.Proofs.Step.Structure.ChangeTranslation
public import SigmaModel.Proofs.Step.Structure.PlaneMove

/-! Square covariance of the restoration mask changes (L2121–L2137). -/

public section

namespace SigmaModel.StepRestoration

open Classical ExpTranslation ExpSquareSymmetry RestoreBoundsAux

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

private theorem centered_sum (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (γ : Bool × Bool × Bool) (hg : γ ∈ R.sym) (Y : Lattice)
    (F : Config Lattice n → ℝ) (V : Config Lattice n) :
    (∑ δ ∈ R.sym, F (Restoration.turned δ Y (Restoration.turned γ Y V))) =
      ∑ δ ∈ R.sym, F (Restoration.turned δ Y V) := by
  simp only [turned_comp]
  let G (δ : Bool × Bool × Bool) := F (Restoration.turned δ Y V)
  change (∑ δ ∈ R.sym, G (StepSymmetry.composeCode γ δ)) = ∑ δ ∈ R.sym, G δ
  calc
    _ = ∑ δ ∈ R.sym.image (StepSymmetry.composeCode γ), G δ := by
      rw [Finset.sum_image (fun _ _ _ _ he => StepSymmetry.composeCode_injective γ he)]
    _ = _ := by rw [StepSymmetry.image_composeCode hs hg]

private theorem square_short {κ : Type} [RCLike κ] (γ : Bool × Bool × Bool)
    (u : ℝ) (J : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    Periods.plane.short (𝕜 := κ) u (J.image (symEdge γ)) V =
      Periods.plane.short u J (fun x => V (symMap γ x)) :=
  short_move (squareEdgeMove γ) u J V

private theorem square_diff (γ : Bool × Bool × Bool) (e : EdgeOf Lattice)
    (V : Config Lattice n) :
    ‖Periods.plane.diff V (symEdge γ e)‖ =
      ‖Periods.plane.diff (fun x => V (symMap γ x)) e‖ := by
  obtain h | h := coarse_endpoints γ e
  · simp only [Periods.diff, h.1, h.2]
  · simp only [Periods.diff, h.1, h.2, norm_sub_rev]

private theorem square_weight (γ : Bool × Bool × Bool) (Y : Lattice) (e : EdgeOf Lattice) :
    coarseEndWeight Periods.plane (symEdge γ e) (symMap γ Y) =
      coarseEndWeight Periods.plane e Y :=
  (squareEdgeMove γ).coarseWeight_move Y e

private noncomputable def chordChange (Y : Lattice) (V : Config Lattice n) : ℝ :=
  ∑ e ∈ R.star Y, coarseEndWeight Periods.plane e Y *
    (surrogate R.geom.c₀ R.geom.dStar R.u ‖Periods.plane.diff V e‖ -
      Periods.plane.short R.u (R.star Y) V * (R.geom.c₀ * ‖Periods.plane.diff V e‖ ^ 2 / 2))

private noncomputable def rootChange (Y : Lattice) (e f h : EdgeOf Lattice)
    (V : Config Lattice n) : ℝ :=
  (∑ δ ∈ R.sym, (Periods.plane.mask R.geom.rStar R.u (Restoration.turned δ Y V) e -
    Periods.plane.short R.u (R.squareGraph Y f h) V) *
      R.rootPart Y e f h (Restoration.turned δ Y V)) / R.sym.card

private theorem chordChange_square (γ : Bool × Bool × Bool) (Y : Lattice)
    (V : Config Lattice n) :
    chordChange R (symMap γ Y) V = chordChange R Y (fun x => V (symMap γ x)) := by
  unfold chordChange
  have hi : Function.Injective (symEdge γ) := (coarseBond γ).injective
  rw [star_square R γ Y, Finset.sum_image (fun _ _ _ _ h => hi h)]
  simp only [square_weight, square_diff, square_short]

private theorem rootChange_square (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (γ : Bool × Bool × Bool) (hg : γ ∈ R.sym) (Y : Lattice) (e f h : EdgeOf Lattice)
    (V : Config Lattice n) :
    let a := symMap γ Y - Y
    rootChange R (symMap γ Y) (edgeShift a e) (edgeShift a f) (edgeShift a h) V =
      rootChange R Y e f h (fun x => V (symMap γ x)) := by
  let a := symMap γ Y - Y
  let W : Config Lattice n := fun x => V (x+a)
  let V' : Config Lattice n := fun x => V (symMap γ x)
  have ha : Y + a = symMap γ Y := by dsimp [a]; abel
  have hW : Restoration.turned γ Y W = V' := centered_shift γ Y V
  have ht (δ : Bool × Bool × Bool) :
      (fun x => Restoration.turned δ (symMap γ Y) V (x+a)) = Restoration.turned δ Y W := by
    rw [← ha]
    exact funext fun x => turned_translate a Y x δ V
  have hm (δ : Bool × Bool × Bool) :
      Periods.plane.mask R.geom.rStar R.u (Restoration.turned δ (symMap γ Y) V)
        (edgeShift a e) = Periods.plane.mask R.geom.rStar R.u (Restoration.turned δ Y W) e := by
    rw [mask_translate, ht]
  have hr (δ : Bool × Bool × Bool) :
      R.rootPart (symMap γ Y) (edgeShift a e) (edgeShift a f) (edgeShift a h)
        (Restoration.turned δ (symMap γ Y) V) = R.rootPart Y e f h (Restoration.turned δ Y W) := by
    rw [← ha, root_translate, ha, ht]
  have hg' : R.squareGraph (symMap γ Y) (edgeShift a f) (edgeShift a h) =
      (R.squareGraph Y f h).image (symEdge γ) :=
    squareGraph_square_shift R hs γ hg Y f h
  change rootChange R (symMap γ Y) (edgeShift a e) (edgeShift a f) (edgeShift a h) V =
    rootChange R Y e f h V'
  unfold rootChange
  rw [hg', square_short]
  simp only [hm, hr]
  let F : Config Lattice n → ℝ := fun q =>
    (Periods.plane.mask R.geom.rStar R.u q e -
      Periods.plane.short R.u (R.squareGraph Y f h) V') * R.rootPart Y e f h q
  change (∑ δ ∈ R.sym, F (Restoration.turned δ Y W)) / R.sym.card =
    (∑ δ ∈ R.sym, F (Restoration.turned δ Y V')) / R.sym.card
  rw [← hW, centered_sum R hs γ hg]

private theorem energyChange_eq (Y : Lattice) (P : Finset Lattice) (V : Config Lattice n) :
    R.energyChange Y P V = ((if P = Periods.plane.ball R.M Y then chordChange R Y V else 0) +
      ∑' l : EdgeOf Lattice × EdgeOf Lattice × EdgeOf Lattice,
        if Periods.plane.ball R.M Y ∪ Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2) = P
        then rootChange R Y l.1 l.2.1 l.2.2 V else 0 : ℝ) := rfl

/-- The energy mask changes are covariant by reindexing the square average. -/
theorem energyChange_square (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (γ : Bool × Bool × Bool) (hg : γ ∈ R.sym) (Y : Lattice) (P : Finset Lattice)
    (V : Config Lattice n) :
    R.energyChange (symMap γ Y) (P.image (symMap γ)) V =
      R.energyChange Y P (fun x => V (symMap γ x)) := by
  let a := symMap γ Y - Y
  have hi : Function.Injective (symMap γ) := (coarseSite γ).injective
  have hb : Periods.plane.ball R.M (symMap γ Y) =
      (Periods.plane.ball R.M Y).image (symMap γ) := move_ball_square γ Y R.M
  rw [energyChange_eq, energyChange_eq]
  apply congrArg RCLike.ofReal
  apply congrArg₂ (· + ·)
  · have hcond : P.image (symMap γ) = Periods.plane.ball R.M (symMap γ Y) ↔
        P = Periods.plane.ball R.M Y := by
      rw [hb]
      exact (Finset.image_injective hi).eq_iff
    exact if_congr hcond (chordChange_square R γ Y V) rfl
  · let e := (Equiv.addRight a).prodCongr (Equiv.refl (Fin 2))
    rw [← (e.prodCongr (e.prodCongr e)).tsum_eq]
    apply tsum_congr
    intro l
    change (if Periods.plane.ball R.M (symMap γ Y) ∪
      Periods.plane.sites (R.squareGraph (symMap γ Y) (edgeShift a l.2.1) (edgeShift a l.2.2)) =
      P.image (symMap γ) then
      rootChange R (symMap γ Y) (edgeShift a l.1) (edgeShift a l.2.1) (edgeShift a l.2.2) V
      else 0) = _
    have hg' : R.squareGraph (symMap γ Y) (edgeShift a l.2.1) (edgeShift a l.2.2) =
        (R.squareGraph Y l.2.1 l.2.2).image (symEdge γ) :=
      squareGraph_square_shift R hs γ hg Y l.2.1 l.2.2
    have hcond : Periods.plane.ball R.M (symMap γ Y) ∪
        Periods.plane.sites (R.squareGraph (symMap γ Y) (edgeShift a l.2.1) (edgeShift a l.2.2)) =
        P.image (symMap γ) ↔
        Periods.plane.ball R.M Y ∪ Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2) = P := by
      rw [hb, hg', sites_square, ← Finset.image_union]
      exact (Finset.image_injective hi).eq_iff
    exact if_congr hcond (rootChange_square R hs γ hg Y l.1 l.2.1 l.2.2 V) rfl

/-- The complete raw mask changes have square covariance with the two axial directions permuted. -/
theorem restChange_square (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (γ : Bool × Bool × Bool) (hg : γ ∈ R.sym)
    (hc : ∀ Y P E V, R.raw (symMap γ Y) (P.image (symMap γ)) (E.image (symEdge γ)) V =
      R.raw Y P E (fun x => V (symMap γ x)))
    (Y : Lattice) (P : Finset Lattice) (V : Config Lattice n) :
    R.restChange (symMap γ Y) (P.image (symMap γ)) V =
      R.restChange Y P (fun x => V (symMap γ x)) := by
  unfold Restoration.restChange
  rw [energyChange_square R hs γ hg]
  congr 1
  rw [← (coarseBond γ).finsetCongr.tsum_eq]
  apply tsum_congr
  intro E
  have he : (coarseBond γ).finsetCongr E = E.image (symEdge γ) := by
    simp only [Equiv.finsetCongr_apply, Finset.map_eq_image, Equiv.coe_toEmbedding]
    rfl
  rw [he]
  simp only [Restoration.testValue, hc, Restoration.slopeRest,
    slope_square R R.raw γ hc, slope_square R R.energyRaw γ (energy_square R hs γ hg),
    axis_square, star_square R γ Y, square_short]
  congr 1
  simp only [Fin.sum_univ_two]
  rcases γ with ⟨a,b,c⟩
  cases a
  · rfl
  · simp [direction, add_comm]

end SigmaModel.StepRestoration

