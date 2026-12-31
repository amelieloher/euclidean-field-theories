module

public import SigmaModel.Proofs.Exp.Translation.Geometry
public import SigmaModel.Proofs.Step.RestoreBounds.AxisJets

/-! Translation covariance of the restoration counterterms (L2097–L2127). -/

public section

namespace SigmaModel.StepRestoration

open Classical ExpTranslation LocSiteSums RestoreBoundsAux

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

theorem coarseEndWeight_shift (a : Lattice) (f : EdgeOf Lattice) (o : Lattice) :
    coarseEndWeight Periods.plane (edgeShift a f) (o + a) =
      coarseEndWeight Periods.plane f o := by
  simp only [coarseEndWeight, tip_shift, edgeShift, add_right_cancel_iff]
  split_ifs <;> simp_all

private theorem pathBonds_shift (a o r : Site 0 0) :
    pathBonds (o + a) r = (pathBonds o r).image (fun e => (e.1 + a, e.2)) := by
  simp only [pathBonds, Finset.image_union, Finset.image_image, Function.comp_def,
    add_right_comm o a]
 
private theorem polyGraphOn_shift (sym : Finset (Bool × Bool × Bool)) {k : ℕ}
    (r : Fin k → Site 0 0 × Site 0 0) (o a : Site 0 0) :
    polyGraphOn sym r (o + a) =
      (polyGraphOn sym r o).image (fun e => (e.1 + a, e.2)) := by
  simp only [polyGraphOn, pathBonds_shift, Finset.image_union, Finset.biUnion_image]

private theorem polyTermOn_shift {k : ℕ} (sym : Finset (Bool × Bool × Bool))
    (r : Fin k → Site 0 0 × Site 0 0) (o a : Site 0 0) (q : Config (Site 0 0) n) :
    polyTermOn sym r (o + a) (fun x => q (x - a)) = polyTermOn sym r o q := by
  simp only [polyTermOn, tangAt, unitSquare, add_sub_cancel_right,
    show ∀ z : Site 0 0, o + a + z - a = o + z from fun z => by abel,
    show ∀ z : Site 0 0, o + a - z - a = o - z from fun z => by abel]

private theorem toPlane_add' (x y : Lattice) : toPlane (x + y) = toPlane x + toPlane y := by
  simp [toPlane]

/-- A fixed displacement graph translates with its anchor. -/
theorem graph_translate (a Y : Lattice) {k : ℕ} (d : Fin k → Site 0 0 × Site 0 0) :
    R.graph (Y + a) d = (R.graph Y d).image (edgeShift a) := by
  simp only [Restoration.graph, toPlane_add', polyGraphOn_shift, Finset.image_image]
  congr 1
  funext e
  simp [edgeShift, toLattice_add, toLattice_toPlane]

theorem squareGraph_translate (a Y : Lattice) (f h : EdgeOf Lattice) :
    R.squareGraph (Y + a) (edgeShift a f) (edgeShift a h) =
      (R.squareGraph Y f h).image (edgeShift a) := by
  unfold Restoration.squareGraph
  simp only [add_sub_add_right_eq_sub,
    show ∀ y z t : Lattice, y + a + z - (t + a) = y + z - t from fun _ _ _ => by abel]
  exact graph_translate R a Y _

theorem turned_translate (a Y x : Lattice) (γ : Bool × Bool × Bool) (V : Config Lattice n) :
    Restoration.turned γ (Y + a) V (x + a) =
      Restoration.turned γ Y (fun z => V (z + a)) x := by
  simp only [Restoration.turned, add_sub_add_right_eq_sub]
  rw [add_right_comm]

theorem diff_translate (a : Lattice) (V : Config Lattice n) (e : EdgeOf Lattice) :
    Periods.plane.diff V (edgeShift a e) = Periods.plane.diff (fun x => V (x + a)) e := by
  simp [Periods.diff, tip_shift]

theorem root_translate (a Y : Lattice) (e f h : EdgeOf Lattice) (V : Config Lattice n) :
    R.rootPart (Y + a) (edgeShift a e) (edgeShift a f) (edgeShift a h) V =
      R.rootPart Y e f h (fun x => V (x + a)) := by
  simp only [Restoration.rootPart, coarseEndWeight_shift, edgeShift, add_sub_add_right_eq_sub]
  rw [← diff_translate, ← diff_translate]

private theorem squarePart_translate (a Y : Lattice) (e f h : EdgeOf Lattice)
    (V : Config Lattice n) :
    R.squarePart (Y + a) (edgeShift a e) (edgeShift a f) (edgeShift a h) V =
      R.squarePart Y e f h (fun x => V (x + a)) := by
  simp only [Restoration.squarePart, root_translate, (edgeShift_injective a).eq_iff,
    coarseEndWeight_shift, diff_translate]

theorem squareAvg_translate (a Y : Lattice) (e f h : EdgeOf Lattice)
    (V : Config Lattice n) :
    R.squareAvg (Y + a) (edgeShift a e) (edgeShift a f) (edgeShift a h) V =
      R.squareAvg Y e f h (fun x => V (x + a)) := by
  unfold Restoration.squareAvg
  congr 1
  apply Finset.sum_congr rfl
  intro γ _
  rw [squarePart_translate]
  congr 1
  funext x
  exact turned_translate a Y x γ V

/-- Every gathered energy key is translation covariant, including its value on long chords. -/
theorem energy_translate (a Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice))
    (V : Config Lattice n) :
    R.energyRaw (Y + a) (P.image (siteShift a)) (E.image (edgeShift a)) V =
      R.energyRaw Y P E (fun x => V (x + a)) := by
  unfold Restoration.energyRaw
  apply congrArg RCLike.ofReal
  let e := (Equiv.addRight a).prodCongr (Equiv.refl (Fin 2))
  rw [← (e.prodCongr (e.prodCongr e)).tsum_eq]
  apply tsum_congr
  intro l
  change (if Periods.plane.sites (E.image (edgeShift a)) = P.image (siteShift a) ∧
    R.squareGraph (Y + a) (edgeShift a l.2.1) (edgeShift a l.2.2) = E.image (edgeShift a)
    then R.squareAvg (Y + a) (edgeShift a l.1) (edgeShift a l.2.1) (edgeShift a l.2.2) V
    else 0) = _
  simp only [sites_shift, squareGraph_translate, (Finset.image_injective
    (siteShift_injective a)).eq_iff, (Finset.image_injective (edgeShift_injective a)).eq_iff,
    squareAvg_translate]

/-- Every polynomial key is translation covariant at any strength. -/
theorem poly_translate (B : 𝕜) (a Y : Lattice) (P : Finset Lattice)
    (E : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    R.polyRaw B (Y + a) (P.image (siteShift a)) (E.image (edgeShift a)) V =
      R.polyRaw B Y P E (fun x => V (x + a)) := by
  unfold Restoration.polyRaw
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  apply congrArg RCLike.ofReal
  apply tsum_congr
  intro d
  simp only [sites_shift, graph_translate, (Finset.image_injective
    (siteShift_injective a)).eq_iff, (Finset.image_injective (edgeShift_injective a)).eq_iff]
  split
  · congr 1
    rw [toPlane_add']
    have hV : Periods.plane.extend V =
        fun x => Periods.plane.extend (fun y => V (y + a)) (x - toPlane a) := by
      funext x
      have hx := congrArg toLattice (sub_add_cancel x (toPlane a))
      rw [toLattice_add, toLattice_toPlane] at hx
      simp only [Periods.extend, Periods.plane, AddMonoidHom.id_apply, hx]
    rw [hV, polyTermOn_shift]
  · rfl

/-- Translations preserve the individual aligned and axial tests. -/
theorem counter_translate
    (hc : ∀ a Y P E V, R.raw (Y + a) (P.image (siteShift a))
      (E.image (edgeShift a)) V = R.raw Y P E (fun x => V (x + a)))
    (a Y : Lattice) (P : Finset Lattice) (E : Finset (EdgeOf Lattice)) (V : Config Lattice n) :
    R.counter (Y + a) (P.image (siteShift a)) (E.image (edgeShift a)) V =
      R.counter Y P E (fun x => V (x + a)) := by
  have ht (F : TermFamily 𝕜 n Lattice)
      (hF : ∀ a Y P E V, F (Y + a) (P.image (siteShift a)) (E.image (edgeShift a)) V =
        F Y P E (fun x => V (x + a))) (μ : Fin 2) :
      R.testSlope μ (Y + a) (F (Y + a) (P.image (siteShift a)) (E.image (edgeShift a))) =
        R.testSlope μ Y (F Y P E) := by
    unfold Restoration.testSlope
    congr 1
    funext t
    simpa [Pi.add_apply] using hF a Y P E (fun x => tilt R.frame (t * (x μ - (Y+a) μ : ℤ)))
  have haxis (μ : Fin 2) :
      axisSquare μ (Y + a) V = axisSquare μ Y (fun x => V (x + a)) := by
    simp only [axis_formula]
    rw [show Y + a + unitStep μ = Y + unitStep μ + a by abel,
      show Y + a - unitStep μ = Y - unitStep μ + a by abel]
  simp only [Restoration.counter, Restoration.slopeRest, Restoration.testValue, hc,
    ht R.raw hc, ht R.energyRaw (energy_translate R), energy_translate R, poly_translate R,
    haxis]

end SigmaModel.StepRestoration
