module

public import SigmaModel.Proofs.Step.Structure.Translation
public import SigmaModel.Proofs.Step.RestoreExponent.EnergyGeometry
public import SigmaModel.Proofs.Step.Structure.SmallTransport

/-! Translation covariance of mask transfers (L2121–L2137). -/

public section

namespace SigmaModel.StepRestoration

open Classical ExpTranslation LocSiteSums RestoreBoundsAux

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (R : Restoration 𝕜 n)

/-- The ball mask and every graph mask are transported by translations. -/
theorem short_translate (a : Lattice) (u : ℝ) (E : Finset (EdgeOf Lattice))
    (V : Config Lattice n) :
    Periods.plane.short (𝕜 := 𝕜) u (E.image (edgeShift a)) V =
      Periods.plane.short u E (fun x => V (x + a)) := by
  unfold Periods.short
  apply if_congr
  · simp only [Periods.Short, Finset.forall_mem_image, diff_translate]
  · rfl
  · rfl

private theorem ball_translate (a Y : Lattice) :
    Periods.plane.ball R.M (Y + a) = (Periods.plane.ball R.M Y).image (siteShift a) := by
  rw [plane_ball_eq, plane_ball_eq]
  exact planeBall_shift a Y R.M

theorem mask_translate (a : Lattice) (V : Config Lattice n) (e : EdgeOf Lattice) :
    Periods.plane.mask R.geom.rStar R.u V (edgeShift a e) =
      Periods.plane.mask R.geom.rStar R.u (fun x => V (x + a)) e := by
  have h := RestoreExponentProof.mask_move (StepSymmetry.EdgeMove.shift Periods.plane (-a))
    (RestoreExponentProof.bondDist_shift (-a)) R.geom.rStar R.u
      (fun x => V (x + a)) (edgeShift a e)
  simpa [StepSymmetry.EdgeMove.shift, edgeShift] using h

/-- The energy's kinetic mask changes are translated with their retained supports. -/
theorem energyChange_translate (a Y : Lattice) (P : Finset Lattice) (V : Config Lattice n) :
    R.energyChange (Y + a) (P.image (siteShift a)) V =
      R.energyChange Y P (fun x => V (x + a)) := by
  have hstar : R.star (Y + a) = (R.star Y).image (edgeShift a) :=
    graph_translate R a Y Fin.elim0
  have hgraph := squareGraph_translate R a Y
  unfold Restoration.energyChange
  apply congrArg RCLike.ofReal
  apply congrArg₂ (· + ·)
  · have hcond : P.image (siteShift a) = Periods.plane.ball R.M (Y+a) ↔
        P = Periods.plane.ball R.M Y := by
      rw [ball_translate]
      exact (Finset.image_injective (siteShift_injective a)).eq_iff
    apply if_congr hcond
    · rw [hstar, Finset.sum_image (fun _ _ _ _ h => edgeShift_injective a h)]
      simp only [coarseEndWeight_shift, diff_translate, short_translate]
    · rfl
  · let e := (Equiv.addRight a).prodCongr (Equiv.refl (Fin 2))
    rw [← (e.prodCongr (e.prodCongr e)).tsum_eq]
    apply tsum_congr
    intro l
    have hcond : Periods.plane.ball R.M (Y + a) ∪
        Periods.plane.sites (R.squareGraph (Y + a) (edgeShift a l.2.1) (edgeShift a l.2.2)) =
        P.image (siteShift a) ↔ Periods.plane.ball R.M Y ∪
          Periods.plane.sites (R.squareGraph Y l.2.1 l.2.2) = P := by
      rw [ball_translate, hgraph, sites_shift, ← Finset.image_union]
      exact (Finset.image_injective (siteShift_injective a)).eq_iff
    change (if Periods.plane.ball R.M (Y + a) ∪
      Periods.plane.sites (R.squareGraph (Y + a) (edgeShift a l.2.1) (edgeShift a l.2.2)) =
      P.image (siteShift a) then
      (∑ γ ∈ R.sym, (Periods.plane.mask R.geom.rStar R.u (Restoration.turned γ (Y+a) V)
        (edgeShift a l.1) -
        Periods.plane.short R.u (R.squareGraph (Y+a) (edgeShift a l.2.1) (edgeShift a l.2.2)) V) *
        R.rootPart (Y+a) (edgeShift a l.1) (edgeShift a l.2.1) (edgeShift a l.2.2)
          (Restoration.turned γ (Y+a) V)) / R.sym.card else 0) = _
    apply if_congr hcond
    · simp only [mask_translate, hgraph, short_translate, root_translate]
      congr 1
      apply Finset.sum_congr rfl
      intro γ _
      have ht : (fun x => Restoration.turned γ (Y+a) V (x+a)) =
          Restoration.turned γ Y (fun x => V (x+a)) :=
        funext fun x => turned_translate a Y x γ V
      rw [ht]
    · rfl

/-- The aligned-value and affine mask transfers are translation covariant. -/
theorem restChange_translate
    (hc : ∀ a Y P E V, R.raw (Y + a) (P.image (siteShift a))
      (E.image (edgeShift a)) V = R.raw Y P E (fun x => V (x + a)))
    (a Y : Lattice) (P : Finset Lattice) (V : Config Lattice n) :
    R.restChange (Y + a) (P.image (siteShift a)) V = R.restChange Y P (fun x => V (x + a)) := by
  have ht (F : TermFamily 𝕜 n Lattice)
      (hF : ∀ a Y P E V, F (Y + a) (P.image (siteShift a)) (E.image (edgeShift a)) V =
        F Y P E (fun x => V (x + a))) (E : Finset (EdgeOf Lattice)) (μ : Fin 2) :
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
  have hstar : R.star (Y + a) = (R.star Y).image (edgeShift a) :=
    graph_translate R a Y Fin.elim0
  unfold Restoration.restChange
  rw [energyChange_translate]
  congr 1
  let e := (Equiv.addRight a).prodCongr (Equiv.refl (Fin 2))
  rw [← e.finsetCongr.tsum_eq]
  apply tsum_congr
  intro E
  have he : e.finsetCongr E = E.image (edgeShift a) := by
    simp [e, Equiv.finsetCongr_apply, Finset.map_eq_image]
    rfl
  rw [he]
  simp only [Restoration.testValue, hc, Restoration.slopeRest,
    ht R.raw hc, ht R.energyRaw (energy_translate R), haxis, hstar, short_translate]

end SigmaModel.StepRestoration

