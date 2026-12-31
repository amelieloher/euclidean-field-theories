module

public import SigmaModel.Statements.Cluster.Reversal
public import SigmaModel.Proofs.Cluster.Cells.Geometry
public import SigmaModel.Proofs.Cluster.Grid.Cells
public import SigmaModel.Proofs.Bg.Laws.Tower.Separated

/-!
# ScreenCellIndependence
The conditional law with the grid fixed factors over the cell interiors at L6177.
-/

public section

open MeasureTheory ProbabilityTheory

namespace SigmaModel
namespace ScreenCells

variable {n a b t w S : ℕ}

theorem continuous_first (hn : 3 ≤ n) : Continuous (screenFirst hn) :=
  (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) _).comp continuous_subtype_val

theorem condUpdate_probability (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) : IsProbabilityMeasure (Bg.condUpdate β Q η) := by
  have := isProbabilityMeasure_condLaw hn β Q η
  unfold Bg.condUpdate
  exact ⟨by rw [Measure.map_apply (continuous_glue Q η).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

theorem integral_update_of_fixed (hn : 0 < n) (β : ℝ) (Q : Finset (Site t w))
    (η : Config (Site t w) n) (x : Site t w) (hx : x ∉ Q) (f : Sph n → ℝ)
    (hf : Measurable f) : (∫ q, f (q x) ∂(Bg.condUpdate β Q η)) = f (η x) := by
  have := isProbabilityMeasure_condLaw hn β Q η
  unfold Bg.condUpdate
  have hm : Measurable (fun q : Config (Site t w) n => f (q x)) :=
    hf.comp (measurable_pi_apply x)
  rw [integral_map (continuous_glue Q η).measurable.aemeasurable hm.aestronglyMeasurable]
  simp [glue_of_notMem _ _ hx]

variable [NeZero a] [NeZero b] [NeZero t] [NeZero w]

theorem mem_owner_of_not_mem_grid (ht : ScreeningTorus a b S t w)
    (o : Site t w) {x : Site t w} (hx : x ∉ screenGrid o S Finset.univ) :
    x ∈ screenCellInterior o S (screenOwner a b o S x) := by
  obtain ⟨v, hv, _⟩ := (ScreenGridCells.proof a b t w S ht o).1 x |>.mp hx
  simpa only [owner_of_mem ht hv] using hv

theorem neighbours_mem_grid (ht : ScreeningTorus a b S t w)
    (o : Site t w) {v : Site a b} {y : Site t w}
    (hy : y ∈ Bg.exteriorNeighbours (screenCellInterior o S v)) :
    y ∈ screenGrid o S Finset.univ := by
  obtain ⟨hOut, x, hx, k, e | e⟩ := hy
  · by_contra hyG
    obtain ⟨z, hz, _⟩ := (ScreenGridCells.proof a b t w S ht o).1 y |>.mp hyG
    have hvz : v ≠ z := fun h => hOut (h ▸ hz)
    exact (ScreenGridCells.proof a b t w S ht o).2.2.1 v z hvz x hx k (e ▸ hz)
  · by_contra hyG
    obtain ⟨z, hz, _⟩ := (ScreenGridCells.proof a b t w S ht o).1 y |>.mp hyG
    have hzv : z ≠ v := fun h => hOut (h ▸ hz)
    exact (ScreenGridCells.proof a b t w S ht o).2.2.1 z v hzv y hz k (e ▸ hx)

theorem map_update_cells (hn : 0 < n) (ht : ScreeningTorus a b S t w) (β : ℝ)
    (o : Site t w) (η : Config (Site t w) n) :
    let I := screenCellInterior (a := a) (b := b) o S
    let Q := Finset.univ \ screenGrid o S Finset.univ
    (Bg.condUpdate β Q η).map (fun q v => (I v).restrict q) =
      Measure.pi (fun v => condLaw β (I v) η) := by
  obtain ⟨hc, hd, hs, _, _⟩ := ScreenGridCells.proof a b t w S ht o
  dsimp only
  have he : (Finset.univ : Finset (Site t w)) \ screenGrid o S Finset.univ =
      Finset.univ.biUnion (screenCellInterior (a := a) (b := b) o S) := by
    ext x
    simpa only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and] using
      (hc x).trans ⟨ExistsUnique.exists, fun ⟨v, hv⟩ => ⟨v, hv, fun z hz =>
        (owner_of_mem ht hz).symm.trans (owner_of_mem ht hv)⟩⟩
  rw [he]
  exact Bg.CondSeparated.proof (Site a b) n t w hn β _ hd hs η

theorem map_update_cell (hn : 0 < n) (ht : ScreeningTorus a b S t w) (β : ℝ)
    (o : Site t w) (η : Config (Site t w) n) (v : Site a b) :
    let I := screenCellInterior o S v
    let Q := Finset.univ \ screenGrid o S Finset.univ
    (Bg.condUpdate β Q η).map I.restrict = condLaw β I η := by
  let I := screenCellInterior (a := a) (b := b) o S
  have h (u : Site a b) : IsProbabilityMeasure (condLaw β (I u) η) :=
    isProbabilityMeasure_condLaw hn β (I u) η
  change (Bg.condUpdate β (Finset.univ \ screenGrid o S Finset.univ) η).map
    (I v).restrict = condLaw β (I v) η
  rw [← (measurePreserving_eval (fun u => condLaw β (I u) η) v).map_eq,
    ← map_update_cells hn ht β o η]
  exact (Measure.map_map (measurable_pi_apply v)
    (Measurable.of_eval fun u => Finset.measurable_restrict (I u))).symm

omit [NeZero t] [NeZero w] in
private theorem ae_fixed (β : ℝ) (Q : Finset (Site t w)) (η : Config (Site t w) n)
    (x : Site t w) (hx : x ∉ Q) : ∀ᵐ q ∂(Bg.condUpdate β Q η), q x = η x := by
  unfold Bg.condUpdate
  exact (ae_map_iff (continuous_glue Q η).measurable.aemeasurable
    (measurableSet_eq_fun (measurable_pi_apply x) measurable_const)).mpr
      (Filter.Eventually.of_forall fun q => glue_of_notMem q η hx)

private theorem independent_restrict (hn : 0 < n) (ht : ScreeningTorus a b S t w)
    (β : ℝ) (o : Site t w) (η : Config (Site t w) n) :
    let I := screenCellInterior (a := a) (b := b) o S
    let Q := Finset.univ \ screenGrid o S Finset.univ
    iIndepFun (fun v => (I v).restrict) (Bg.condUpdate β Q η) := by
  have := condUpdate_probability hn β (Finset.univ \ screenGrid o S Finset.univ) η
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (fun v => (Finset.measurable_restrict (screenCellInterior o S v)).aemeasurable)).mpr ?_
  rw [map_update_cells hn ht β o η]
  congr 1
  funext v
  exact (map_update_cell hn ht β o η v).symm

private theorem independent_cell_spins (hn : 0 < n) (ht : ScreeningTorus a b S t w)
    (β : ℝ) (o : Site t w) (η : Config (Site t w) n) (x y : Site t w)
    (hxy : screenOwner a b o S x ≠ screenOwner a b o S y) :
    (fun q : Config (Site t w) n => q x) ⟂ᵢ[Bg.condUpdate β
      (Finset.univ \ screenGrid o S Finset.univ) η] (fun q => q y) := by
  let G := screenGrid o S Finset.univ
  let Q := Finset.univ \ G
  let ν := Bg.condUpdate β Q η
  have fixed (z : Site t w) (hz : z ∈ G) : (fun q : Config (Site t w) n => q z) =ᵐ[ν]
      (fun _ => η z) :=
    ae_fixed β Q η z (fun hm => (Finset.mem_sdiff.mp hm).2 hz)
  have := condUpdate_probability hn β Q η
  by_cases hx : x ∈ G
  · exact (indepFun_const_left (μ := ν) (η x) (fun q => q y)).congr (fixed x hx).symm
      (Filter.EventuallyEq.rfl)
  by_cases hy : y ∈ G
  · exact (indepFun_const_right (μ := ν) (fun q => q x) (η y)).congr
      (Filter.EventuallyEq.rfl) (fixed y hy).symm
  exact ((independent_restrict hn ht β o η).indepFun hxy).comp
    (measurable_pi_apply ⟨x, mem_owner_of_not_mem_grid ht o hx⟩)
    (measurable_pi_apply ⟨y, mem_owner_of_not_mem_grid ht o hy⟩)

end ScreenCells

theorem ScreenCellIndependence.proof : ScreenCellIndependence.Stmt := by
  intro n a b t w S _ _ _ _ hn ht β o η σ g x y hxy
  let G := screenGrid o S Finset.univ
  let ηg := glue G (screenRotate hn o S G g false σ) η
  have hf := (ScreenCells.continuous_first hn).measurable
  have hx : Measurable (fun q : Config (Site t w) n => screenFirst hn (q x)) :=
    hf.comp (measurable_pi_apply x)
  have hy : Measurable (fun q : Config (Site t w) n => screenFirst hn (q y)) :=
    hf.comp (measurable_pi_apply y)
  have hi := (ScreenCells.independent_cell_spins (by omega) ht β o ηg x y hxy).comp hf hf
  exact hi.integral_mul_eq_mul_integral hx.aestronglyMeasurable hy.aestronglyMeasurable

end SigmaModel
