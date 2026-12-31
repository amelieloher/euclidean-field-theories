module

public import SigmaModel.Proofs.Step.Taylor.GatherSum
public import SigmaModel.Proofs.Step.Taylor.ClippedFields
public import SigmaModel.Proofs.Step.ChangeBounds.Graph
public import SigmaModel.Proofs.Step.ChangeBounds.GeometryTools
public import SigmaModel.Proofs.Loc.Near.PolygonGeometry
public import SigmaModel.Proofs.Obs.Classes.PolyTerms
public import SigmaModel.Proofs.Tools.TorusDist.Distance
public import SigmaModel.Proofs.Step.FormalContraction.FamilyBounds
public import SigmaModel.Proofs.Step.WindowTail.Geometry

/-! Gather the nominal polynomial terms for ModelTaylor (L2081, L2086–L2088). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical LocSiteSums LocNear ChangeBoundsProof

private theorem poly_values_summable {n h : ℕ} {σ N : ℝ} (hσ : 0 ≤ σ)
    (a : (Fin h → Site 0 0 × Site 0 0) → ℝ) (ha : FamilyLe σ N a)
    (sym : Finset (Bool × Bool × Bool)) (o : Site 0 0) (V : Config (Site 0 0) n) :
    Summable fun r => |a r * polyTermOn sym r o V| := by
  have hs : Summable (fun r => |a r| * pairWeight σ r) :=
    summable_of_sum_le (fun r => mul_nonneg (abs_nonneg _)
      (FormalContraction.weight_nonneg _ _)) ha
  refine (hs.mul_left 2).of_nonneg_of_le (fun _ => abs_nonneg _) fun r => ?_
  rw [abs_mul]
  have hd : displacementFactor r ≤ pairWeight σ r := by
    have hD := displacement_one_le r
    calc
      _ ≤ displacementFactor r ^ 3 := by
        simpa using pow_le_pow_right₀ hD (show 1 ≤ 3 by decide)
      _ ≤ ∏ j, polyWeight σ (r j).1 * polyWeight σ (r j).2 := displacement_cubed_le r hσ
      _ ≤ _ := by unfold pairWeight; apply le_add_of_nonneg_right; split <;> positivity
  calc
    _ ≤ |a r| * (2 * displacementFactor r) :=
      mul_le_mul_of_nonneg_left (polyTermOn_bound sym r o V) (abs_nonneg _)
    _ ≤ _ := by rw [mul_left_comm]; gcongr

/-- A polynomial graph that fits in the ball reads the same function on the clipped field. -/
theorem poly_clip_eq {n h : ℕ} (R : Restoration ℝ n) (X : StepData) (Y : Lattice)
    (V : Config Lattice n) (r : Fin h → Site 0 0 × Site 0 0)
    (hh : 0 < h) (hs : R.sym = Finset.univ ∨ R.sym = turnCodes)
    (hgraph : R.graph Y r ⊆ Periods.plane.bondsIn (Periods.plane.ball X.M' Y)) :
    polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V) =
      polyTermOn R.sym r (toPlane Y) (Periods.plane.extend (clipped X Y V)) := by
  have hlocal := (PolyTerms.proof n h R.sym r (toPlane Y) hh hs).1
  apply hlocal
  intro x hx
  have hx' : toLattice x ∈ Periods.plane.sites (R.graph Y r) := by
    exact LocScore.polyGraphSites_map x _ hx
  have hP := sites_subset_of_bondsIn Periods.plane hgraph hx'
  change V (toLattice x) = clipped X Y V (toLattice x)
  exact (clipped_eq V hP).symm

/-- The omitted polynomial graphs have total external displacement of order the ball radius. -/
theorem graph_outside_length {n h : ℕ} (R : Restoration ℝ n) (Y : Lattice)
    (r : Fin h → Site 0 0 × Site 0 0) (M : ℕ) (hM : 8 ≤ (M : ℝ))
    (hout : ¬ R.graph Y r ⊆ Periods.plane.bondsIn (Periods.plane.ball M Y)) :
    (M : ℝ) / 8 ≤ polyLength r := by
  apply large_poly_length r R.sym (toPlane Y) hM
  intro hw
  apply hout
  apply bondsIn_of_sites_subset Periods.plane
  intro x hx
  have hdist := hw Y (graph_anchor R Y r) x hx
  have hd := (Tools.dist_le_graphDist Periods.plane Y x).trans hdist
  exact (WindowTail.ball_iff Y x M).mpr hd

/-- Gather a graph-labelled family with its associated site labels. -/
theorem sum_graph_fibers {ι A B : Type*} (P : Finset A) (E : Finset B)
    (sites : B → A) (graph : ι → B) (f : ι → ℝ)
    (hf : Summable fun r => |f r|) (hsite : ∀ r, graph r ∈ E → sites (graph r) ∈ P) :
    (∑ Q ∈ P, ∑ Z ∈ E, ∑' r, if sites Z = Q ∧ graph r = Z then f r else 0) =
      ∑' r, if graph r ∈ E then f r else 0 := by
  let key (r : ι) := (sites (graph r), graph r)
  calc
    _ = ∑ k ∈ P ×ˢ E, ∑' r, if key r = k then f r else 0 := by
      rw [Finset.sum_product]
      apply Finset.sum_congr rfl
      intro Q _
      apply Finset.sum_congr rfl
      intro Z _
      apply tsum_congr
      intro r
      by_cases h : graph r = Z <;> simp [key, h]
    _ = ∑' r, if key r ∈ P ×ˢ E then f r else 0 :=
      by
        have hs := sum_gather_fibers (P ×ˢ E) key f hf
        convert hs using 1 <;> congr 1
        · funext k
          apply tsum_congr
          intro r
          by_cases hr : key r = k <;> simp [hr]
        · funext r
          by_cases hr : key r ∈ P ×ˢ E <;> simp [hr]
    _ = _ := by
      apply tsum_congr
      intro r
      have hkey : key r ∈ P ×ˢ E ↔ graph r ∈ E := by
        simp only [key, Finset.mem_product]
        exact ⟨And.right, fun h => ⟨hsite r h, h⟩⟩
      simp only [hkey]

private theorem poly_gather_fiber {n h : ℕ} (R : Restoration ℝ n) (Y : Lattice)
    (V : Config Lattice n) {σ N : ℝ} (hσ : 0 ≤ σ)
    (a : (Fin h → Site 0 0 × Site 0 0) → ℝ) (ha : FamilyLe σ N a) :
    let P := Periods.plane.ball R.M Y
    let E := Periods.plane.bondsIn P
    (∑ Q ∈ P.powerset, ∑ Z ∈ E.powerset, ∑' r,
      if Periods.plane.sites Z = Q ∧ R.graph Y r = Z then
        a r * polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V) else 0) =
      ∑' r, if R.graph Y r ⊆ E then
        a r * polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V) else 0 := by
  let P := Periods.plane.ball R.M Y
  let E := Periods.plane.bondsIn P
  change (∑ Q ∈ P.powerset, ∑ Z ∈ E.powerset, ∑' r,
      if Periods.plane.sites Z = Q ∧ R.graph Y r = Z then
        a r * polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V) else 0) = _
  let f : (Fin h → Site 0 0 × Site 0 0) → ℝ :=
    fun r => a r * polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V)
  have hf := poly_values_summable hσ a ha R.sym (toPlane Y) (Periods.plane.extend V)
  have hsite (r : Fin h → Site 0 0 × Site 0 0) (hr : R.graph Y r ∈ E.powerset) :
      Periods.plane.sites (R.graph Y r) ∈ P.powerset :=
    Finset.mem_powerset.mpr (sites_subset_of_bondsIn Periods.plane (Finset.mem_powerset.mp hr))
  have he := sum_graph_fibers P.powerset E.powerset Periods.plane.sites
    (fun r : Fin h → Site 0 0 × Site 0 0 => R.graph Y r) f hf hsite
  simpa only [Finset.mem_powerset, f] using he

/-- The polynomial part of the gathered key is the sum of the terms with graphs in the ball. -/
theorem gathered_poly {n : ℕ} (R : Restoration ℝ n) (B : ℝ) (Y : Lattice)
    (V : Config Lattice n) {σ N : ℝ} (hσ : 0 ≤ σ)
    (ha : InBox (fun _ => σ) (fun _ => N) R.poly) :
    (R.polyRaw B).gather Periods.plane R.M Y (Periods.plane.ball R.M Y)
      (Periods.plane.bondsIn (Periods.plane.ball R.M Y)) V =
    ∑ p ∈ polyOrders, B ^ ((p.2 : ℤ) - p.1) *
      ∑' r : Fin p.2 → Site 0 0 × Site 0 0,
        if R.graph Y r ⊆ Periods.plane.bondsIn (Periods.plane.ball R.M Y) then
          R.poly p.1 p.2 r * polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V) else 0 := by
  let P := Periods.plane.ball R.M Y
  let E := Periods.plane.bondsIn P
  rw [gather_ball]
  change (∑ Q ∈ P.powerset, ∑ Z ∈ E.powerset, ∑ p ∈ polyOrders,
    B ^ ((p.2 : ℤ) - p.1) * (∑' r : Fin p.2 → Site 0 0 × Site 0 0,
      if Periods.plane.sites Z = Q ∧ R.graph Y r = Z then
        R.poly p.1 p.2 r * polyTermOn R.sym r (toPlane Y) (Periods.plane.extend V) else 0)) = _
  simp_rw [Finset.sum_comm (s := E.powerset) (t := polyOrders)]
  rw [Finset.sum_comm (s := P.powerset) (t := polyOrders)]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [← Finset.mul_sum]
  apply congrArg (fun a : ℝ => B ^ ((p.2 : ℤ) - p.1) * a)
  exact poly_gather_fiber R Y V hσ (R.poly p.1 p.2) (ha p hp)

end SigmaModel.ModelTaylorAux


