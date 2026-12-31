module

public import Phi44Eps.Statements.S10.LatticeOperations
public import Phi44Eps.Proofs.S10.LatticeOperations.Pinned
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Phi44Eps.Proofs.Foundations.Kernels.Heat

/-!
# The contact on the lattice

Paper `paper/phi44eps.tex`, line 1806: the last two points are joined by the density `k_R` and removed.
-/

noncomputable section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.LatticeOps

variable {m : ℕ}

/-- The first points of a configuration and the last two. -/
private def contactEquiv : PinnedFamily Site (m + 1 + 1 + 1) ≃ PinnedFamily Site (m + 1) × (Site × Site) where
  toFun y := (⟨fun j => y.1 j.castSucc.castSucc, fun j hj => y.2 _ hj⟩, (y.1 (Fin.last _).castSucc, y.1 (Fin.last _)))
  invFun k := ⟨Fin.snoc (α := fun _ => Site) (Fin.snoc (α := fun _ => Site) k.1.1 k.2.1) k.2.2, fun j hj => by
    have h : j = (0 : Fin (m + 1)).castSucc.castSucc := Fin.ext hj
    rw [h, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact pinned_zero k.1⟩
  left_inv y := by
    refine Subtype.ext (funext fun j => ?_)
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => ?_) j) j <;> simp
  right_inv k := by
    refine Prod.ext (Subtype.ext (funext fun j => ?_)) (Prod.ext ?_ ?_) <;> simp

private theorem snoc_add {l : ℕ} (x : Fin l → Site) (a c : Site) :
    (Fin.snoc (α := fun _ => Site) (fun i => x i + c) (a + c) : Fin (l + 1) → Site) = fun i => Fin.snoc (α := fun _ => Site) x a i + c := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

private theorem heatDensity_scaled {R : ℝ} (hR : 0 < R) (x : Site) : latticeHeatDensity R (scaledSite R x) = R ^ 3 * smoothingKernel R x := by
  classical
  rw [latticeHeatDensity, tsum_eq_single x]
  · simp
  · intro y hy
    simp [(scaledSite_injective hR).ne hy]

private theorem heatDensity_zero {R : ℝ} {z : Space} (hz : z ∉ Set.range (scaledSite R)) : latticeHeatDensity R z = 0 := by
  classical
  have h (x : Site) : scaledSite R x ≠ z := fun h => hz ⟨x, h⟩
  simp [latticeHeatDensity, h]

private theorem heatDensity_bounds {R : ℝ} (hR : 0 < R) (z : Space) : 0 ≤ latticeHeatDensity R z ∧ latticeHeatDensity R z ≤ R ^ 3 := by
  have h3 : 0 ≤ R ^ 3 := by positivity
  by_cases hz : z ∈ Set.range (scaledSite R)
  · obtain ⟨x, rfl⟩ := hz
    rw [heatDensity_scaled hR]
    exact ⟨mul_nonneg h3 (Kernels.heatKernel_nonneg (sq_nonneg R) x), mul_le_of_le_one_right h3 (Kernels.heatKernel_le_one (sq_nonneg R) x)⟩
  · rw [heatDensity_zero hz]
    exact ⟨le_rfl, h3⟩

private theorem measurable_heatDensity (R : ℝ) : Measurable (latticeHeatDensity R) := by
  refine (measurable_const (a := (0 : ℝ))).measurable_of_countable_ne ((Set.countable_range (scaledSite R)).mono fun z hz => ?_)
  by_contra h
  exact hz (heatDensity_zero h).symm

/-- The contact of a measure on lattice configurations with the density `k_R`. -/
public theorem trace_latticeMeasure {R : ℝ} (hR : 0 < R) {l : ℕ} {w : (Fin (l + 2) → Site) → ℝ} (hw : Summable fun x : PinnedFamily Site (l + 2) => |w x.1|) :
    (Summable fun x : PinnedFamily Site (l + 2) => |w x.1 * (R ^ 3 * smoothingKernel R (x.1 (Fin.natAdd l 0) - x.1 (Fin.natAdd l 1)))|) ∧
      signedConfigTrace (latticeHeatDensity R) (latticeMeasure R w) =
        atoms (fun x : PinnedFamily Site (l + 2) => w x.1 * (R ^ 3 * smoothingKernel R (x.1 (Fin.natAdd l 0) - x.1 (Fin.natAdd l 1)))) fun x j =>
          scaledSite R (x.1 (Fin.castAdd 2 j)) := by
  have h (a b : Site) : R ^ 3 * smoothingKernel R (a - b) = latticeHeatDensity R (scaledSite R a - scaledSite R b) := by rw [← scaledSite_sub, heatDensity_scaled hR]
  simp only [h]
  refine ⟨summable_mul_bdd hw (B := R ^ 3) fun x => ?_, ?_⟩
  · rw [abs_of_nonneg (heatDensity_bounds hR _).1]
    exact (heatDensity_bounds hR _).2
  · exact atoms_trace (measurable_heatDensity R) (fun z => (heatDensity_bounds hR z).1) (fun z => (heatDensity_bounds hR z).2) hw fun (x : PinnedFamily Site (l + 2)) j =>
      scaledSite R (x.1 j)

/-- The weights of the contact before the summation. -/
private def contactWeight (R : ℝ) (w : (Fin (m + 1 + 1 + 1) → Site) → ℝ) (x : Fin (m + 1) → Site) (p : Site × Site) : ℝ :=
  R ^ 3 * smoothingKernel R (p.1 - p.2) * w (Fin.snoc (α := fun _ => Site) (Fin.snoc (α := fun _ => Site) x p.1) p.2)

private theorem contactWeight_add (R : ℝ) {w : (Fin (m + 1 + 1 + 1) → Site) → ℝ} (hw : IsShapeWeight w) (c : Site) (x : Fin (m + 1) → Site) (p : Site × Site) :
    contactWeight R w (fun i => x i + c) ((Equiv.addRight c).prodCongr (Equiv.addRight c) p) = contactWeight R w x p := by
  simp only [contactWeight, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_addRight, snoc_add, hw.1, add_sub_add_right_eq_sub]

private theorem contactWeight_equiv (R : ℝ) (w : (Fin (m + 1 + 1 + 1) → Site) → ℝ) (y : PinnedFamily Site (m + 1 + 1 + 1)) :
    w y.1 * (R ^ 3 * smoothingKernel R (y.1 (Fin.last _).castSucc - y.1 (Fin.last _))) = contactWeight R w (contactEquiv y).1.1 (contactEquiv y).2 := by
  have h : Fin.snoc (α := fun _ => Site) (Fin.snoc (α := fun _ => Site) (contactEquiv y).1.1 (contactEquiv y).2.1) (contactEquiv y).2.2 = y.1 :=
    congrArg Subtype.val (contactEquiv.symm_apply_apply y)
  rw [contactWeight, h, mul_comm]
  rfl

private theorem trace_eq {R : ℝ} (hR : 0 < R) {w : (Fin (m + 1 + 1 + 1) → Site) → ℝ} (hw : IsShapeWeight w) :
    (Summable fun y : PinnedFamily Site (m + 1 + 1 + 1) => |w y.1 * (R ^ 3 * smoothingKernel R (y.1 (Fin.last _).castSucc - y.1 (Fin.last _)))|) ∧
      signedConfigTrace (latticeHeatDensity R) (m := m + 1) (latticeMeasure R w) =
        atoms (fun y : PinnedFamily Site (m + 1 + 1 + 1) => w y.1 * (R ^ 3 * smoothingKernel R (y.1 (Fin.last _).castSucc - y.1 (Fin.last _)))) fun y j =>
          scaledSite R (y.1 j.castSucc.castSucc) := trace_latticeMeasure (l := m + 1) hR hw.2

public theorem contact_operation {R : ℝ} (hR : 0 < R) (w : (Fin (m + 1 + 1 + 1) → Site) → ℝ) (hw : IsShapeWeight w) :
    IsShapeWeight (contactShape R fun x : Option (Option (Fin (m + 1))) → Site => w (Fin.snoc (α := fun _ => Site) (listAttached fun o => x (some o)) (x none))) ∧
      latticeMeasure R (contactShape R fun x : Option (Option (Fin (m + 1))) → Site => w (Fin.snoc (α := fun _ => Site) (listAttached fun o => x (some o)) (x none))) =
        signedConfigTrace (latticeHeatDensity R) (m := m + 1) (latticeMeasure R w) := by
  obtain ⟨hs, h1⟩ := trace_eq hR hw
  have h2 : (contactShape R fun x : Option (Option (Fin (m + 1))) → Site => w (Fin.snoc (α := fun _ => Site) (listAttached fun o => x (some o)) (x none))) =
      fun x => ∑' p, contactWeight R w x p := rfl
  rw [h1, h2]
  exact operation_eq R (contactWeight R w) (fun c => ⟨_, contactWeight_add R hw c⟩) hs _ contactEquiv (contactWeight_equiv R w) fun k => rfl

end Phi44Eps.Proofs.LatticeOps
