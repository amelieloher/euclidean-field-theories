module

public import SigmaModel.Proofs.Drift.MapFolding.AnchoredEdges
public import SigmaModel.Proofs.Drift.MapFolding.DiagramLocations
public import SigmaModel.Proofs.Drift.MapFolding.EvaluatedDiagram

/-!
# Normalization of a fixed Wick diagram at L2435

Each fine edge is expressed using its two within-block offsets and one
coarse displacement. A deterministic coarse endpoint gives a point mass.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapFold

/-- An edge endpoint labelled by its vertex owner and lattice offset. -/
structure DiagramEndpoint where
  offset : Lattice
  second : Bool

/-- An outer endpoint may be a fine prediction slot or a coarse slot. -/
structure DiagramExternalEndpoint extends DiagramEndpoint where
  fine : Bool
  weight : ℝ

@[expose] def DiagramEndpoint.blockLocation (g : StepGrid) (u : DiagramEndpoint) :
    SlotLocation Lattice :=
  ⟨g.index u.offset, u.second⟩

@[expose] def DiagramExternalEndpoint.blockLocation
    (g : StepGrid) (u : DiagramExternalEndpoint) : SlotLocation Lattice :=
  ⟨if u.fine then g.index u.offset else u.offset, u.second⟩

@[expose] noncomputable def diagramVertexPosition {Y : Type} [AddCommGroup Y]
    (second : Bool) (a t : Y) : Y :=
  a + if second then t else 0

@[expose] noncomputable def finiteCovarianceEdge {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (g : StepGrid) (P : Periods X) (Q : Periods Y) (C : X → X → ℝ)
    (a t : Y) (u v : DiagramEndpoint) : ℝ :=
  C (P.proj (g.mat *ᵥ Q.lift (diagramVertexPosition u.second a t) + u.offset))
    (P.proj (g.mat *ᵥ Q.lift (diagramVertexPosition v.second a t) + v.offset))

@[expose] noncomputable def finiteExternalEdge {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [DecidableEq Y] (g : StepGrid) (P : Periods X) (Q : Periods Y) (K : X → Y → ℝ)
    (a t y : Y) (u : DiagramExternalEndpoint) : ℝ :=
  (if u.fine then K (P.proj (g.mat *ᵥ Q.lift (diagramVertexPosition u.second a t) + u.offset)) y
    else if y = diagramVertexPosition u.second a t + Q.proj u.offset then 1 else 0) * u.weight

@[expose] noncomputable def planeCovarianceEdge {g : StepGrid} (hg : g.IsLawful)
    (C : Lattice → Lattice → ℝ) (u v : DiagramEndpoint) (z : Lattice) : ℝ :=
  C (slotBlockOffset hg u.offset) (g.mat *ᵥ z + slotBlockOffset hg v.offset)

@[expose] noncomputable def planeExternalEdge {g : StepGrid} (hg : g.IsLawful)
    (K : Lattice → Lattice → ℝ) (u : DiagramExternalEndpoint) (z : Lattice) : ℝ :=
  (if u.fine then K (slotBlockOffset hg u.offset) z else if z = 0 then 1 else 0) * u.weight

theorem normalize_covariance_edge {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} {P : Periods X} {Q : Periods Y} (hg : g.IsLawful)
    (hPQ : P.IsCoarse g Q) (C : Lattice → Lattice → ℝ)
    (hC : ∀ a x z, C (g.mat *ᵥ a + x) (g.mat *ᵥ a + z) = C x z)
    (a t : Y) (u v : DiagramEndpoint) :
    let r (q : DiagramEndpoint) := SlotLocation.atPosition
      ⟨Q.proj (q.blockLocation g).offset, q.second⟩ a t
    finiteCovarianceEdge g P Q (foldKernel P.lift P.proj C) a t u v =
      ∑' z : {z : Lattice // Q.proj z = r v - r u}, planeCovarianceEdge hg C u v z := by
  intro r
  exact anchored_covariance_fold hg hPQ C hC (diagramVertexPosition u.second a t)
    (diagramVertexPosition v.second a t) u.offset v.offset

theorem normalize_outer_edge {X Y : Type}
    [AddCommGroup X] [AddCommGroup Y] [DecidableEq Y]
    {g : StepGrid} {P : Periods X} {Q : Periods Y} (hg : g.IsLawful)
    (hPQ : P.IsCoarse g Q) (K : Lattice → Lattice → ℝ)
    (hK : ∀ a x z, K (g.mat *ᵥ a + x) (a + z) = K x z)
    (a t y : Y) (u : DiagramExternalEndpoint) :
    let r := SlotLocation.atPosition ⟨Q.proj (u.blockLocation g).offset, u.second⟩ a t
    finiteExternalEdge g P Q (foldKernel P.lift Q.proj K) a t y u =
      ∑' z : {z : Lattice // Q.proj z = y - r}, planeExternalEdge hg K u z := by
  intro r
  simp only [finiteExternalEdge, planeExternalEdge, tsum_mul_right]
  congr 1
  cases h : u.fine
  · simp only [Bool.false_eq_true, ite_false]
    rw [point_mass_fold Q]
    have hr : r = diagramVertexPosition u.second a t + Q.proj u.offset := by
      simp [r, DiagramExternalEndpoint.blockLocation, SlotLocation.atPosition,
        h, diagramVertexPosition]
    rw [hr, sub_eq_zero]
    split_ifs <;> rfl
  · simp only [ite_true]
    have hr : r = diagramVertexPosition u.second a t + Q.proj (g.index u.offset) := by
      simp [r, DiagramExternalEndpoint.blockLocation, SlotLocation.atPosition,
        h, diagramVertexPosition]
    rw [hr]
    exact anchored_prediction_fold hg hPQ K hK (diagramVertexPosition u.second a t) y u.offset

open Classical in
/-- The same rooted lift series applies to every product of selected Wick
covariances and outer edges. -/
theorem torus_normalized_diagram {X Y J E : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype Y] [DecidableEq Y] [Fintype J] [Fintype E]
    {g : StepGrid} {P : Periods X} {Q : Periods Y} (hg : g.IsLawful)
    (hPQ : P.IsCoarse g Q) (C K : Lattice → Lattice → ℝ)
    (hC : ∀ a x z, C (g.mat *ᵥ a + x) (g.mat *ᵥ a + z) = C x z)
    (hK : ∀ a x z, K (g.mat *ᵥ a + x) (a + z) = K x z)
    (u v : J → DiagramEndpoint) (e : E → DiagramExternalEndpoint)
    (h : ∀ j, (u j).second = true → (v j).second = true)
    (hC₁ : ∀ j, Summable fun z => |planeCovarianceEdge hg C (u j) (v j) z|)
    (hK₁ : ∀ i, Summable fun z => |planeExternalEdge hg K (e i) z|)
    (join : Option J) (I : E → Y) :
    let D := slotDiagramOffsets (fun j => (u j).blockLocation g)
      (fun j => (v j).blockLocation g) (fun i => (e i).blockLocation g)
    let f (z : (J → Lattice) × (E → Lattice)) :=
      (∏ j, planeCovarianceEdge hg C (u j) (v j) (z.1 j)) *
        ∏ i, planeExternalEdge hg K (e i) (z.2 i)
    D.torusDiagramSum Q join I f =
      ∑ a : Y, ∑ t : Y, if join = none → t = 0 then
        (∏ j, finiteCovarianceEdge g P Q (foldKernel P.lift P.proj C) a t (u j) (v j)) *
          ∏ i, finiteExternalEdge g P Q (foldKernel P.lift Q.proj K) a t (I i) (e i)
      else 0 := by
  classical
  intro D f
  rw [D.torus_eq_folded_edge_product Q join I
    (fun j => planeCovarianceEdge hg C (u j) (v j))
    (fun i => planeExternalEdge hg K (e i)) hC₁ hK₁]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : join = none → t = 0
  · rw [ite_eq_left ht, ite_eq_left ht]
    have hh : ((D.map Q.proj).displacements a t I) =
        (fun j =>
          SlotLocation.atPosition ⟨Q.proj ((v j).blockLocation g).offset, (v j).second⟩ a t -
            SlotLocation.atPosition ⟨Q.proj ((u j).blockLocation g).offset, (u j).second⟩ a t,
          fun i => I i -
            SlotLocation.atPosition ⟨Q.proj ((e i).blockLocation g).offset, (e i).second⟩ a t) :=
      slotDiagramOffsets_project Q _ _ _ h a t I
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      have he := congrFun (congrArg Prod.fst hh) j
      rw [he]
      exact (normalize_covariance_edge hg hPQ C hC a t (u j) (v j)).symm
    · refine Finset.prod_congr rfl fun i _ => ?_
      have he := congrFun (congrArg Prod.snd hh) i
      rw [he]
      exact (normalize_outer_edge hg hPQ K hK a t (I i) (e i)).symm
  · rw [ite_eq_right ht, ite_eq_right ht]

/-- The fixed closure offsets cost at most the endpoint lengths. The small
number of endpoints makes this loss uniform across the Wick pairings. -/
theorem slot_diagram_offset_bound {J E : Type} [Fintype J] [Fintype E]
    (g : StepGrid) (u v : J → DiagramEndpoint) (e : E → DiagramExternalEndpoint)
    {R : ℝ} (hu : ∀ j, euclNorm ((u j).blockLocation g).offset ≤ R)
    (hv : ∀ j, euclNorm ((v j).blockLocation g).offset ≤ R)
    (he : ∀ i, euclNorm ((e i).blockLocation g).offset ≤ R) :
    let D := slotDiagramOffsets (fun j => (u j).blockLocation g)
      (fun j => (v j).blockLocation g) (fun i => (e i).blockLocation g)
    (∑ j, euclNorm (D.noise j)) + ∑ i, euclNorm (D.outer i) ≤
      (2 * (Fintype.card J : ℝ) + (Fintype.card E : ℝ)) * R := by
  intro D
  have hnoise (j : J) : euclNorm (D.noise j) ≤ 2 * R := by
    change euclNorm (((v j).blockLocation g).offset - ((u j).blockLocation g).offset) ≤ _
    rw [sub_eq_add_neg]
    refine (ObsTorus.euclNorm_add_le _ _).trans ?_
    rw [ObsTorus.euclNorm_neg]
    linarith only [hu j, hv j]
  calc
    _ ≤ (∑ _ : J, 2 * R) + ∑ _ : E, R :=
      add_le_add (Finset.sum_le_sum fun j _ => hnoise j)
        (Finset.sum_le_sum fun i _ => he i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end SigmaModel.DriftMapFold

