module

public import SigmaModel.Proofs.Step.LowExpansion.CarryRead

/-! The normal term and the support of the plaquette rows (L2040–L2048). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical ExpCentreMean FarPrediction ObsFold

variable {n : ℕ} {X₀ : StepData} {Y : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n

variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
local notation "Q" => StepOn.quad (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B
  (StepState.q (StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z)) V

variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)
  (o : Lattice)
  (ho : wide X₀.g Periods.plane X₀.M 2 {o} ⊆ Periods.plane.ball X₀.M' Y)
local notation "centre" => StepGrid.blockPlace X₀.g o

/-- The explicit distance form of Exp/Region/Plaquettes.lean's isoN_close. -/
theorem isoN_within_explicit {G G' : Type} [AddCommGroup G] [AddCommGroup G']
    (A : StepOn ℝ n G G') (hc : A.T.IsCoarse A.g A.T')
    {r : RowOf G' ⊕ G'} {f : RowOf G'} (hn : A.ker.isoN r f ≠ 0) :
    PlaceWithin A.T (cutRange A.M) (ExpRegion.nPos A r)
      (A.g.coarsePlace (A.T'.lift f.2.1,f.2.2)) := by
  classical
  obtain ⟨⟨j,z,i⟩,hz,hk⟩ := fold_nonzero hn
  change (j,A.T'.proj z,i) = f at hz
  have hd : placeDist (ExpRegion.nPos A r) (A.g.coarsePlace (z,i)) ≤ cutRange A.M := by
    cases r <;> by_contra hn <;> exact hk (ite_eq_right hn)
  rw [← hz]
  exact coarse_lift_within hc (PlaceWithin.of_plane hd)

include D h ho in
theorem endpoint_normal_row
    (r : (Fin 2 × (X).T'.bondsIn B) ⊕ (X).T'.plaquettesIn B)
    (hr : PlaceWithin (X).T ((X).M/20 : ℝ) centre
      (ExpRegion.nPos X (Sum.map (Prod.map id Subtype.val) Subtype.val r))) :
    pathApply (I).ops.isoN (FormalInput.pathDual I (readLegs X₀ Y V (B := B) Z))
      (Sum.map (Prod.map id Subtype.val) Subtype.val r) X₀.eps = (Q).Nζ r := by
  let a : RowOf Lattice ⊕ Lattice := Sum.map (Prod.map id Subtype.val) Subtype.val r
  let F := (X).T'.bondsIn B
  let S := (Finset.univ : Finset (Fin 2)) ×ˢ F
  have D' := sample_readout Z D h o ho (st).q
  have hnear (u : RowOf Lattice) (hu : (X).ker.isoN a u ≠ 0) :
      PlaceWithin (X).T ((X).M/16 : ℝ) centre
        ((X).g.coarsePlace ((X).T'.lift u.2.1,u.2.2)) :=
    (hr.trans (isoN_within_explicit X D'.coarse hu)).mono (by linarith [cutRange_le X])
  have hm (u : RowOf Lattice) (hu : (X).ker.isoN a u ≠ 0) : u.2 ∈ F :=
    coarse_edge_of_close X _ o D'.lawful D'.coarse D'.region
        (by linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
      ((hnear u hu).mono (by linarith [Nat.cast_nonneg (α := ℝ) (X).M]))
  have hk : (I).ops.isoN = (X).ker.isoN := by
    rw [short_ops_eq,plane_ker_eq]
    rfl
  unfold pathApply EnergyData.Nζ
  rw [hk,tsum_eq_sum (s := S)]
  · rw [Finset.sum_product,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_attach F]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : (X).ker.isoN a (i,f) = 0
    · change (X).ker.isoN a (i,f) • _ = (X).ker.isoN a (i,f) • _
      simp [hf]
    · change (X).ker.isoN a (i,f) • _ = (X).ker.isoN a (i,f) • _
      rw [endpoint_dual_row Z D h o ho (i,f) (hnear (i,f) hf)]
  · intro u hu
    have hz : (X).ker.isoN a u = 0 := by
      by_contra hn
      exact hu (Finset.mem_product.mpr ⟨Finset.mem_univ _,hm u hn⟩)
    simp [a,hz]

include D h ho in
theorem endpoint_normal
    (r : (Fin 2 × (X).T'.bondsIn B) ⊕ (X).T'.plaquettesIn B)
    (hr : PlaceWithin (X).T ((X).M/20 : ℝ) centre
      (ExpRegion.nPos X (Sum.map (Prod.map id Subtype.val) Subtype.val r))) :
    (Q).N r = FormalInput.pathNormal I (readLegs X₀ Y V (B := B) Z)
      (Sum.map (Prod.map id Subtype.val) Subtype.val r) X₀.eps := by
  rw [EnergyData.N,FormalInput.pathNormal,endpoint_normal_row Z D h o ho r hr,
    real_inner_self_eq_norm_sq]
  ring

end SigmaModel.LowExpansionAux
