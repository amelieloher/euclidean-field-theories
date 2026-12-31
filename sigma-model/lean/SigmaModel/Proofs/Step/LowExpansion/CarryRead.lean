module

public import SigmaModel.Proofs.Step.LowExpansion.BlockRead
public import SigmaModel.Proofs.Exp.Region.Plaquettes

/-! Readout of the two isometric kernel terms in the quadratic energy (L2040–L2048). -/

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

include D h ho in
/-- The row of the first coupling kernel at a regional row. -/
theorem endpoint_carry (r : (Fin 2 × (X).edges B) ⊕ B)
    (hr : PlaceWithin (X).T ((X).M/20 : ℝ) centre
      (affinePlace X (Sum.map (Prod.map id Subtype.val) Subtype.val r))) :
    FormalInput.pathCarry I (readLegs X₀ Y V (B := B) Z) (Sum.map
        (Prod.map id Subtype.val) Subtype.val r) X₀.eps =
      (Q).zw r := by
  let a : RowOf Lattice ⊕ Lattice := Sum.map (Prod.map id Subtype.val) Subtype.val r
  let F := (X).T'.bondsIn B
  let S := (Finset.univ : Finset (Fin 2)) ×ˢ F
  have D' := sample_readout Z D h o ho (st).q
  have hnear (u : RowOf Lattice) (hu : (X).ker.isoM a u ≠ 0) :
      PlaceWithin (X).T ((X).M/16 : ℝ) centre
        ((X).g.coarsePlace ((X).T'.lift u.2.1,u.2.2)) :=
    (hr.trans (isoM_within_explicit X D'.coarse hu)).mono
      (by linarith [cutRange_le X])
  have hm (u : RowOf Lattice) (hu : (X).ker.isoM a u ≠ 0) : u.2 ∈ F :=
    coarse_edge_of_close X _ o D'.lawful D'.coarse D'.region
        (by linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
      ((hnear u hu).mono (by linarith [Nat.cast_nonneg (α := ℝ) (X).M]))
  have hk : (I).ops.isoM = (X).ker.isoM := by
    rw [short_ops_eq,plane_ker_eq]
    rfl
  unfold FormalInput.pathCarry pathApply EnergyData.zw
  rw [hk,tsum_eq_sum (s := S)]
  · rw [Finset.sum_product,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_attach F]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : (X).ker.isoM a (i,f) = 0
    · change (X).ker.isoM a (i,f) • _ = (X).ker.isoM a (i,f) • _
      simp [hf]
    · change (X).ker.isoM a (i,f) • _ = (X).ker.isoM a (i,f) • _
      rw [endpoint_dual_row Z D h o ho (i,f) (hnear (i,f) hf)]
  · intro u hu
    have hz : (X).ker.isoM a u = 0 := by
      by_contra hn
      exact hu (Finset.mem_product.mpr ⟨Finset.mem_univ _,hm u hn⟩)
    simp [a,hz]

include D h ho in
theorem endpoint_physical (r : (Fin 2 × (X).edges B) ⊕ B)
    (hr : PlaceWithin (X).T ((X).M/20 : ℝ) centre
      (affinePlace X (Sum.map (Prod.map id Subtype.val) Subtype.val r))) :
    (X).phys B (st).q V (Sum.map (Prod.map id Subtype.val) Subtype.val r) =
      FormalInput.pathPhysical I (readLegs X₀ Y V (B := B) Z) (Sum.map
          (Prod.map id Subtype.val) Subtype.val r) X₀.eps := by
  have hcarry := endpoint_carry Z D h o ho r hr
  cases r with
  | inl r =>
    rcases r with ⟨i,e⟩
    have hcarry' : FormalInput.pathCarry I (readLegs X₀ Y V (B := B) Z)
        (.inl (i,e.val)) X₀.eps = (Q).zw (.inl (i,e)) := hcarry
    have hr' : PlaceWithin (X).T ((X).M/20 : ℝ) centre ((X).T.bondPlace e) := hr
    unfold StepOn.phys FormalInput.pathPhysical FormalInput.pathPhysicalAt
    simp only [Sum.map_inl,Prod.map_apply,id_eq,e.property,dite_true,Pi.sub_apply,Sum.elim_inl]
    rw [hcarry',endpoint_fine_row Z D h o ho (i,e) hr']
  | inr a =>
    have hcarry' : FormalInput.pathCarry I (readLegs X₀ Y V (B := B) Z)
        (.inr a.val) X₀.eps = (Q).zw (.inr a) := hcarry
    have D' := sample_readout Z D h o ho (st).q
    have hnear : (a : Lattice) ∈ wide (X).g (X).T' (X).M (1/2:ℝ) {o} := by
      apply (Tools.wide_mem_iff D'.lawful D'.coarse (X).M _ _ _).mpr
      refine ⟨o,Finset.mem_singleton_self _,?_⟩
      exact hr.dist_le.trans (by linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])
    have hW := (IntegralBase.wide_chain (X).g (X).T' (X).M
      (a := (1/2:ℝ)) (b := 1) (c := 2) (by
        have hs : (0:ℝ) < (X).g.side := by exact_mod_cast D'.lawful.side_pos
        change (1/2:ℝ)*X₀.M/X₀.g.side+3+(1*X₀.M/X₀.g.side+3) ≤
          2*X₀.M/X₀.g.side+3
        have hs' : (0:ℝ) < X₀.g.side := hs
        field_simp
        nlinarith only [D.scale]) hnear).trans ho
    unfold StepOn.phys FormalInput.pathPhysical FormalInput.pathPhysicalAt
    simp only [Sum.map_inr,a.property,dite_true,Pi.sub_apply,Sum.elim_inr]
    rw [hcarry',endpoint_obs Z D h a a.property hW]

end SigmaModel.LowExpansionAux
