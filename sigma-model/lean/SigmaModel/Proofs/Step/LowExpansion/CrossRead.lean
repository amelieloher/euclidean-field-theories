module

public import SigmaModel.Proofs.Step.LowExpansion.AdjointRead

/-! The cross term on the quadratic branch and the first part of the defect (L2040–L2048). -/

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
local notation "centre" => X₀.g.blockPlace o

include D h ho in
theorem endpoint_preCarry (r : (Fin 2 × (X).edges B) ⊕ B)
    (hr : PlaceWithin (X).T ((X).M/20 : ℝ) centre
      (affinePlace X (Sum.map (Prod.map id Subtype.val) Subtype.val r))) :
    (Sum.elim (pathApply (I).rows (FormalInput.pathFineSpin I (readLegs X₀ Y V (B := B) Z)))
      (fun a => pathOut (readLegs X₀ Y V (B := B) Z) a - FormalInput.pathBlockDir I
          (readLegs X₀ Y V (B := B) Z) a)
      (Sum.map (Prod.map id Subtype.val) Subtype.val r)) X₀.eps =
      r.elim (Q).X (Q).obs := by
  cases r with
  | inl r => exact endpoint_fine_row Z D h o ho r hr
  | inr a =>
    have D' := sample_readout Z D h o ho (st).q
    have hn : (a : Lattice) ∈ wide (X).g (X).T' (X).M (1/2:ℝ) {o} := by
      apply (Tools.wide_mem_iff D'.lawful D'.coarse (X).M _ _ _).mpr
      exact ⟨o,Finset.mem_singleton_self _,hr.dist_le.trans
          (by linarith [D.stepScale,Nat.cast_nonneg (α := ℝ) (X).g.side])⟩
    have hW := (IntegralBase.wide_chain (X).g (X).T' (X).M
      (a := (1/2:ℝ)) (b := 1) (c := 2) (by
        have hs : (0:ℝ) < (X).g.side := by exact_mod_cast D'.lawful.side_pos
        change (1/2:ℝ)*X₀.M/X₀.g.side+3+(1*X₀.M/X₀.g.side+3) ≤
          2*X₀.M/X₀.g.side+3
        have hs' : (0:ℝ) < X₀.g.side := hs
        field_simp
        nlinarith only [D.scale]) hn).trans ho
    exact (endpoint_obs Z D h a a.property hW).symm

include D h ho in
theorem endpoint_cross (f : (X).T'.bondsIn B)
    (hf : PlaceWithin (X).T ((X).M/40 : ℝ) centre
      ((X).g.coarsePlace ((X).T'.lift f.1.1,f.1.2))) :
    (Q).U f = ∑ i : Fin 2, FormalInput.pathCross I (readLegs X₀ Y V (B := B) Z) (i,f) X₀.eps := by
  unfold EnergyData.U
  apply Finset.sum_congr rfl
  intro i _
  have hf' := hf.mono (show ((X).M:ℝ)/40 ≤ (X).M/16 by
    linarith [Nat.cast_nonneg (α := ℝ) (X).M])
  have hd := endpoint_dual_row Z D h o ho (i,f) hf'
  have hx : (Q).X' (i,f) = (Q).ζ (i,f) := by
    unfold EnergyData.ζ EnergyData.X' EnergyData.Long
    simp only [StepOn.quad,StepOn.energyIn,Bool.false_eq_true,false_and,ite_false,one_smul]
    split_ifs <;> rfl
  have hm := endpoint_adjM Z D h o ho (i,f) hf
    (fun r => (Sum.elim (pathApply (I).rows (FormalInput.pathFineSpin I
        (readLegs X₀ Y V (B := B) Z)))
      (fun a => pathOut (readLegs X₀ Y V (B := B) Z) a - FormalInput.pathBlockDir I
          (readLegs X₀ Y V (B := B) Z) a) r) X₀.eps)
    (fun r => r.elim (Q).X (Q).obs) (endpoint_preCarry Z D h o ho)
  rw [FormalInput.pathCross,hd,hx]
  change inner ℝ _ _ = inner ℝ _ (act _ _ _ - _)
  rw [hm, Fintype.sum_sum_type]
  rfl

include D h ho in
theorem endpoint_adj_carry (f : RowOf Lattice)
    (hf : PlaceWithin (X).T ((X).M/40 : ℝ) centre
      ((X).g.coarsePlace ((X).T'.lift f.2.1,f.2.2))) :
    pathApply (kerT (I).ops.isoM) (FormalInput.pathCarry I (readLegs X₀ Y V (B := B) Z)) f X₀.eps =
      ∑ r : (Fin 2 × (X).edges B) ⊕ B,
        (X).ker.isoM (Sum.map (Prod.map id Subtype.val) Subtype.val r) f • (Q).zw r :=
  endpoint_adjM Z D h o ho f hf (fun r => FormalInput.pathCarry I
      (readLegs X₀ Y V (B := B) Z) r X₀.eps)
    (Q).zw (endpoint_carry Z D h o ho)

end SigmaModel.LowExpansionAux
