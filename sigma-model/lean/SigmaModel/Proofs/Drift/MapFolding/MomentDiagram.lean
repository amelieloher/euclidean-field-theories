module

public import SigmaModel.Proofs.Drift.MapFolding.FixedMomentShapes
public import SigmaModel.Proofs.Drift.MapFolding.MomentEdges

/-!
# The normalized diagrams of a single Gaussian moment

L2435. At a fixed pairing and assignment of the outer directions,
noise and prediction entries fold over the common displacement indices.
-/

public section

open Finset
open SigmaModel.Bg

namespace SigmaModel.DriftMapFold

@[expose] def momentMask {d n m : ℕ} (s : MomentShape n m)
    (J : Fin n → DriftVertexSlot d) : Prop :=
  (∀ j ∈ s.1.val, (J j).isLeft) ∧ (univ \ s.1.val).card = m

@[expose] def momentNoiseLeft {d n m : ℕ} (s : MomentShape n m)
    (J : Fin n → DriftVertexSlot d) (b : s.2.1.val.parts) : DiagramEndpoint :=
  slotEndpoint false (J (pairingLeft s.2.1.val b))

@[expose] def momentNoiseRight {d n m : ℕ} (s : MomentShape n m)
    (J : Fin n → DriftVertexSlot d) (b : s.2.1.val.parts) : DiagramEndpoint :=
  slotEndpoint false (J (pairingRight s.2.1.val b))

@[expose] noncomputable def momentExternal {d n m : ℕ} (s : MomentShape n m)
    (J : Fin n → DriftVertexSlot d) (w : Fin m → Amb d) (i : Fin m) :
    DiagramExternalEndpoint :=
  slotExternal false (J (s.2.2 i).val) (w i)

open Classical in
@[expose] noncomputable def momentSpinWeight {d n m : ℕ} (s : MomentShape n m)
    (J : Fin n → DriftVertexSlot d) : ℝ :=
  if momentMask s J then ∏ b : s.2.1.val.parts,
    if slotCoordinate (J (pairingLeft s.2.1.val b)) =
        slotCoordinate (J (pairingRight s.2.1.val b)) then 1 else 0
  else 0

theorem moment_orientation {d n m : ℕ} (s : MomentShape n m)
    (J : Fin n → DriftVertexSlot d) (b : s.2.1.val.parts) :
    (momentNoiseLeft s J b).second = true → (momentNoiseRight s J b).second = true := by
  simp [momentNoiseLeft, momentNoiseRight, slotEndpoint]

open Classical in
theorem moment_spin_weight_bound {d n m : ℕ} (s : MomentShape n m)
    (J : Fin n → DriftVertexSlot d) : |momentSpinWeight s J| ≤ 1 := by
  classical
  unfold momentSpinWeight
  split_ifs with h
  · rw [abs_of_nonneg (prod_nonneg fun b _ => by split <;> norm_num)]
    exact prod_le_one₀ (fun _ _ => by split <;> norm_num) (fun _ _ => by split <;> norm_num)
  · simp

open Classical in
theorem moment_shape_product {d n m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [AddCommGroup X] [AddCommGroup Y]
    (g : StepGrid) (P : Periods X) (Q : Periods Y) (C : X → X → ℝ) (K : X → Y → ℝ)
    (s : MomentShape n m) (J : Fin n → DriftVertexSlot d)
    (a : Y) (I : Fin m → Y) (w : Fin m → Amb d) (fallback : X × Fin d) :
    let A : ActionMonomial d X Y := ⟨n, projectedSlot g P Q a ∘ J, 1⟩
    let S : Matrix (X × Fin d) (X × Fin d) ℝ :=
      fun x y => if x.2 = y.2 then C x.1 y.1 else 0
    (if s.1.val ⊆ A.noiseSlots ∧ (univ \ s.1.val).card = m then
      (∏ b : s.2.1.val.parts,
        S (A.noiseCoord fallback (pairingLeft s.2.1.val b))
          (A.noiseCoord fallback (pairingRight s.2.1.val b))) *
          ∏ i, A.meanSlot K (s.2.2 i).val (Pi.single (I i) (w i))
      else 0) =
      momentSpinWeight s J *
        ((∏ b : s.2.1.val.parts, finiteCovarianceEdge g P Q C a 0
          (momentNoiseLeft s J b) (momentNoiseRight s J b)) *
          ∏ i, finiteExternalEdge g P Q K a 0 (I i) (momentExternal s J w i)) := by
  classical
  intro A S
  have ha : diagramVertexPosition false a (0 : Y) = a := by simp [diagramVertexPosition]
  have hn (j : Fin n) : j ∈ A.noiseSlots ↔ (J j).isLeft := by
    cases hj : J j <;> simp [A, ActionMonomial.noiseSlots, projectedSlot, Function.comp_apply, hj]
  have hm : s.1.val ⊆ A.noiseSlots ∧ (univ \ s.1.val).card = m ↔ momentMask s J := by
    unfold momentMask
    exact and_congr (forall₂_congr fun j _ => hn j) Iff.rfl
  by_cases h : momentMask s J
  · rw [ite_eq_left (hm.mpr h), momentSpinWeight, ite_eq_left h]
    have hnoise (b : s.2.1.val.parts) :
        S (A.noiseCoord fallback (pairingLeft s.2.1.val b))
            (A.noiseCoord fallback (pairingRight s.2.1.val b)) =
          (if slotCoordinate (J (pairingLeft s.2.1.val b)) =
            slotCoordinate (J (pairingRight s.2.1.val b)) then 1 else 0) *
          finiteCovarianceEdge g P Q C a 0 (momentNoiseLeft s J b) (momentNoiseRight s J b) := by
      have hs := s.2.1.val.subset b.property
      have hn := s.2.1.val.nonempty_of_mem_parts b.property
      have h₁ : (J (pairingLeft s.2.1.val b)).isLeft :=
        h.1 _ (hs (min'_mem b.val hn))
      have h₂ : (J (pairingRight s.2.1.val b)).isLeft :=
        h.1 _ (hs (max'_mem b.val hn))
      have h' := projected_noise_edge g P Q C a 0 false J _ _ h₁ h₂ fallback
      dsimp only at h'
      rw [ha] at h'
      exact h'
    have he (i : Fin m) : A.meanSlot K (s.2.2 i).val (Pi.single (I i) (w i)) =
        finiteExternalEdge g P Q K a 0 (I i) (momentExternal s J w i) :=
      by
        have h' := projected_mean_edge g P Q K a 0 false J (s.2.2 i).val (I i) (w i)
        dsimp only at h'
        rw [ha] at h'
        exact h'
    simp_rw [hnoise, he]
    rw [prod_mul_distrib, mul_assoc]
  · rw [ite_eq_right (mt hm.mp h), momentSpinWeight, ite_eq_right h, zero_mul]

end SigmaModel.DriftMapFold

