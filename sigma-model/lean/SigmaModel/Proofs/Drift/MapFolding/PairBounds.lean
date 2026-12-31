module

public import SigmaModel.Proofs.Drift.MapFolding.PairFamilyFormula
public import SigmaModel.Proofs.Drift.MapFolding.VertexMajorants
public import SigmaModel.Proofs.Drift.MapFolding.BoundedProducts
public import SigmaModel.Proofs.Drift.MapFolding.FamilyAbsolute
public import SigmaModel.Proofs.Drift.MapFolding.TensorFoldEstimate
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Connected pair coefficients and the sextic trees

L2435–L2438. The two independent families of anchored coefficients
give a product majorant. A sextic centered diagram has a unique join.
-/

public section

open Finset
open scoped ENNReal

namespace SigmaModel.DriftMapFold

private theorem pair_labels_disjoint (n l : ℕ) :
    Disjoint (pairLeftLabels n l) (pairRightLabels n l) := by
  refine disjoint_left.mpr fun j hj₁ hj₂ => ?_
  obtain ⟨a, _, rfl⟩ := mem_map.mp hj₁
  obtain ⟨b, _, h⟩ := mem_map.mp hj₂
  change Sum.inr b = Sum.inl a at h
  cases h

private theorem pair_parts_count {n l m : ℕ} (s : ConnectedShape n l m) :
    n + l = ((pairLeftLabels n l \ s.1.val) ∪
      (pairRightLabels n l \ s.2.1.val)).card + 2 * s.2.2.1.val.parts.card := by
  have h := pairing_count_two (pair_labels_disjoint n l)
    (mem_powerset.mp s.1.property) (mem_powerset.mp s.2.1.property) s.2.2.1.property.1
  simpa only [pairLeftLabels, pairRightLabels, card_map, card_univ, Fintype.card_fin] using h

open Classical in
theorem pair_shape_weight_bound {d n l m : ℕ} (hn : n + l ≤ 8) (hm : m ≤ 6)
    {g : StepGrid} (hg : g.IsLawful) {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (s : ConnectedShape n l m) (b : (Fin n → DriftVertexSlot d) → ℝ)
    (b' : (Fin l → DriftVertexSlot d) → ℝ)
    (hb : CoarseVertexBound g (128 * c) B b)
    (hb' : CoarseVertexBound g (128 * c) B b') :
    let U := (Fin n → DriftVertexSlot d) × (Fin l → DriftVertexSlot d)
    let D (J : U) := pairOffsets g s J.1 J.2 0
    let W (J : U) := |b J.1 * b' J.2 * pairSpinWeight s J.1 J.2| *
      Real.exp (8 * c * ((∑ j, euclNorm ((D J).noise j)) +
        ∑ i, euclNorm ((D J).outer i)))
    Summable W ∧ (∑' J, W J) ≤ (B * B) * Real.exp (256 * c) := by
  intro U D W
  let V (J : U) := (|b J.1| * coarseVertexWeight g (128 * c) J.1) *
    (|b' J.2| * coarseVertexWeight g (128 * c) J.2)
  have hV : Summable V := hb.1.mul_of_nonneg hb'.1
    (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  have hw (J : U) : W J ≤ Real.exp (256 * c) * V J := by
    let R := (∑ i, euclNorm (coarseSlotOffset g (J.1 i))) +
      ∑ i, euclNorm (coarseSlotOffset g (J.2 i))
    have hR : 0 ≤ R := add_nonneg (sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _)
      (sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _)
    have hslot (i : Fin n ⊕ Fin l) :
        euclNorm (coarseSlotOffset g (pairSlot J.1 J.2 i)) ≤ R := by
      cases i with
      | inl i =>
        exact (single_slot_sum_bound g J.1 i).trans
          (le_add_of_nonneg_right (sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _))
      | inr i =>
        exact (single_slot_sum_bound g J.2 i).trans
          (le_add_of_nonneg_left (sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _))
    have h₁ (j : s.2.2.1.val.parts) :
        euclNorm ((pairNoiseLeft s J.1 J.2 j).blockLocation g).offset ≤ R + 2 :=
      (slot_noise_offset_le hg _ _).trans (add_le_add_left (hslot _) _)
    have h₂ (j : s.2.2.1.val.parts) :
        euclNorm ((pairNoiseRight s J.1 J.2 j).blockLocation g).offset ≤ R + 2 :=
      (slot_noise_offset_le hg _ _).trans (add_le_add_left (hslot _) _)
    have h₃ (i : Fin m) :
        euclNorm ((pairExternal s J.1 J.2 0 i).blockLocation g).offset ≤ R + 2 := by
      unfold pairExternal
      rw [slot_outer_offset_eq]
      exact (hslot _).trans (by linarith)
    have hD := slot_diagram_offset_bound g (pairNoiseLeft s J.1 J.2) (pairNoiseRight s J.1 J.2)
      (pairExternal s J.1 J.2 0) h₁ h₂ h₃
    have hcard := pair_parts_count s
    have hcard' : (2 * (Fintype.card (↥s.2.2.1.val.parts) : ℝ) + m) ≤ 16 := by
      simp only [Fintype.card_coe]
      exact_mod_cast (show 2 * s.2.2.1.val.parts.card + m ≤ 16 by omega)
    simp only [Fintype.card_fin] at hD
    have hD' : (∑ j, euclNorm ((D J).noise j)) + ∑ i, euclNorm ((D J).outer i)
        ≤ 16 * (R + 2) := hD.trans (mul_le_mul_of_nonneg_right hcard' (by linarith))
    have he : Real.exp (8 * c * ((∑ j, euclNorm ((D J).noise j)) +
        ∑ i, euclNorm ((D J).outer i))) ≤
        Real.exp (256 * c) * (coarseVertexWeight g (128 * c) J.1 *
          coarseVertexWeight g (128 * c) J.2) := by
      unfold coarseVertexWeight
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      dsimp only [R] at hD'
      nlinarith only [mul_le_mul_of_nonneg_left hD' (show 0 ≤ 8 * c by positivity)]
    unfold W V
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (|b J.1| * |b' J.2|) * Real.exp (8 * c * ((∑ j, euclNorm ((D J).noise j)) +
          ∑ i, euclNorm ((D J).outer i))) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (pair_spin_weight_bound s J.1 J.2)) (Real.exp_pos _).le
      _ ≤ _ := (mul_le_mul_of_nonneg_left he
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)
  have hs : Summable W := (hV.mul_left _).of_nonneg_of_le
    (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hw
  refine ⟨hs, (hs.tsum_le_tsum hw (hV.mul_left _)).trans ?_⟩
  rw [tsum_mul_left, mul_comm (B * B)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [hV.tsum_prod]
  simp only [V, tsum_mul_left, tsum_mul_right]
  exact mul_le_mul hb.2 hb'.2 (tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    hB

theorem pair_offsets_independent {d n l m : ℕ} (g : StepGrid) (s : ConnectedShape n l m)
    (J : Fin n → DriftVertexSlot d) (J' : Fin l → DriftVertexSlot d) (w : Fin m → Amb d) :
    pairOffsets g s J J' w = pairOffsets g s J J' 0 := rfl

theorem pair_offsets_join {d n l m : ℕ} (g : StepGrid) (s : ConnectedShape n l m)
    (J : Fin n → DriftVertexSlot d) (J' : Fin l → DriftVertexSlot d) (w : Fin m → Amb d) :
    (pairOffsets g s J J' w).crosses (pairJoin s) = true := by
  have h := pairJoin_cross s
  have hleft : (connectedLeft s (pairJoin s)).isLeft = true := by
    cases hi : connectedLeft s (pairJoin s) <;> simp_all
  simp [pairOffsets, slotDiagramOffsets, pairNoiseLeft, pairNoiseRight,
    DiagramEndpoint.blockLocation, slotEndpoint, hleft, h.2]

open Classical in
theorem pair_tree_exact {d n l : ℕ} (hn : n + l ≤ 8) {g : StepGrid}
    (hg : g.IsLawful) (C K : Lattice → Lattice → ℝ)
    (b : (Fin n → DriftVertexSlot d) → ℝ) (b' : (Fin l → DriftVertexSlot d) → ℝ)
    (s : ConnectedShape n l 6) (w : Fin 6 → Amb d)
    (hf : ∀ J J', Summable fun z => |pairLiftWeight hg C K b b' s J J' w z|)
    (s₀ : ℕ) [NeZero s₀] (i₀ : Fin 6) (I : Fin 6 → Site s₀ s₀) :
    let P := Periods.square s₀ s₀
    let U := (Fin n → DriftVertexSlot d) × (Fin l → DriftVertexSlot d)
    (∑' J : U, (pairOffsets g s J.1 J.2 w).torusDiagramSum P (some (pairJoin s)) I
      (pairLiftWeight hg C K b b' s J.1 J.2 w)) =
    ∑' J : U, (pairOffsets g s J.1 J.2 w).planeDiagramSum P (some (pairJoin s)) i₀ I
      (pairLiftWeight hg C K b b' s J.1 J.2 w) := by
  intro P U
  by_cases hm : ((pairLeftLabels n l \ s.1.val) ∪
      (pairRightLabels n l \ s.2.1.val)).card = 6
  · have hcard := pair_parts_count s
    have hpos : 0 < s.2.2.1.val.parts.card := card_pos.mpr ⟨(pairJoin s).val, (pairJoin s).property⟩
    have hone : s.2.2.1.val.parts.card = 1 := by omega
    have htree (j : s.2.2.1.val.parts) : some (pairJoin s) = some j := by
      obtain ⟨k, hk⟩ := card_eq_one.mp hone
      congr 1
      apply Subtype.ext
      have h₁ := (pairJoin s).property
      have h₂ := j.property
      have hi₁ : (pairJoin s).val = k := mem_singleton.mp (hk ▸ h₁)
      have hi₂ : j.val = k := mem_singleton.mp (hk ▸ h₂)
      exact hi₁.trans hi₂.symm
    exact family_tree_fold P (fun J : U => pairOffsets g s J.1 J.2 w)
      (some (pairJoin s)) (fun (J : U) j h => by
        rw [← Option.some.inj h]
        exact pair_offsets_join g s J.1 J.2 w) htree i₀ I _ (fun J => hf J.1 J.2)
  · have hzero (J : U) : pairLiftWeight hg C K b b' s J.1 J.2 w = 0 := by
      funext z
      simp [pairLiftWeight, pairSpinWeight, pairMask, hm]
    simp_rw [hzero]
    have hz (J : U) : (pairOffsets g s J.1 J.2 w).planeDiagramSum P
        (some (pairJoin s)) i₀ I 0 = 0 := by
      rw [((pairOffsets g s J.1 J.2 w).common_lift_indices P (some (pairJoin s))
        (fun j h => by rw [← Option.some.inj h]; exact pair_offsets_join g s J.1 J.2 w)
        i₀ I 0 (by simp)).2]
      simp [DiagramOffsets.restrictExternal]
    simp [hz, DiagramOffsets.torusDiagramSum]

end SigmaModel.DriftMapFold

