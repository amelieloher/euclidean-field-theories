module

public import SigmaModel.Proofs.Drift.MapFolding.MomentFamilyFormula
public import SigmaModel.Proofs.Drift.MapFolding.VertexMajorants
public import SigmaModel.Proofs.Drift.MapFolding.BoundedProducts
public import SigmaModel.Proofs.Drift.MapFolding.FamilyAbsolute
public import SigmaModel.Proofs.Drift.MapFolding.TensorFoldEstimate

/-!
# Single moment diagram bounds

L2435–L2438. The rate in coarse units is reserved independently of the
fine input rate, and all shapes with no remaining noise slots fold exactly.
-/

public section

open Finset Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapFold

open Classical in
theorem moment_shape_weight_bound {d n m : ℕ} (hn : n ≤ 6) (hm : m ≤ 6)
    {g : StepGrid} (hg : g.IsLawful) {c B : ℝ} (hc : 0 ≤ c)
    (s : MomentShape n m) (b : (Fin n → DriftVertexSlot d) → ℝ)
    (hb : CoarseVertexBound g (128 * c) B b) :
    let D (J : Fin n → DriftVertexSlot d) := momentOffsets g s J 0
    let W (J : Fin n → DriftVertexSlot d) := |b J * momentSpinWeight s J| *
      Real.exp (8 * c * ((∑ j, euclNorm ((D J).noise j)) +
        ∑ i, euclNorm ((D J).outer i)))
    Summable W ∧ (∑' J, W J) ≤ B * Real.exp (256 * c) := by
  intro D W
  have hw (J : Fin n → DriftVertexSlot d) :
      W J ≤ Real.exp (256 * c) * (|b J| * coarseVertexWeight g (128 * c) J) := by
    let R := ∑ i, euclNorm (coarseSlotOffset g (J i))
    have hR : 0 ≤ R := sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _
    have h₁ (j : s.2.1.val.parts) :
        euclNorm ((momentNoiseLeft s J j).blockLocation g).offset ≤ R + 2 :=
      (slot_noise_offset_le hg _ _).trans (add_le_add_left (single_slot_sum_bound g J _) _)
    have h₂ (j : s.2.1.val.parts) :
        euclNorm ((momentNoiseRight s J j).blockLocation g).offset ≤ R + 2 :=
      (slot_noise_offset_le hg _ _).trans (add_le_add_left (single_slot_sum_bound g J _) _)
    have h₃ (i : Fin m) :
        euclNorm ((momentExternal s J 0 i).blockLocation g).offset ≤ R + 2 := by
      unfold momentExternal
      rw [slot_outer_offset_eq]
      exact (single_slot_sum_bound g J _).trans (by linarith)
    have hD := slot_diagram_offset_bound g (momentNoiseLeft s J) (momentNoiseRight s J)
      (momentExternal s J 0) h₁ h₂ h₃
    have hcard := pairing_count_single (mem_powerset.mp s.1.property) s.2.1.property
    have hcard' : (2 * (Fintype.card (↥s.2.1.val.parts) : ℝ) + m) ≤ 16 := by
      simp only [Fintype.card_coe, card_univ, Fintype.card_fin] at hcard ⊢
      exact_mod_cast (show 2 * s.2.1.val.parts.card + m ≤ 16 by omega)
    simp only [Fintype.card_fin] at hD
    have hD' : (∑ j, euclNorm ((D J).noise j)) + ∑ i, euclNorm ((D J).outer i)
        ≤ 16 * (R + 2) := hD.trans (mul_le_mul_of_nonneg_right hcard' (by linarith))
    have he : Real.exp (8 * c * ((∑ j, euclNorm ((D J).noise j)) +
        ∑ i, euclNorm ((D J).outer i))) ≤
        Real.exp (256 * c) * coarseVertexWeight g (128 * c) J := by
      unfold coarseVertexWeight
      rw [← Real.exp_add, Real.exp_le_exp]
      change _ ≤ 256 * c + 128 * c * R
      nlinarith only [mul_le_mul_of_nonneg_left hD' (show 0 ≤ 8 * c by positivity)]
    unfold W
    rw [abs_mul]
    calc
      _ ≤ |b J| * Real.exp (8 * c * ((∑ j, euclNorm ((D J).noise j)) +
          ∑ i, euclNorm ((D J).outer i))) := by
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) (moment_spin_weight_bound s J)
      _ ≤ _ := (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by ring)
  have hs : Summable W := (hb.1.mul_left _).of_nonneg_of_le
    (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hw
  refine ⟨hs, (hs.tsum_le_tsum hw (hb.1.mul_left _)).trans ?_⟩
  rw [tsum_mul_left, mul_comm B]
  exact mul_le_mul_of_nonneg_left hb.2 (Real.exp_pos _).le

theorem moment_offsets_independent {d n m : ℕ} (g : StepGrid) (s : MomentShape n m)
    (J : Fin n → DriftVertexSlot d) (w : Fin m → Amb d) :
    momentOffsets g s J w = momentOffsets g s J 0 := rfl

open Classical in
theorem moment_tree_exact {d n m : ℕ} (h : n ≤ m) {g : StepGrid}
    (hg : g.IsLawful) (C K : Lattice → Lattice → ℝ) (b : (Fin n → DriftVertexSlot d) → ℝ)
    (s : MomentShape n m) (w : Fin m → Amb d)
    (hf : ∀ J, Summable fun z => |momentLiftWeight hg C K b s J w z|)
    (s₀ : ℕ) [NeZero s₀] (i₀ : Fin m) (I : Fin m → Site s₀ s₀) :
    let P := Periods.square s₀ s₀
    (∑' J, (momentOffsets g s J w).torusDiagramSum P none I
      (momentLiftWeight hg C K b s J w)) =
    ∑' J, (momentOffsets g s J w).planeDiagramSum P none i₀ I
      (momentLiftWeight hg C K b s J w) := by
  intro P
  by_cases hm : ((univ : Finset (Fin n)) \ s.1.val).card = m
  · have hcard := pairing_count_single (mem_powerset.mp s.1.property) s.2.1.property
    simp only [card_univ, Fintype.card_fin, hm] at hcard
    have hzero : s.2.1.val.parts.card = 0 := by omega
    have he : s.2.1.val.parts = ∅ := card_eq_zero.mp hzero
    exact family_tree_fold P (fun J => momentOffsets g s J w) none (by simp)
      (fun j => by
        have hj : j.val ∈ s.2.1.val.parts := j.property
        have hj' : j.val ∈ (∅ : Finset (Finset (Fin n))) := he ▸ hj
        simp at hj') i₀ I _ hf
  · have hzero (J : Fin n → DriftVertexSlot d) :
        momentLiftWeight hg C K b s J w = 0 := by
      funext z
      simp [momentLiftWeight, momentSpinWeight, momentMask, hm]
    simp_rw [hzero]
    have hz (J : Fin n → DriftVertexSlot d) :
        (momentOffsets g s J w).planeDiagramSum P none i₀ I 0 = 0 := by
      rw [((momentOffsets g s J w).common_lift_indices P none (by simp) i₀ I 0 (by simp)).2]
      simp [DiagramOffsets.restrictExternal]
    simp [hz, DiagramOffsets.torusDiagramSum]

end SigmaModel.DriftMapFold

