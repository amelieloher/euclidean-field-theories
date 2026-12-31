module

public import Phi44.Proofs.P1.W2.CubeWindow
import Mathlib.Topology.Order.DenselyOrdered

/-! Packing an arbitrarily oriented cube by unit cubes, as in paper line 3407. -/

public noncomputable section

open MeasureTheory Set WithLp

namespace Phi44.Proofs.W2

private def packingChart (a : Fin 4 → ℝ) (O : Matrix.orthogonalGroup (Fin 4) ℝ) : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) :=
  (PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).symm.trans
    ((cubeOrientation O).toHomeomorph.trans
      ((PiLp.homeomorph 2 (fun _ : Fin 4 => ℝ)).trans (Homeomorph.addLeft a)))

private theorem packingChart_apply (a : Fin 4 → ℝ) (O : Matrix.orthogonalGroup (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    packingChart a O x = a + (O : Matrix (Fin 4) (Fin 4) ℝ).mulVec x := rfl

private theorem unitCube_chart (a b : Fin 4 → ℝ) (O : Matrix.orthogonalGroup (Fin 4) ℝ) :
    cube (packingChart a O b) 1 O = packingChart a O '' Icc b (b + 1) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨b + y, ⟨fun k => le_add_of_nonneg_right (hy.1 k),
      fun k => add_le_add le_rfl (hy.2 k)⟩, ?_⟩
    simp only [packingChart_apply, Matrix.mulVec_add, one_smul, add_assoc]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y - b, ⟨fun k => sub_nonneg.mpr (hy.1 k), fun k => ?_⟩, ?_⟩
    · exact sub_le_iff_le_add.mpr ((hy.2 k).trans_eq (add_comm _ _))
    · simp only [packingChart_apply, Matrix.mulVec_sub, one_smul]
      abel

private theorem cube_interior_chart (a b : Fin 4 → ℝ) (O : Matrix.orthogonalGroup (Fin 4) ℝ) :
    interior (cube (packingChart a O b) 1 O) =
      packingChart a O '' (univ.pi fun k => Ioo (b k) (b k + 1)) := by
  rw [unitCube_chart, ← (packingChart a O).image_interior, ← pi_univ_Icc,
    interior_pi_set finite_univ]
  simp only [interior_Icc, Pi.add_apply, Pi.one_apply]

/-- At least `|Q|/16` unit cubes lie in `Q`, with pairwise disjoint interiors. -/
theorem exists_packedUnitCubes (a : Fin 4 → ℝ) {L : ℝ} (hL : 1 ≤ L) (O : Matrix.orthogonalGroup (Fin 4) ℝ) :
    ∃ (I : Type) (S : Finset I) (b : I → (Fin 4 → ℝ)),
      (volume (cube a L O)).toReal / 16 ≤ S.card ∧
      (∀ i ∈ S, cube (b i) 1 O ⊆ cube a L O) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (interior (cube (b i) 1 O))
        (interior (cube (b j) 1 O))) := by
  classical
  let n := ⌊L⌋₊
  let I := Fin 4 → Fin n
  let p (i : I) (k : Fin 4) : ℝ := ((i k).val : ℝ)
  let c := packingChart a O
  let b (i : I) := c (p i)
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  refine ⟨I, Finset.univ, b, ?_, ?_, ?_⟩
  · have hn₀ : 1 ≤ n := Nat.le_floor (by simpa only [Nat.cast_one] using hL)
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
    have hLn := Nat.lt_floor_add_one L
    have hh : L / 2 ≤ n := by linarith only [hn, hLn]
    have hc : (Finset.univ : Finset I).card = n ^ 4 := by simp [I, Fintype.card_pi]
    rw [cube_volume_toReal a hL₀ O, hc, Nat.cast_pow]
    calc
      _ = (L / 2) ^ 4 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hh _
  · intro i _ x hx
    obtain ⟨y, hy, rfl⟩ := unitCube_chart a (p i) O ▸ hx
    have hy₀ (k : Fin 4) : 0 ≤ y k := (by positivity : 0 ≤ p i k).trans (hy.1 k)
    have hyL (k : Fin 4) : y k ≤ L := by
      have hk : p i k + 1 ≤ (n : ℝ) := by
        change (((i k).val : ℝ) + 1) ≤ n
        exact_mod_cast Nat.succ_le_of_lt (i k).isLt
      exact ((hy.2 k).trans hk).trans (Nat.floor_le hL₀.le)
    refine ⟨L⁻¹ • y, ⟨fun k => mul_nonneg (inv_nonneg.mpr hL₀.le) (hy₀ k), fun k => ?_⟩, ?_⟩
    · change L⁻¹ * y k ≤ 1
      simpa only [inv_mul_cancel₀ hL₀.ne'] using mul_le_mul_of_nonneg_left (hyL k) (inv_nonneg.mpr hL₀.le)
    · change a + L • (O : Matrix (Fin 4) (Fin 4) ℝ).mulVec (L⁻¹ • y) = c y
      rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hL₀.ne', one_smul]
      rfl
  · intro i _ j _ hij
    change Disjoint (interior (cube (c (p i)) 1 O)) (interior (cube (c (p j)) 1 O))
    rw [cube_interior_chart, cube_interior_chart, disjoint_image_iff c.injective]
    refine disjoint_left.2 fun y hi hj => ?_
    have hne : ∃ k, (i k).val ≠ (j k).val := by
      by_contra! h
      exact hij (funext fun k => Fin.ext (h k))
    obtain ⟨k, hk⟩ := hne
    obtain ⟨hi₀, hi₁⟩ := hi k (mem_univ k)
    obtain ⟨hj₀, hj₁⟩ := hj k (mem_univ k)
    rcases lt_or_gt_of_ne hk with h | h
    · have h' : p i k + 1 ≤ p j k := by
        change (((i k).val : ℝ) + 1) ≤ ((j k).val : ℝ)
        exact_mod_cast Nat.succ_le_of_lt h
      exact (not_lt_of_ge h') (hj₀.trans hi₁)
    · have h' : p j k + 1 ≤ p i k := by
        change (((j k).val : ℝ) + 1) ≤ ((i k).val : ℝ)
        exact_mod_cast Nat.succ_le_of_lt h
      exact (not_lt_of_ge h') (hi₀.trans hj₁)

end Phi44.Proofs.W2
