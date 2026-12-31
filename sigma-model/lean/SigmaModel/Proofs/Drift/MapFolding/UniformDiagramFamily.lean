module

public import SigmaModel.Proofs.Drift.MapFolding.FamilyFolding
import SigmaModel.Proofs.Drift.MapFolding.EdgeProduct
import SigmaModel.Proofs.Drift.MapFolding.FoldEstimate

/-!
# Absolute majorants of diagram families at L2435–L2438

The exponential spent on each independent edge and each fixed relative
offset gives a common summable majorant, with a uniform total mass.
-/

public section

namespace SigmaModel.DriftMapFold

private theorem length_split {J E : Type} [Fintype J] [Fintype E]
    (D : DiagramOffsets J E Lattice) (z : (J → Lattice) × (E → Lattice)) :
    D.length z =
      ((∑ j, euclNorm (D.noise j)) + ∑ i, euclNorm (D.outer i)) +
        ((∑ j, euclNorm (z.1 j)) + ∑ i, euclNorm (z.2 i)) := by
  unfold DiagramOffsets.length
  ring

theorem diagram_product_majorant {A J E : Type} [Fintype J] [Fintype E]
    (D : A → DiagramOffsets J E Lattice) (b : A → ℝ)
    (C : A → J → Lattice → ℝ) (R : A → E → Lattice → ℝ)
    {c r M : ℝ} (_hc : 0 ≤ c) (hr : 0 < r) (hM : 0 ≤ M)
    (hC : ∀ a j z, |C a j z| ≤ M * Real.exp (-(8 * c + r) * euclNorm z))
    (hR : ∀ a i z, |R a i z| ≤ M * Real.exp (-(8 * c + r) * euclNorm z))
:
    let f (a : A) (z : (J → Lattice) × (E → Lattice)) :=
      b a * ((∏ j, C a j (z.1 j)) * ∏ i, R a i (z.2 i))
    let W (a : A) := |b a| * Real.exp (8 * c * ((∑ j, euclNorm ((D a).noise j)) +
      ∑ i, euclNorm ((D a).outer i)))
    let G (z : (J → Lattice) × (E → Lattice)) :=
      (∏ j, M * Real.exp (-r * euclNorm (z.1 j))) *
        ∏ i, M * Real.exp (-r * euclNorm (z.2 i))
    Summable G ∧ (∀ z, 0 ≤ G z) ∧
      ∀ a z, |f a z| ≤ (W a * G z) * Real.exp (-(2 * c) * (4 * (D a).length z)) := by
  classical
  intro f W G
  let q (z : Lattice) := M * Real.exp (-r * euclNorm z)
  have hq₀ (z : Lattice) : 0 ≤ q z := mul_nonneg hM (Real.exp_pos _).le
  have hq : Summable (fun z => |q z|) := ((summable_lattice_exp hr).mul_left M).congr
    (fun z => (abs_of_nonneg (hq₀ z)).symm)
  have hG₀ (z : (J → Lattice) × (E → Lattice)) : 0 ≤ G z :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => hq₀ _) (Finset.prod_nonneg fun _ _ => hq₀ _)
  have hG : Summable G := by
    have h := (edge_product_fold Periods.plane (fun _ : J => q) (fun _ : E => q)
      (fun _ => hq) (fun _ => hq) (fun _ => 0) (fun _ => 0)).1
    exact h.congr fun z => abs_of_nonneg (hG₀ z)
  refine ⟨hG, hG₀, fun a z => ?_⟩
  have h₁ : |∏ j, C a j (z.1 j)| ≤ ∏ j, q (z.1 j) *
      Real.exp (-8 * c * euclNorm (z.1 j)) := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
    refine (hC a j _).trans_eq ?_
    unfold q
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h₂ : |∏ i, R a i (z.2 i)| ≤ ∏ i, q (z.2 i) *
      Real.exp (-8 * c * euclNorm (z.2 i)) := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    refine (hR a i _).trans_eq ?_
    unfold q
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h := mul_le_mul h₁ h₂ (abs_nonneg _)
    (Finset.prod_nonneg fun _ _ => mul_nonneg (hq₀ _) (Real.exp_pos _).le)
  unfold f
  rw [abs_mul, abs_mul]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq ?_
  have hJ :
      (∏ j, q (z.1 j) * Real.exp (-8 * c * euclNorm (z.1 j))) =
        (∏ j, q (z.1 j)) * Real.exp (-8 * c * ∑ j, euclNorm (z.1 j)) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  have hE :
      (∏ i, q (z.2 i) * Real.exp (-8 * c * euclNorm (z.2 i))) =
        (∏ i, q (z.2 i)) * Real.exp (-8 * c * ∑ i, euclNorm (z.2 i)) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  rw [hJ, hE]
  change _ = (W a * G z) * _
  unfold W
  change _ = (|b a| * _ * ((∏ j, q (z.1 j)) * ∏ i, q (z.2 i))) * _
  rw [length_split]
  have hexp :
      Real.exp (8 * c * ((∑ j, euclNorm ((D a).noise j)) +
        ∑ i, euclNorm ((D a).outer i))) *
        Real.exp (-(2 * c) * (4 * (((∑ j, euclNorm ((D a).noise j)) +
          ∑ i, euclNorm ((D a).outer i)) +
          ((∑ j, euclNorm (z.1 j)) + ∑ i, euclNorm (z.2 i))))) =
      Real.exp (-8 * c * ∑ j, euclNorm (z.1 j)) *
        Real.exp (-8 * c * ∑ i, euclNorm (z.2 i)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  change _ = (|b a| * _ * _) * _
  calc
    _ = |b a| * ((∏ j, q (z.1 j)) * ∏ i, q (z.2 i)) *
      (Real.exp (-8 * c * ∑ j, euclNorm (z.1 j)) *
        Real.exp (-8 * c * ∑ i, euclNorm (z.2 i))) := by ring
    _ = _ := by rw [← hexp]; ring

open Classical in
theorem diagram_sum_majorant {A J E : Type} [Fintype J] [Fintype E]
    (D : A → DiagramOffsets J E Lattice)
    (f : A → (J → Lattice) × (E → Lattice) → ℝ)
    (W : A → ℝ) (G : (J → Lattice) × (E → Lattice) → ℝ)
    (hW : Summable W) (hW₀ : ∀ a, 0 ≤ W a) (hG : Summable G) (hG₀ : ∀ z, 0 ≤ G z)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ a z, |f a z| ≤ W a * G z * Real.exp (-(2 * c) * (4 * (D a).length z))) :
    (∀ a, Summable fun z => |f a z|) ∧
      Summable (fun a => ∑' z, |f a z|) ∧
      (∑' a, ∑' z, |f a z|) ≤ (∑' a, W a) * ∑' z, G z := by
  have hb' (a : A) (z : (J → Lattice) × (E → Lattice)) : |f a z| ≤ W a * G z := by
    refine (hb a z).trans (mul_le_of_le_one_right (mul_nonneg (hW₀ a) (hG₀ z)) ?_)
    apply Real.exp_le_one_iff.mpr
    have hn : 0 ≤ (D a).length z := by
      rw [length_split]
      exact add_nonneg
        (add_nonneg (Finset.sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _)
          (Finset.sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _))
        (add_nonneg (Finset.sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _)
          (Finset.sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hf (a : A) : Summable fun z => |f a z| :=
    (hG.mul_left (W a)).of_nonneg_of_le (fun _ => abs_nonneg _) (hb' a)
  have hb'' (a : A) : (∑' z, |f a z|) ≤ W a * ∑' z, G z := by
    rw [← tsum_mul_left]
    exact (hf a).tsum_le_tsum (hb' a) (hG.mul_left _)
  have hsum := (hW.mul_right (∑' z, G z)).of_nonneg_of_le
    (fun a => tsum_nonneg fun z => abs_nonneg (f a z)) hb''
  refine ⟨hf, hsum, ?_⟩
  rw [← tsum_mul_right]
  exact hsum.tsum_le_tsum hb'' (hW.mul_right _)

end SigmaModel.DriftMapFold


