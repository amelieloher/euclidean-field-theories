module

public import SigmaModel.Proofs.Drift.MapFolding.DiagramTensor
import SigmaModel.Proofs.Drift.MapFolding.FoldEstimate
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# A uniform tensor estimate for edge products

L2435–L2438. Separate the uniform edge majorant from the summable
coefficient majorant, allowing arbitrary outer directions.
-/

public section

open Filter
open scoped Topology ENNReal

namespace SigmaModel.DriftMapFold

open Classical in
theorem bounded_diagram_products {A J : Type} [Fintype J] {d n : ℕ}
    {c r M B : ℝ} (hc : 0 ≤ c) (hr : 0 < r) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ (D : A → DiagramOffsets J (Fin (n + 1)) Lattice) (join : Option J)
        (b : A → ℝ) (C : A → J → Lattice → ℝ)
        (R : (Fin (n + 1) → Amb d) → A → Fin (n + 1) → Lattice → ℝ),
        (∀ a j, join = some j → (D a).crosses j = true) →
        (∀ a j z, |C a j z| ≤ M * Real.exp (-(8 * c + r) * euclNorm z)) →
        (∀ w a i z, |R w a i z| ≤ M * max 1 (‖w i‖) *
            Real.exp (-(8 * c + r) * euclNorm z)) →
        let W (a : A) := |b a| * Real.exp (8 * c *
          ((∑ j, euclNorm ((D a).noise j)) + ∑ i, euclNorm ((D a).outer i)))
        Summable W → (∑' a, W a) ≤ B →
        let f (w : Fin (n + 1) → Amb d) (a : A)
            (z : (J → Lattice) × (Fin (n + 1) → Lattice)) :=
          b a * ((∏ j, C a j (z.1 j)) * ∏ i, R w a i (z.2 i))
        let T : DriftTensor d Lattice (n + 1) := fun x w =>
          ∑' a, (D a).planePointSum join 0 x (f w a)
        (∀ w a, Summable fun z => |f w a z|) ∧
        (∀ w, Summable fun a => ∑' z, |f w a z|) ∧
        (∀ x w, Tendsto (fun s : ℕ => let P := Periods.square (s + 3) (s + 3)
          ∑' a, (D a).torusDiagramSum P join (fun i => P.proj (x i)) (f w a))
          atTop (𝓝 (T x w))) ∧
        (∀ s : ℕ, ∀ [NeZero s], let P := Periods.square s s
          driftTensorNorm P.dist c (fun I w =>
            (∑' a, (D a).torusDiagramSum P join I (f w a)) - driftFoldTensor P T I w)
            ≤ ENNReal.ofReal (H * Real.exp (-c * s))) := by
  classical
  let G (z : (J → Lattice) × (Fin (n + 1) → Lattice)) :=
    (∏ j, M * Real.exp (-r * euclNorm (z.1 j))) *
      ∏ i, M * Real.exp (-r * euclNorm (z.2 i))
  have hG₀ (z : (J → Lattice) × (Fin (n + 1) → Lattice)) : 0 ≤ G z :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => mul_nonneg hM (Real.exp_pos _).le)
      (Finset.prod_nonneg fun _ _ => mul_nonneg hM (Real.exp_pos _).le)
  refine ⟨B * ∑' z, G z, mul_nonneg hB (tsum_nonneg hG₀), ?_⟩
  intro D join b C R hj hC hR W hW hWB f T
  have hW₀ (a : A) : 0 ≤ W a := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have haux (w : Fin (n + 1) → Amb d) :
      (∀ a, Summable fun z => |f w a z|) ∧ Summable (fun a => ∑' z, |f w a z|) := by
    let K := 1 + ∑ i, ‖w i‖
    have hK : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hKw (i : Fin (n + 1)) : max 1 ‖w i‖ ≤ K := by
      apply max_le hK
      exact (Finset.single_le_sum (f := fun i => ‖w i‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (by dsimp [K]; linarith)
    have hC' (a : A) (j : J) (z : Lattice) :
        |C a j z| ≤ (M * K) * Real.exp (-(8 * c + r) * euclNorm z) :=
      (hC a j z).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hM hK) (Real.exp_pos _).le)
    have hR' (a : A) (i : Fin (n + 1)) (z : Lattice) :
        |R w a i z| ≤ (M * K) * Real.exp (-(8 * c + r) * euclNorm z) :=
      (hR w a i z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hKw i) hM) (Real.exp_pos _).le)
    obtain ⟨hs, hn, he⟩ := diagram_product_majorant D b C (R w) hc hr
      (mul_nonneg hM (zero_le_one.trans hK)) hC' hR'
    obtain ⟨h₁, h₂, _⟩ := diagram_sum_majorant D (f w) W _ hW hW₀ hs hn hc he
    exact ⟨h₁, h₂⟩
  have hf : ∀ w a, Summable fun z => |f w a z| := fun w => (haux w).1
  have hF : ∀ w, Summable (fun a => ∑' z, |f w a z|) := fun w => (haux w).2
  have hunit (w : Fin (n + 1) → Amb d) (hw : ∀ i, ‖w i‖ ≤ 1) :
      Summable G ∧ ∀ a z, |f w a z| ≤ W a * G z *
        Real.exp (-(2 * c) * (4 * (D a).length z)) := by
    have hR' (a : A) (i : Fin (n + 1)) (z : Lattice) :
        |R w a i z| ≤ M * Real.exp (-(8 * c + r) * euclNorm z) := by
      simpa only [max_eq_left (hw i), mul_one] using hR w a i z
    obtain ⟨hs, _, hb⟩ := diagram_product_majorant D b C (R w) hc hr hM hC hR'
    exact ⟨hs, hb⟩
  have hg := (hunit 0 (by simp)).1
  obtain ⟨hl, hbound⟩ := diagram_family_tensor_estimate D join hj f W G hW hW₀ hg hG₀ hc
    (fun w a z hw => (hunit w hw).2 a z) hf hF
  refine ⟨hf, hF, hl, fun s _ => (hbound s).trans ?_⟩
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hWB (tsum_nonneg hG₀)) (Real.exp_pos _).le)

end SigmaModel.DriftMapFold

