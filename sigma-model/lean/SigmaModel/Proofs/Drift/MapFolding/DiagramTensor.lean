module

public import SigmaModel.Proofs.Drift.MapFolding.FamilyFolding
public import SigmaModel.Proofs.Drift.MapFolding.UniformDiagramFamily

/-!
# Folding the tensor associated with a normalized diagram family

L2435–L2438. Pointwise limit, absolute convergence of the fold, and
the winding bound follow from the same summable majorant.
-/

public section

open Filter
open scoped Topology ENNReal

namespace SigmaModel.DriftMapFold

open Classical in
theorem diagram_family_tensor_estimate {A J : Type} [Fintype J] {d n : ℕ}
    (D : A → DiagramOffsets J (Fin (n + 1)) Lattice) (join : Option J)
    (hj : ∀ a j, join = some j → (D a).crosses j = true)
    (f : (Fin (n + 1) → Amb d) → A →
      (J → Lattice) × (Fin (n + 1) → Lattice) → ℝ)
    (W : A → ℝ) (G : (J → Lattice) × (Fin (n + 1) → Lattice) → ℝ)
    (hW : Summable W) (hW₀ : ∀ a, 0 ≤ W a) (hG : Summable G) (hG₀ : ∀ z, 0 ≤ G z)
    {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ w a z, (∀ i, ‖w i‖ ≤ 1) →
      |f w a z| ≤ W a * G z * Real.exp (-(2 * c) * (4 * (D a).length z)))
    (hf : ∀ w a, Summable fun z => |f w a z|)
    (hF : ∀ w, Summable fun a => ∑' z, |f w a z|) :
    let T : DriftTensor d Lattice (n + 1) := fun x w =>
      ∑' a, (D a).planePointSum join 0 x (f w a)
    (∀ x w, Tendsto (fun s : ℕ => let P := Periods.square (s + 3) (s + 3)
      ∑' a, (D a).torusDiagramSum P join (fun i => P.proj (x i)) (f w a))
        atTop (𝓝 (T x w))) ∧
    (∀ s : ℕ, ∀ [NeZero s], let P := Periods.square s s
      driftTensorNorm P.dist c (fun I w => (∑' a, (D a).torusDiagramSum P join I (f w a)) -
        driftFoldTensor P T I w) ≤
          ENNReal.ofReal (((∑' a, W a) * ∑' z, G z) * Real.exp (-c * s))) := by
  classical
  intro T
  refine ⟨fun x w => tendsto_torus_diagram_family D join hj 0 x (f w) (hf w) (hF w), ?_⟩
  intro s _ P
  unfold driftTensorNorm
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  change _ * |(∑' a, (D a).torusDiagramSum P join I (f w a)) -
    driftFoldTensor P (fun x v => ∑' a, (D a).planePointSum join 0 x (f v a)) I w| ≤ _
  rw [family_fold_tensor P D join hj f hf hF I w]
  have h := diagram_family_winding_bound s D join hj 0 I (f w)
    (fun a z => W a * G z) hc (hf w) (hF w) (fun a => hG.mul_left (W a))
    (fun a z => mul_nonneg (hW₀ a) (hG₀ z))
    (by simpa only [tsum_mul_left] using hW.mul_right (∑' z, G z))
    (fun a z => hb w a z hw)
  simpa only [tsum_mul_left, tsum_mul_right, mul_comm (Real.exp (-c * s)), mul_assoc] using h

end SigmaModel.DriftMapFold
