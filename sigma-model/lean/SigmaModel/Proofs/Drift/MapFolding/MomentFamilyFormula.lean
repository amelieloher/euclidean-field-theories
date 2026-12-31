module

public import SigmaModel.Proofs.Drift.MapFolding.MomentDiagram
public import SigmaModel.Proofs.Drift.MapFolding.SumReindex
public import SigmaModel.Proofs.Drift.MapFolding.MomentProjection

/-!
# A complete lifted formula for one action expectation

L2435. The finite derivative is the finite sum of pairing shapes,
with each shape evaluated by the common rooted diagram sum.
-/

public section

open Finset MeasureTheory
open scoped Matrix
open SigmaModel.Bg

namespace SigmaModel.DriftMapFold

@[expose] noncomputable def momentOffsets {d n m : ℕ} (g : StepGrid) (s : MomentShape n m)
    (J : Fin n → DriftVertexSlot d) (w : Fin m → Amb d) :
    DiagramOffsets (↥s.2.1.val.parts) (Fin m) Lattice :=
  slotDiagramOffsets (fun j => (momentNoiseLeft s J j).blockLocation g)
    (fun j => (momentNoiseRight s J j).blockLocation g)
    (fun i => (momentExternal s J w i).blockLocation g)

@[expose] noncomputable def momentLiftWeight {d n m : ℕ} {g : StepGrid} (hg : g.IsLawful)
    (C K : Lattice → Lattice → ℝ) (b : (Fin n → DriftVertexSlot d) → ℝ)
    (s : MomentShape n m) (J : Fin n → DriftVertexSlot d) (w : Fin m → Amb d)
    (z : (↥s.2.1.val.parts → Lattice) × (Fin m → Lattice)) : ℝ :=
  (b J * momentSpinWeight s J) *
    ((∏ j, planeCovarianceEdge hg C (momentNoiseLeft s J j) (momentNoiseRight s J j) (z.1 j)) *
      ∏ i, planeExternalEdge hg K (momentExternal s J w i) (z.2 i))

open Classical in
theorem moment_sum_one_shape {d n m : ℕ} {g : StepGrid} (hg : g.IsLawful)
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq Y] (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    (C K : Lattice → Lattice → ℝ)
    (hC : ∀ a x y, C (g.mat *ᵥ a + x) (g.mat *ᵥ a + y) = C x y)
    (hK : ∀ a x y, K (g.mat *ᵥ a + x) (a + y) = K x y)
    (b : (Fin n → DriftVertexSlot d) → ℝ) (s : MomentShape n m)
    (J : Fin n → DriftVertexSlot d) (I : Fin m → Y) (w : Fin m → Amb d)
    (hC₁ : ∀ j, Summable fun z => |planeCovarianceEdge hg C
      (momentNoiseLeft s J j) (momentNoiseRight s J j) z|)
    (hK₁ : ∀ i, Summable fun z => |planeExternalEdge hg K (momentExternal s J w i) z|) :
    let D := momentOffsets g s J w
    D.torusDiagramSum Q none I (momentLiftWeight hg C K b s J w) =
      ∑ a : Y, (b J * momentSpinWeight s J) *
          ((∏ j, finiteCovarianceEdge g P Q (foldKernel P.lift P.proj C) a 0
             (momentNoiseLeft s J j) (momentNoiseRight s J j)) *
            ∏ i, finiteExternalEdge g P Q (foldKernel P.lift Q.proj K) a 0
              (I i) (momentExternal s J w i)) := by
  classical
  intro D
  let b₀ := b J * momentSpinWeight s J
  let f (z : (↥s.2.1.val.parts → Lattice) × (Fin m → Lattice)) :=
    (∏ j, planeCovarianceEdge hg C (momentNoiseLeft s J j)
      (momentNoiseRight s J j) (z.1 j)) *
      ∏ i, planeExternalEdge hg K (momentExternal s J w i) (z.2 i)
  have he := torus_normalized_diagram hg hPQ C K hC hK
    (momentNoiseLeft s J) (momentNoiseRight s J) (momentExternal s J w)
    (moment_orientation s J) hC₁ hK₁ none I
  have hscale : D.torusDiagramSum Q none I (momentLiftWeight hg C K b s J w) =
      b₀ * D.torusDiagramSum Q none I f := by
    unfold DiagramOffsets.torusDiagramSum
    rw [Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun z => ?_
    simp only [momentLiftWeight, f, b₀, mul_ite, mul_zero]
  change D.torusDiagramSum Q none I f = _ at he
  rw [hscale, he, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  congr 1
  simp only [eq_self, true_implies]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro t _ ht
    exact ite_eq_right ht
  · simp

open Classical in
theorem moment_family_formula {d n m : ℕ} {g : StepGrid} (hg : g.IsLawful)
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    (C K : Lattice → Lattice → ℝ)
    (hC : ∀ a x y, C (g.mat *ᵥ a + x) (g.mat *ᵥ a + y) = C x y)
    (hK : ∀ a x y, K (g.mat *ᵥ a + x) (a + y) = K x y)
    (b : (Fin n → DriftVertexSlot d) → ℝ) (hb : Summable fun J => |b J|)
    (I : Fin m → Y) (w : Fin m → Amb d) (fallback : X × Fin d)
    (hC₁ : ∀ (s : MomentShape n m) (J : Fin n → DriftVertexSlot d) j,
      Summable fun z => |planeCovarianceEdge hg C
      (momentNoiseLeft (m := m) s J j) (momentNoiseRight s J j) z|)
    (hK₁ : ∀ (s : MomentShape n m) (J : Fin n → DriftVertexSlot d) i,
      Summable fun z => |planeExternalEdge hg K (momentExternal s J w i) z|)
    (hS : let C' := foldKernel P.lift P.proj C
      (Matrix.of (fun x y : X × Fin d => if x.2 = y.2 then C' x.1 y.1 else 0)).PosSemidef) :
    let C' := foldKernel P.lift P.proj C
    let K' := foldKernel P.lift Q.proj K
    let μ := gaussianCoords 0 (fun x y : X × Fin d => if x.2 = y.2 then C' x.1 y.1 else 0)
    let U := ActionMonomial.gaussianField (d := d) K'
    (∑ x, driftDerivative
      (fun v => ∫ z, (projectedVertex g P Q b x).eval (U z v) v ∂μ) I w) =
      ∑ s : MomentShape n m, ∑' J,
        (momentOffsets g s J w).torusDiagramSum Q none I (momentLiftWeight hg C K b s J w) := by
  classical
  intro C' K' μ U
  let S : Matrix (X × Fin d) (X × Fin d) ℝ :=
    fun x y => if x.2 = y.2 then C' x.1 y.1 else 0
  have hs : S.PosSemidef := hS
  rw [projected_moment_jet g P Q b hb K' S hs fallback I w]
  let V (J : Fin n → (X ⊕ Y) × Fin d) : ActionMonomial d X Y := ⟨n, J, 1⟩
  let F (s : MomentShape n m) (J : Fin n → (X ⊕ Y) × Fin d) : ℝ :=
    if s.1.val ⊆ (V J).noiseSlots ∧ (univ \ s.1.val).card = m then
      (∏ j : s.2.1.val.parts, S ((V J).noiseCoord fallback (pairingLeft s.2.1.val j))
        ((V J).noiseCoord fallback (pairingRight s.2.1.val j))) *
      ∏ i, (V J).meanSlot K' (s.2.2 i).val (Pi.single (I i) (w i))
    else 0
  have he (J : Fin n → (X ⊕ Y) × Fin d) :
      driftDerivative (fun v => ∫ z, (V J).eval (U z v) v ∂μ) I w = ∑ s, F s J := by
    change driftDerivative (fun v => ∫ z, (V J).eval
      (ActionMonomial.gaussianField K' z v) v ∂gaussianCoords 0 S) I w = _
    simp_rw [ActionMonomial.eval_gaussianField (V J) K' fallback]
    simp only [V, one_mul]
    unfold driftDerivative
    exact moment_shape_sum S hs (V J).noiseSlots ((V J).noiseCoord fallback)
      ((V J).meanSlot K') (fun i => Pi.single (I i) (w i))
  change (∑ a : Y, ∑' J, b J * driftDerivative
    (fun v => ∫ z, (V (projectedSlot g P Q a ∘ J)).eval (U z v) v ∂μ) I w) = _
  simp_rw [he]
  simp_rw [finite_vertex_sums_comm _ b hb F]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  let p (J : Fin n → DriftVertexSlot d) (a : Y) := projectedSlot g P Q a ∘ J
  have hsum (a : Y) : Summable (fun J => b J * F s (p J a)) :=
    finite_projection_summable (fun J => p J a) hb (F s)
  rw [← Summable.tsum_finsetSum (fun a _ => hsum a)]
  refine tsum_congr fun J => ?_
  rw [moment_sum_one_shape hg P Q hPQ C K hC hK b s J I w (hC₁ s J) (hK₁ s J)]
  refine sum_congr rfl fun a _ => ?_
  have h := moment_shape_product g P Q C' K' s J a I w fallback
  change F s (p J a) = _ at h
  change b J * F s (p J a) = _
  rw [h]
  ring

end SigmaModel.DriftMapFold
